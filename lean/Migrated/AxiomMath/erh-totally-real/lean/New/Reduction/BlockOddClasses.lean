import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import New.Congruences.FirstOrder.OddClasses
import New.Reduction.OneSidedBound
import New.Reduction.UniformSign

/-!
# Block odd-class input, fixed-field torsion bound, and Gaussian block-Landau endpoint

This file formalises the Codex PR `#1401` (`GoldbachResearch`, Roadmap §10.10) fixed-field torsion
and block odd-class route from `fixed-field-torsion-block-input.md` and
`global-dyadic-consumer-investigation.md`:

1. **Fixed-field `2`-primary `K`-theory torsion bound (`fixed-field-torsion-block-input.md` §2
   eqs. (1)–(5)):** `ERH.fixedFieldTorsionInput_of_explicitBound` deduces the written input
   `ERH.FixedFieldTorsionInput F v₂ExpKTors` (`v₂(exp K_n(𝓞 F){2}) ≤ exp(C_F n⁵)`) from the
   explicit Bayer-Fluckiger–Emery–Houriet / level-`3` / van der Kallen / Mathew bound
   `ERH.fixedFieldTorsionExplicitBound`.
2. **Ultrametric block pigeonhole and fixed-host reduction (`fixed-field-torsion-block-input.md` §3
   eqs. (6)–(9) & `global-dyadic-consumer-investigation.md` §4 eqs. (7)–(9)):**
   `ERH.exists_good_block_of_weight_bound` proves that `R` exceptional `2`-adic weights obeying
   `v₂(e - w_r) ≤ exp(C (e + 1)^a)` spoil at most `R` of `R + 1` quadruply-spaced blocks
   `[S_i, S_i²]` (`S_i = s^{4^i}`). `ERH.target2_oddClasses_block_of_fixedFieldTorsion` derives
   `ERH.Target2_oddClasses_block k` from `ERH.FixedFieldTorsionInput` on a finite family of
   stabilized fixed hosts. `ERH.target2_oddClasses_block_of_allScale` shows that the block target is
   strictly weaker than `ERH.Target2_oddClasses k`.
3. **Gaussian / Laplace block-Landau endpoint (`global-dyadic-consumer-investigation.md` §5):**
   `New.IsPolar.landau_of_blocks` and `New.IsPolar.order_eq_of_le_real_of_blocks` exclude poles to
   the right of `β` from one-sided remainder bounds on blocks `[U, V]` with `U → ∞` and `V / U → ∞`.
4. **Direct block consumer and closing theorems (`global-dyadic-consumer-investigation.md` §5a
   eqs. (10)–(13)):** `New.blocks_primeRemainderRay_le_rpow`,
   `New.LFunction_ne_zero_of_primeRemainder_blocks`, `ERH.main_of_polar_family_blocks`,
   `ERH.main_of_block`, `ERH.dedekindZeta_ne_zero_of_block`, and `ERH.uniformSign_of_block` consume
   `ERH.Target2_oddClasses_block k` and intrinsic `ERH.Target1_choice_of_d k` directly through
   `New.exists_isRegularFamily_of_oddClassBound`, `New.star_inequality_of_regularFamily`, and
   `New.IsPolar.order_eq_of_le_real_of_blocks`, without depending on the all-scale
   `ERH.Target2_oddClasses k`, `HasJetConjugateTranslates`, or `chiK P.d`. -/

noncomputable section

open Complex DirichletCharacter Filter Finset MeasureTheory Metric Real Set Topology

/-! ## Part 1: Explicit fixed-field `K`-theory torsion bound (`fixed-field-torsion-block-input.md` §2) -/

section FixedFieldTorsion

/-- Elementary bound `ERH.fixedFieldTorsionExplicitBound d discAbs n ≤ exp (C_F * n ^ 5)` for
`d ≥ 2`, `discAbs ≥ 1`, and `n ≥ 2` (`fixed-field-torsion-block-input.md` §2 eqs. (2)–(5)). -/
private lemma fixedFieldTorsionExplicitBound_le_exp {d discAbs : ℕ} (hd : 1 < d)
    (hdisc : 1 ≤ discAbs) :
    ∃ C_F : ℝ, 0 < C_F ∧ ∀ n : ℕ, 2 ≤ n →
      ERH.fixedFieldTorsionExplicitBound d discAbs n ≤ Real.exp (C_F * (n : ℝ) ^ 5) := by
  let KP : ℝ := 3 * (d : ℝ) ^ 2 + 5 * (d : ℝ) ^ 5 + 9 * (d : ℝ) ^ 3 * (discAbs : ℝ)
  let KB : ℝ := 2 * (d : ℝ) + 3 * (d : ℝ) * (1 + KP)
  let C₀ : ℝ := 6 * (d : ℝ) + 6 + 2 * KB
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hd_ge2 : (2 : ℝ) ≤ d := mod_cast hd
  have hdisc_ge1 : (1 : ℝ) ≤ discAbs := mod_cast hdisc
  have hKP_pos : 0 < KP := by positivity
  have hKB_pos : 0 < KB := by positivity
  have hC₀_pos : 0 < C₀ := by positivity
  refine ⟨243 * C₀, by positivity, fun n hn ↦ ?_⟩
  let N : ℕ := 2 * n + 1
  let D : ℕ := d * N * (N + 1) / 2
  let P : ℕ :=
    N ^ (3 * N ^ 2 * d ^ 2) * d ^ (5 * N ^ 3 * d ^ 4) * discAbs ^ (9 * N ^ 3 * d ^ 3)
  let B : ℕ := 3 ^ (d * N ^ 2) * (P + 1) ^ (2 * D + 2)
  have hN_ge5 : 5 ≤ N := by omega
  have hN_le : N ≤ 3 * n := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hN_ge1 : (1 : ℝ) ≤ N := mod_cast (by omega : 1 ≤ N)
  have hP_ge1 : 1 ≤ P := by
    have h1 : 0 < N ^ (3 * N ^ 2 * d ^ 2) := Nat.pow_pos (by omega)
    have h2 : 0 < d ^ (5 * N ^ 3 * d ^ 4) := Nat.pow_pos (by omega)
    have h3 : 0 < discAbs ^ (9 * N ^ 3 * d ^ 3) := Nat.pow_pos (by omega)
    exact Nat.mul_pos (Nat.mul_pos h1 h2) h3
  have hP_pos : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  have hB_ge1 : 1 ≤ B :=
    Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.pow_pos (by omega))
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.2 (by omega)
  have hlog_le_self (x : ℝ) (hx : 0 < x) : Real.log x ≤ x :=
    (Real.log_le_sub_one_of_pos hx).trans (by linarith)
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hlogP : Real.log (P : ℝ) ≤ KP * (N : ℝ) ^ 3 := by
    have hcast : (P : ℝ) =
        (N : ℝ) ^ (3 * N ^ 2 * d ^ 2) * (d : ℝ) ^ (5 * N ^ 3 * d ^ 4) *
          (discAbs : ℝ) ^ (9 * N ^ 3 * d ^ 3) := by
      simp [P]
    rw [hcast, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    have h1 : ((3 * N ^ 2 * d ^ 2 : ℕ) : ℝ) * Real.log (N : ℝ) ≤ 3 * (d : ℝ) ^ 2 * (N : ℝ) ^ 3 := by
      calc ((3 * N ^ 2 * d ^ 2 : ℕ) : ℝ) * Real.log (N : ℝ)
          ≤ ((3 * N ^ 2 * d ^ 2 : ℕ) : ℝ) * (N : ℝ) := by
            gcongr; exact hlog_le_self _ hN_pos
        _ = 3 * (d : ℝ) ^ 2 * (N : ℝ) ^ 3 := by push_cast; ring
    have h2 : ((5 * N ^ 3 * d ^ 4 : ℕ) : ℝ) * Real.log (d : ℝ) ≤ 5 * (d : ℝ) ^ 5 * (N : ℝ) ^ 3 := by
      calc ((5 * N ^ 3 * d ^ 4 : ℕ) : ℝ) * Real.log (d : ℝ)
          ≤ ((5 * N ^ 3 * d ^ 4 : ℕ) : ℝ) * (d : ℝ) := by
            gcongr; exact hlog_le_self _ hd_pos
        _ = 5 * (d : ℝ) ^ 5 * (N : ℝ) ^ 3 := by push_cast; ring
    have h3 : ((9 * N ^ 3 * d ^ 3 : ℕ) : ℝ) * Real.log (discAbs : ℝ) ≤
        9 * (d : ℝ) ^ 3 * (discAbs : ℝ) * (N : ℝ) ^ 3 := by
      calc ((9 * N ^ 3 * d ^ 3 : ℕ) : ℝ) * Real.log (discAbs : ℝ)
          ≤ ((9 * N ^ 3 * d ^ 3 : ℕ) : ℝ) * (discAbs : ℝ) := by
            gcongr; exact hlog_le_self _ (by positivity)
        _ = 9 * (d : ℝ) ^ 3 * (discAbs : ℝ) * (N : ℝ) ^ 3 := by push_cast; ring
    dsimp only [KP]
    linarith
  have hlogP1 : Real.log ((P + 1 : ℕ) : ℝ) ≤ (1 + KP) * (N : ℝ) ^ 3 := by
    have hle : ((P + 1 : ℕ) : ℝ) ≤ 2 * (P : ℝ) := by
      have : (1 : ℝ) ≤ P := mod_cast hP_ge1
      push_cast; linarith
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      linarith
    have hN3 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ hN_ge1
    calc Real.log ((P + 1 : ℕ) : ℝ)
        ≤ Real.log (2 * (P : ℝ)) := Real.log_le_log (by positivity) hle
      _ = Real.log 2 + Real.log (P : ℝ) := Real.log_mul (by norm_num) hP_pos.ne'
      _ ≤ 1 * (N : ℝ) ^ 3 + KP * (N : ℝ) ^ 3 := by linarith
      _ = (1 + KP) * (N : ℝ) ^ 3 := by ring
  have h2D2_le : ((2 * D + 2 : ℕ) : ℝ) ≤ 3 * (d : ℝ) * (N : ℝ) ^ 2 := by
    have hD_le : 2 * D ≤ d * N * (N + 1) := Nat.mul_div_le (d * N * (N + 1)) 2
    have h_nat : 2 * D + 2 ≤ 3 * d * N ^ 2 := by
      have hN1 : N + 1 ≤ 2 * N := by omega
      have h1 : d * N * (N + 1) ≤ d * N * (2 * N) := Nat.mul_le_mul_left _ hN1
      have h2 : 2 ≤ d * N ^ 2 := by
        have : 1 ≤ d := by omega
        have : 2 ≤ N ^ 2 := by nlinarith
        nlinarith
      nlinarith
    exact_mod_cast h_nat
  have hlogB : Real.log (B : ℝ) ≤ KB * (N : ℝ) ^ 5 := by
    have hcast : (B : ℝ) = (3 : ℝ) ^ (d * N ^ 2) * ((P + 1 : ℕ) : ℝ) ^ (2 * D + 2) := by
      simp [B]
    rw [hcast, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have hlog3 : Real.log 3 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have hN2_le_N5 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 5 := pow_le_pow_right₀ hN_ge1 (by norm_num)
    have h1 : ((d * N ^ 2 : ℕ) : ℝ) * Real.log 3 ≤ 2 * (d : ℝ) * (N : ℝ) ^ 5 := by
      calc ((d * N ^ 2 : ℕ) : ℝ) * Real.log 3
          ≤ (d : ℝ) * (N : ℝ) ^ 2 * 2 := by push_cast; gcongr
        _ ≤ (d : ℝ) * (N : ℝ) ^ 5 * 2 := by gcongr
        _ = 2 * (d : ℝ) * (N : ℝ) ^ 5 := by ring
    have h2 : ((2 * D + 2 : ℕ) : ℝ) * Real.log ((P + 1 : ℕ) : ℝ) ≤
        3 * (d : ℝ) * (1 + KP) * (N : ℝ) ^ 5 := by
      have hlogP1_nn : 0 ≤ Real.log ((P + 1 : ℕ) : ℝ) := Real.log_nonneg (by
        have : (1 : ℝ) ≤ P := mod_cast hP_ge1
        push_cast; linarith)
      calc ((2 * D + 2 : ℕ) : ℝ) * Real.log ((P + 1 : ℕ) : ℝ)
          ≤ (3 * (d : ℝ) * (N : ℝ) ^ 2) * ((1 + KP) * (N : ℝ) ^ 3) := by gcongr
        _ = 3 * (d : ℝ) * (1 + KP) * (N : ℝ) ^ 5 := by ring
    dsimp only [KB]
    linarith
  have hB_le_exp : (B : ℝ) ≤ Real.exp (KB * (N : ℝ) ^ 5) := by
    rw [← Real.exp_log hB_pos]
    exact Real.exp_le_exp.2 hlogB
  have h_term1 : (B : ℝ) * (Real.log (B : ℝ) / Real.log 2) ≤
      2 * Real.exp (2 * KB * (N : ℝ) ^ 5) := by
    have hlogB_nn : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (mod_cast hB_ge1)
    have hdiv : Real.log (B : ℝ) / Real.log 2 ≤ 2 * (B : ℝ) := by
      rw [div_le_iff₀ hlog2_pos]
      calc Real.log (B : ℝ) ≤ (B : ℝ) := hlog_le_self _ hB_pos
        _ = 2 * (B : ℝ) * (1 / 2) := by ring
        _ ≤ 2 * (B : ℝ) * Real.log 2 := by gcongr
    calc (B : ℝ) * (Real.log (B : ℝ) / Real.log 2)
        ≤ (B : ℝ) * (2 * (B : ℝ)) := by gcongr
      _ = 2 * (B : ℝ) ^ 2 := by ring
      _ ≤ 2 * (Real.exp (KB * (N : ℝ) ^ 5)) ^ 2 := by gcongr
      _ = 2 * Real.exp (2 * KB * (N : ℝ) ^ 5) := by
          rw [← Real.exp_nat_mul]; congr 2; push_cast; ring
  have h_term23 : ((d * N ^ 2 : ℕ) : ℝ) * (Real.log 3 / Real.log 2) + ((n / 2 : ℕ) : ℝ) + 3 ≤
      (6 * (d : ℝ) + 4) * Real.exp (2 * KB * (N : ℝ) ^ 5) := by
    have hlog3_div : Real.log 3 / Real.log 2 ≤ 6 := by
      rw [div_le_iff₀ hlog2_pos]
      have hlog3 : Real.log 3 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      linarith
    have hN2_le_exp : (N : ℝ) ^ 2 ≤ Real.exp (2 * KB * (N : ℝ) ^ 5) := by
      have hKB_ge1 : 1 ≤ 2 * KB := by
        dsimp only [KB]; nlinarith
      have hN2_le_N5 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 5 := pow_le_pow_right₀ hN_ge1 (by norm_num)
      calc (N : ℝ) ^ 2 ≤ 2 * KB * (N : ℝ) ^ 5 := by nlinarith
        _ ≤ Real.exp (2 * KB * (N : ℝ) ^ 5) := (Real.add_one_le_exp _).trans' (by linarith)
    have hdiv2 : ((n / 2 : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
      have h1 : n / 2 ≤ n := Nat.div_le_self n 2
      have h2 : n ≤ N := by omega
      have h3 : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
      exact_mod_cast h1.trans (h2.trans h3)
    have h3_le : (3 : ℝ) ≤ 3 * (N : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN_ge1
      linarith
    have h1 : ((d * N ^ 2 : ℕ) : ℝ) * (Real.log 3 / Real.log 2) ≤ 6 * (d : ℝ) * (N : ℝ) ^ 2 := by
      push_cast; nlinarith
    calc ((d * N ^ 2 : ℕ) : ℝ) * (Real.log 3 / Real.log 2) + ((n / 2 : ℕ) : ℝ) + 3
        ≤ (6 * (d : ℝ) + 4) * (N : ℝ) ^ 2 := by linarith
      _ ≤ (6 * (d : ℝ) + 4) * Real.exp (2 * KB * (N : ℝ) ^ 5) := by gcongr
  have hN5_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ 5 := one_le_pow₀ hN_ge1
  have hN5_le : (N : ℝ) ^ 5 ≤ 243 * (n : ℝ) ^ 5 := by
    have hN_le' : (N : ℝ) ≤ 3 * (n : ℝ) := mod_cast hN_le
    calc (N : ℝ) ^ 5 ≤ (3 * (n : ℝ)) ^ 5 := by gcongr
      _ = 243 * (n : ℝ) ^ 5 := by ring
  change (B : ℝ) * (Real.log (B : ℝ) / Real.log 2) +
      ((d * N ^ 2 : ℕ) : ℝ) * (Real.log 3 / Real.log 2) + ((n / 2 : ℕ) : ℝ) + 3 ≤
    Real.exp (243 * C₀ * (n : ℝ) ^ 5)
  calc (B : ℝ) * (Real.log (B : ℝ) / Real.log 2) +
        ((d * N ^ 2 : ℕ) : ℝ) * (Real.log 3 / Real.log 2) + ((n / 2 : ℕ) : ℝ) + 3
      ≤ (6 * (d : ℝ) + 6) * Real.exp (2 * KB * (N : ℝ) ^ 5) := by linarith
    _ ≤ Real.exp (6 * (d : ℝ) + 6) * Real.exp (2 * KB * (N : ℝ) ^ 5) := by
        gcongr; exact (Real.add_one_le_exp _).trans' (by linarith)
    _ = Real.exp ((6 * (d : ℝ) + 6) + 2 * KB * (N : ℝ) ^ 5) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (C₀ * (N : ℝ) ^ 5) := by
        apply Real.exp_le_exp.2
        dsimp only [C₀]
        nlinarith
    _ ≤ Real.exp (243 * C₀ * (n : ℝ) ^ 5) := by
        apply Real.exp_le_exp.2
        nlinarith

/-- **Deduction of `ERH.FixedFieldTorsionInput` from the explicit cell/level-`3`/Hurewicz bound
(`GoldbachResearch` PR `#1401`, `fixed-field-torsion-block-input.md` §2 eqs. (1)–(5), Roadmap
§10.10):** any `2`-primary torsion exponent sequence `v₂ExpKTors` bounded by
`ERH.fixedFieldTorsionExplicitBound [F : ℚ] |disc F| n` for all `n ≥ 2` satisfies
`ERH.FixedFieldTorsionInput F v₂ExpKTors` (`v₂ExpKTors n ≤ exp (C_F * n ^ 5)`). -/
theorem ERH.fixedFieldTorsionInput_of_explicitBound (F : Type) [Field F] [NumberField F]
    (v₂ExpKTors : ℕ → ℕ)
    (h_expl : 1 < Module.finrank ℚ F → ∀ n : ℕ, 2 ≤ n →
      (v₂ExpKTors n : ℝ) ≤
        ERH.fixedFieldTorsionExplicitBound (Module.finrank ℚ F)
          (NumberField.discr F).natAbs n) :
    ERH.FixedFieldTorsionInput F v₂ExpKTors := by
  intro hF
  have hdisc : 1 ≤ (NumberField.discr F).natAbs :=
    Nat.one_le_iff_ne_zero.2 (Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero F))
  obtain ⟨C_F, hC_pos, hC⟩ := fixedFieldTorsionExplicitBound_le_exp hF hdisc
  exact ⟨C_F, hC_pos, fun n hn ↦ (h_expl hF n hn).trans (hC n hn)⟩

end FixedFieldTorsion

/-! ## Part 2: Ultrametric block pigeonhole and fixed-host reduction (`fixed-field-torsion-block-input.md` §3 & `global-dyadic-consumer-investigation.md` §4) -/

section BlockPigeonhole

/-- Ultrametric inequality for `PadicInt.valuation` on `ℤ_[2]`: if `x ≠ y`, then
`min (x - w).valuation (y - w).valuation ≤ (x - y).valuation`. -/
private lemma min_valuation_sub_le_valuation_sub (x y w : ℤ_[2]) (hxy : x ≠ y) :
    min (x - w).valuation (y - w).valuation ≤ (x - y).valuation := by
  have hsub : x - y ≠ 0 := sub_ne_zero.2 hxy
  have hnorm : ‖x - y‖ ≤ max ‖x - w‖ ‖y - w‖ := by
    have h_eq : ((x - y : ℤ_[2]) : ℚ_[2]) = ((x - w : ℤ_[2]) : ℚ_[2]) - ((y - w : ℤ_[2]) : ℚ_[2]) := by
      push_cast; ring
    rw [PadicInt.norm_def, PadicInt.norm_def, PadicInt.norm_def, h_eq, sub_eq_add_neg]
    have h1 := IsUltrametricDist.norm_add_le_max
      ((x - w : ℤ_[2]) : ℚ_[2]) (-((y - w : ℤ_[2]) : ℚ_[2]))
    rwa [norm_neg] at h1
  have h_le_of (a : ℤ_[2]) (ha : ‖x - y‖ ≤ ‖a‖) : a.valuation ≤ (x - y).valuation := by
    by_cases ha0 : a = 0
    · exfalso
      rw [ha0, norm_zero] at ha
      exact not_lt.2 ha (norm_pos_iff.2 hsub)
    · rw [PadicInt.norm_def, PadicInt.norm_def,
        Padic.norm_eq_zpow_neg_valuation (PadicInt.coe_ne_zero.2 hsub),
        Padic.norm_eq_zpow_neg_valuation (PadicInt.coe_ne_zero.2 ha0)] at ha
      simp only [PadicInt.valuation_coe, Nat.cast_ofNat] at ha
      have h_z : -(↑(x - y).valuation : ℤ) ≤ -(↑a.valuation : ℤ) :=
        (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 ha
      omega
  rcases le_total ‖x - w‖ ‖y - w‖ with h | h
  · rw [max_eq_right h] at hnorm
    exact (min_le_right _ _).trans (h_le_of (y - w) hnorm)
  · rw [max_eq_left h] at hnorm
    exact (min_le_left _ _).trans (h_le_of (x - w) hnorm)

/-- For distinct natural numbers `e₁ ≠ e₂`, `2 ^ ((e₁ : ℤ_[2]) - (e₂ : ℤ_[2])).valuation ≤ max e₁ e₂`. -/
private lemma two_pow_valuation_sub_nat_le (e₁ e₂ : ℕ) (hne : e₁ ≠ e₂) :
    2 ^ (((e₁ : ℤ_[2]) - (e₂ : ℤ_[2])).valuation) ≤ max e₁ e₂ := by
  have hsub_ne : (e₁ : ℤ_[2]) - (e₂ : ℤ_[2]) ≠ 0 := by
    intro h0
    exact hne (Nat.cast_injective (sub_eq_zero.1 h0))
  have hval_eq : (((e₁ : ℤ_[2]) - (e₂ : ℤ_[2])).valuation) =
      ((Int.natAbs ((e₁ : ℤ) - (e₂ : ℤ)) : ℕ) : ℤ_[2]).valuation := by
    have hnorm_eq : ‖(e₁ : ℤ_[2]) - (e₂ : ℤ_[2])‖ =
        ‖((Int.natAbs ((e₁ : ℤ) - (e₂ : ℤ)) : ℕ) : ℤ_[2])‖ := by
      rcases le_total e₁ e₂ with h | h
      · have habs : Int.natAbs ((e₁ : ℤ) - (e₂ : ℤ)) = e₂ - e₁ := by omega
        rw [habs, Nat.cast_sub h, norm_sub_rev]
      · have habs : Int.natAbs ((e₁ : ℤ) - (e₂ : ℤ)) = e₁ - e₂ := by omega
        rw [habs, Nat.cast_sub h]
    have hnat_ne : ((Int.natAbs ((e₁ : ℤ) - (e₂ : ℤ)) : ℕ) : ℤ_[2]) ≠ 0 := by
      rw [← norm_ne_zero_iff, ← hnorm_eq, norm_ne_zero_iff]
      exact hsub_ne
    rw [PadicInt.norm_def, PadicInt.norm_def,
      Padic.norm_eq_zpow_neg_valuation (PadicInt.coe_ne_zero.2 hsub_ne),
      Padic.norm_eq_zpow_neg_valuation (PadicInt.coe_ne_zero.2 hnat_ne)] at hnorm_eq
    simp only [PadicInt.valuation_coe, Nat.cast_ofNat] at hnorm_eq
    have h_z := (zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1))
      hnorm_eq
    omega
  set d : ℕ := Int.natAbs ((e₁ : ℤ) - (e₂ : ℤ))
  have hd_pos : 0 < d := Int.natAbs_pos.2 (sub_ne_zero.2 (by exact_mod_cast hne))
  have hd_le : d ≤ max e₁ e₂ := by omega
  have h_padic : ((d : ℤ_[2]).valuation) = multiplicity 2 d := by
    rw [PadicInt.valuation]
    have h1 : ((d : ℤ_[2]) : ℚ_[2]) = (d : ℚ_[2]) := by simp
    rw [h1, Padic.valuation_natCast d]
    exact Int.toNat_natCast (multiplicity 2 d)
  rw [hval_eq, h_padic]
  exact (Nat.le_of_dvd hd_pos (pow_multiplicity_dvd 2 d)).trans hd_le

/-- For any `c > 0`, `K : ℝ`, and exponent `k : ℕ`, eventually for large `s : ℝ` we have
`K * s ^ k < Real.exp (Real.exp (c * Real.sqrt (s * Real.log s)) / 2)`. -/
private lemma eventually_mul_pow_lt_exp_exp_sqrt (c K : ℝ) (hc : 0 < c) (k : ℕ) :
    ∀ᶠ s : ℝ in atTop, K * s ^ k < Real.exp (Real.exp (c * Real.sqrt (s * Real.log s)) / 2) := by
  have h1 : ∀ᶠ s : ℝ in atTop, (max K 1) + (k : ℝ) * Real.log s <
      Real.exp (c * Real.sqrt (s * Real.log s)) / 2 := by
    have h_lim : Tendsto (fun s : ℝ ↦ c * Real.sqrt (s * Real.log s) - Real.log s) atTop atTop := by
      have h_sqrt_div : Tendsto (fun s : ℝ ↦ Real.log s / Real.sqrt s) atTop (𝓝 0) := by
        have h := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
        simpa [Real.sqrt_eq_rpow] using h.tendsto_div_nhds_zero
      have h_sub : ∀ᶠ s : ℝ in atTop, (c / 2) * Real.sqrt s ≤
          c * Real.sqrt (s * Real.log s) - Real.log s := by
        filter_upwards [eventually_ge_atTop (Real.exp 1),
          h_sqrt_div.eventually (gt_mem_nhds (show (0 : ℝ) < c / 2 by positivity))]
          with s hs hdiv
        have hs_pos : 0 < s := (Real.exp_pos 1).trans_le hs
        have hlog_ge : 1 ≤ Real.log s := by
          rw [Real.le_log_iff_exp_le hs_pos]; exact hs
        have hsqrt_le : Real.sqrt s ≤ Real.sqrt (s * Real.log s) :=
          Real.sqrt_le_sqrt (by nlinarith)
        have hlog_lt : Real.log s < (c / 2) * Real.sqrt s :=
          (div_lt_iff₀ (Real.sqrt_pos.2 hs_pos)).1 hdiv
        nlinarith
      exact tendsto_atTop_mono' atTop h_sub
        (((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).congr (fun s ↦
          (Real.sqrt_eq_rpow s).symm)).const_mul_atTop (by positivity))
    filter_upwards [eventually_ge_atTop (Real.exp 1),
      h_lim.eventually_ge_atTop (Real.log (2 * (max K 1 + (k : ℝ) + 1)))] with s hs h_ge
    have hs_pos : 0 < s := (Real.exp_pos 1).trans_le hs
    have hlog_ge : 1 ≤ Real.log s := by rw [Real.le_log_iff_exp_le hs_pos]; exact hs
    have h_exp_ge : 2 * (max K 1 + (k : ℝ) + 1) * s ≤
        Real.exp (c * Real.sqrt (s * Real.log s)) := by
      have h_le : Real.log (2 * (max K 1 + (k : ℝ) + 1)) + Real.log s ≤
          c * Real.sqrt (s * Real.log s) := by linarith
      calc 2 * (max K 1 + (k : ℝ) + 1) * s
          = Real.exp (Real.log (2 * (max K 1 + (k : ℝ) + 1)) + Real.log s) := by
            rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_log hs_pos]
        _ ≤ Real.exp (c * Real.sqrt (s * Real.log s)) := Real.exp_le_exp.2 h_le
    have hlog_le_s : Real.log s ≤ s := (Real.log_le_sub_one_of_pos hs_pos).trans (by linarith)
    have hs_ge1 : 1 ≤ s := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h_lhs : max K 1 + (k : ℝ) * Real.log s < (max K 1 + (k : ℝ) + 1) * s := by
      have hm : 1 ≤ max K 1 := le_max_right K 1
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ), h1] with s hs h_lt
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  have hK_le : K * s ^ k ≤ Real.exp (max K 1 + (k : ℝ) * Real.log s) := by
    calc K * s ^ k ≤ max K 1 * s ^ k := by gcongr; exact le_max_left _ _
      _ ≤ Real.exp (max K 1) * Real.exp ((k : ℝ) * Real.log s) := by
          gcongr
          · exact (Real.add_one_le_exp _).trans' (by linarith)
          · rw [Real.exp_nat_mul, Real.exp_log hs_pos]
      _ = Real.exp (max K 1 + (k : ℝ) * Real.log s) := (Real.exp_add _ _).symm
  exact hK_le.trans_lt (Real.exp_lt_exp.2 h_lt)

/-- For any `A B : ℝ` and `k : ℕ`, eventually for large `u : ℝ` we have
`A + B * u ^ k ≤ Real.exp (Real.sqrt (u * Real.log u))`. -/
private lemma eventually_poly_le_exp_sqrt (A B : ℝ) (k : ℕ) :
    ∀ᶠ u : ℝ in atTop, A + B * u ^ k ≤ Real.exp (Real.sqrt (u * Real.log u)) := by
  let m : ℕ := k + 1
  have h_sub : Tendsto (fun u : ℝ ↦ Real.sqrt (u * Real.log u) - (m : ℝ) * Real.log u)
      atTop atTop := by
    have h_lim := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
    have h_ev : ∀ᶠ u : ℝ in atTop, (1 / 2 : ℝ) * Real.sqrt u ≤
        Real.sqrt (u * Real.log u) - (m : ℝ) * Real.log u := by
      filter_upwards [eventually_ge_atTop (Real.exp 1),
        h_lim.tendsto_div_nhds_zero.eventually
          (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * (m : ℝ)) by positivity))] with u hu hdiv
      have hu_pos : 0 < u := (Real.exp_pos 1).trans_le hu
      have hlog_ge : 1 ≤ Real.log u := by rw [Real.le_log_iff_exp_le hu_pos]; exact hu
      have hsq : Real.sqrt u ≤ Real.sqrt (u * Real.log u) :=
        Real.sqrt_le_sqrt (by nlinarith)
      have hlog_lt : Real.log u < (1 / (2 * (m : ℝ))) * Real.sqrt u := by
        rw [Real.sqrt_eq_rpow]
        exact (div_lt_iff₀ (Real.rpow_pos_of_pos hu_pos _)).1 hdiv
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.succ_pos k)
      have hmlog : (m : ℝ) * Real.log u < (1 / 2 : ℝ) * Real.sqrt u := by
        have := mul_lt_mul_of_pos_left hlog_lt hm_pos
        have h_simp : (m : ℝ) * (1 / (2 * (m : ℝ)) * Real.sqrt u) = (1 / 2 : ℝ) * Real.sqrt u := by
          field_simp
        linarith
      linarith
    exact tendsto_atTop_mono' atTop h_ev
      (((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).congr (fun s ↦
        (Real.sqrt_eq_rpow s).symm)).const_mul_atTop (by positivity))
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    h_sub.eventually_ge_atTop (Real.log (|A| + |B| + 1))] with u hu h_ge
  have hu_pos : 0 < u := zero_lt_one.trans_le hu
  have h1 : (1 : ℝ) ≤ u ^ m := one_le_pow₀ hu
  have h2 : u ^ k ≤ u ^ m := pow_le_pow_right₀ hu (Nat.le_succ k)
  have h_lhs : A + B * u ^ k ≤ (|A| + |B| + 1) * u ^ m := by
    have hA : A ≤ |A| := le_abs_self A
    have hB : B ≤ |B| := le_abs_self B
    have huk_nn : 0 ≤ u ^ k := pow_nonneg hu_pos.le k
    have hA' : A ≤ |A| * u ^ m := hA.trans (le_mul_of_one_le_right (abs_nonneg A) h1)
    have hB' : B * u ^ k ≤ |B| * u ^ m :=
      (mul_le_mul_of_nonneg_right hB huk_nn).trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg B))
    linarith [h1]
  calc A + B * u ^ k ≤ (|A| + |B| + 1) * u ^ m := h_lhs
    _ = Real.exp (Real.log (|A| + |B| + 1) + (m : ℝ) * Real.log u) := by
        rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_nat_mul, Real.exp_log hu_pos]
    _ ≤ Real.exp (Real.sqrt (u * Real.log u)) := Real.exp_le_exp.2 (by linarith)

/-- **Ultrametric block pigeonhole lemma (`GoldbachResearch` PR `#1401`,
`fixed-field-torsion-block-input.md` §3 eqs. (7)–(8) & `global-dyadic-consumer-investigation.md` §4
eq. (8)):** let `w : Fin R → ℤ_[2]` be finitely many exceptional `2`-adic weights (none a positive
integer) satisfying `v₂(e - w r) ≤ exp (C * (e + 1) ^ a)` for all `e ≥ 1`. Then for any `c > 0`,
`B > 0`, and arbitrarily large `M`, there exists `U ≥ M` (`U ≥ 4`) such that throughout the whole
logarithmic block `[U, U ^ 2]` (ratio `V / U = U ≥ M`), simultaneously for every weight `w r` and
every integer `1 ≤ e ≤ exp (B * U ^ 2)`,
`v₂(e - w r) ≤ exp (exp (c * √(U * log U)) / 2)`. -/
theorem ERH.exists_good_block_of_weight_bound {R a : ℕ} {w : Fin R → ℤ_[2]}
    {C : ℝ} (hC : 0 < C)
    (hw_bound : ∀ (r : Fin R) (e : ℕ), 0 < e →
      (((e : ℤ_[2]) - w r).valuation : ℝ) ≤ Real.exp (C * ((e + 1 : ℕ) : ℝ) ^ a))
    {c B : ℝ} (hc : 0 < c) (hB : 0 < B) (M : ℝ) :
    ∃ U : ℝ, M ≤ U ∧ 4 ≤ U ∧
      ∀ (r : Fin R) (e : ℕ), 0 < e → (e : ℝ) ≤ Real.exp (B * U ^ 2) →
        (((e : ℤ_[2]) - w r).valuation : ℝ) ≤
          Real.exp (Real.exp (c * Real.sqrt (U * Real.log U)) / 2) := by
  -- Choose `s ≥ max M 4` large enough for both the ultrametric distinct-integer contradiction and
  -- the one-step jump `S_{i+1} = S_i ^ 4`.
  have h_ultra := eventually_mul_pow_lt_exp_exp_sqrt c (2 * B) hc (2 * 4 ^ R)
  have h_jump : ∀ᶠ s : ℝ in atTop,
      (a : ℝ) * B + 1 ≤ 2 * c * Real.sqrt (Real.log s) ∧
      2 * (C * (2 : ℝ) ^ a) < Real.exp (s ^ 2) := by
    have h_log_sqrt : Tendsto (fun s : ℝ ↦ 2 * c * Real.sqrt (Real.log s)) atTop atTop :=
      (((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).congr (fun x ↦
        (Real.sqrt_eq_rpow x).symm)).comp Real.tendsto_log_atTop).const_mul_atTop (by positivity)
    have h_exp_sq : Tendsto (fun s : ℝ ↦ Real.exp (s ^ 2)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_pow_atTop (by norm_num))
    exact (h_log_sqrt.eventually_ge_atTop ((a : ℝ) * B + 1)).and
      (h_exp_sq.eventually_gt_atTop (2 * (C * (2 : ℝ) ^ a)))
  obtain ⟨s, ⟨⟨⟨hs_M, hs_4⟩, hs_ultra⟩, hs_jump1, hs_jump2⟩⟩ :=
    ((((eventually_ge_atTop M).and (eventually_ge_atTop (4 : ℝ))).and h_ultra).and h_jump).exists
  let S (i : Fin (R + 1)) : ℝ := s ^ (4 ^ (i : ℕ))
  let Z (i : Fin (R + 1)) : ℝ := Real.exp (Real.exp (c * Real.sqrt (S i * Real.log (S i))) / 2)
  have hs_ge1 : 1 ≤ s := by linarith
  have hS_ge_s (i : Fin (R + 1)) : s ≤ S i := by
    have h1 : 1 ≤ 4 ^ (i : ℕ) := Nat.one_le_pow _ _ (by norm_num)
    simpa [S] using pow_le_pow_right₀ hs_ge1 h1
  have hS_mono : Monotone S := fun i j hij ↦
    pow_le_pow_right₀ hs_ge1 (Nat.pow_le_pow_right (by norm_num) hij)
  have hZ_mono : Monotone Z := fun i j hij ↦ by
    apply Real.exp_le_exp.2
    have h1 : 0 ≤ Real.log (S i) := Real.log_nonneg (hs_ge1.trans (hS_ge_s i))
    have h2 : S i ≤ S j := hS_mono hij
    have h3 : Real.log (S i) ≤ Real.log (S j) := Real.log_le_log (by linarith [hS_ge_s i]) h2
    have h4 : S i * Real.log (S i) ≤ S j * Real.log (S j) :=
      mul_le_mul h2 h3 h1 (by linarith [hS_ge_s j])
    exact div_le_div_of_nonneg_right
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h4) hc.le))
      (by norm_num)
  by_contra h_all_fail
  push Not at h_all_fail
  have h_fail (i : Fin (R + 1)) : ∃ (r : Fin R) (e : ℕ),
      0 < e ∧ (e : ℝ) ≤ Real.exp (B * (S i) ^ 2) ∧
      Z i < (((e : ℤ_[2]) - w r).valuation : ℝ) :=
    h_all_fail (S i) (hs_M.trans (hS_ge_s i)) (hs_4.trans (hS_ge_s i))
  choose r e he_pos he_le he_gt using h_fail
  obtain ⟨i₀, j₀, hne_ij, hr_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt r (by simp)
  -- Order `i < j`.
  obtain ⟨i, j, hij, hr_ij⟩ : ∃ i j : Fin (R + 1), i < j ∧ r i = r j := by
    rcases lt_or_gt_of_ne hne_ij with h | h
    · exact ⟨i₀, j₀, h, hr_eq⟩
    · exact ⟨j₀, i₀, h, hr_eq.symm⟩
  -- Step 1: Ultrametricity forces `e i = e j`.
  have he_eq : e i = e j := by
    by_contra he_ne
    have hmin_le : min (((e i : ℤ_[2]) - w (r i)).valuation) (((e j : ℤ_[2]) - w (r i)).valuation) ≤
        (((e i : ℤ_[2]) - (e j : ℤ_[2])).valuation) :=
      min_valuation_sub_le_valuation_sub (e i : ℤ_[2]) (e j : ℤ_[2]) (w (r i))
        (fun h ↦ he_ne (Nat.cast_injective h))
    have hZ0_lt : Z 0 < (((e i : ℤ_[2]) - (e j : ℤ_[2])).valuation : ℝ) := by
      have hi_gt : Z 0 < (((e i : ℤ_[2]) - w (r i)).valuation : ℝ) :=
        (hZ_mono (Fin.zero_le i)).trans_lt (he_gt i)
      have hj_gt : Z 0 < (((e j : ℤ_[2]) - w (r i)).valuation : ℝ) := by
        rw [hr_ij]
        exact (hZ_mono (Fin.zero_le j)).trans_lt (he_gt j)
      have hmin_lt : Z 0 < ((min (((e i : ℤ_[2]) - w (r i)).valuation)
          (((e j : ℤ_[2]) - w (r i)).valuation) : ℕ) : ℝ) := by
        rw [Nat.cast_min]
        exact lt_min hi_gt hj_gt
      exact hmin_lt.trans_le (mod_cast hmin_le)
    have hmax_le : ((max (e i) (e j) : ℕ) : ℝ) ≤ Real.exp (B * (S ⟨R, Nat.lt_succ_self R⟩) ^ 2) := by
      rw [Nat.cast_max]
      refine max_le ((he_le i).trans (Real.exp_le_exp.2 ?_))
        ((he_le j).trans (Real.exp_le_exp.2 ?_))
      · exact mul_le_mul_of_nonneg_left
          (sq_le_sq' (by linarith [hS_ge_s i, hS_ge_s ⟨R, Nat.lt_succ_self R⟩])
            (hS_mono (Nat.le_of_lt_succ i.isLt))) hB.le
      · exact mul_le_mul_of_nonneg_left
          (sq_le_sq' (by linarith [hS_ge_s j, hS_ge_s ⟨R, Nat.lt_succ_self R⟩])
            (hS_mono (Nat.le_of_lt_succ j.isLt))) hB.le
    have hpow_le : (2 : ℝ) ^ (((e i : ℤ_[2]) - (e j : ℤ_[2])).valuation) ≤
        Real.exp (B * (S ⟨R, Nat.lt_succ_self R⟩) ^ 2) := by
      have hcast : (2 : ℝ) ^ (((e i : ℤ_[2]) - (e j : ℤ_[2])).valuation) ≤
          ((max (e i) (e j) : ℕ) : ℝ) := by
        exact_mod_cast two_pow_valuation_sub_nat_le (e i) (e j) he_ne
      exact hcast.trans hmax_le
    have hval_le : (((e i : ℤ_[2]) - (e j : ℤ_[2])).valuation : ℝ) ≤
        2 * B * s ^ (2 * 4 ^ R) := by
      have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have := Real.log_two_gt_d9; linarith
      have hlog_pow : (((e i : ℤ_[2]) - (e j : ℤ_[2])).valuation : ℝ) * Real.log 2 ≤
          B * (S ⟨R, Nat.lt_succ_self R⟩) ^ 2 := by
        calc (((e i : ℤ_[2]) - (e j : ℤ_[2])).valuation : ℝ) * Real.log 2
            = Real.log ((2 : ℝ) ^ (((e i : ℤ_[2]) - (e j : ℤ_[2])).valuation)) := by
              rw [Real.log_pow]
          _ ≤ Real.log (Real.exp (B * (S ⟨R, Nat.lt_succ_self R⟩) ^ 2)) :=
              Real.log_le_log (by positivity) hpow_le
          _ = B * (S ⟨R, Nat.lt_succ_self R⟩) ^ 2 := Real.log_exp _
      have hSR_sq : (S ⟨R, Nat.lt_succ_self R⟩) ^ 2 = s ^ (2 * 4 ^ R) := by
        dsimp only [S]
        rw [← pow_mul, mul_comm]
      rw [hSR_sq] at hlog_pow
      nlinarith [Nat.cast_nonneg (α := ℝ) (((e i : ℤ_[2]) - (e j : ℤ_[2])).valuation)]
    have hZ0_eq : Z 0 = Real.exp (Real.exp (c * Real.sqrt (s * Real.log s)) / 2) := by
      simp [Z, S]
    rw [hZ0_eq] at hZ0_lt
    linarith
  -- Step 2: The fixed-field growth bound at `i` is beaten by `Z j` at `j ≥ i + 1`.
  have hSj_ge : (S i) ^ 4 ≤ S j := by
    have h_exp : 4 ^ ((i : ℕ) + 1) ≤ 4 ^ (j : ℕ) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hij)
    calc (S i) ^ 4 = s ^ (4 ^ ((i : ℕ) + 1)) := by
          dsimp only [S]; rw [← pow_mul, pow_succ]
      _ ≤ s ^ (4 ^ (j : ℕ)) := pow_le_pow_right₀ hs_ge1 h_exp
  have hSi_ge4 : 4 ≤ S i := hs_4.trans (hS_ge_s i)
  have hSi_pos : 0 < S i := by linarith
  have hlog_Si_ge : Real.log s ≤ Real.log (S i) :=
    Real.log_le_log (by linarith) (hS_ge_s i)
  have hlog_s_pos : 0 < Real.log s := Real.log_pos (by linarith)
  have hsqrt_Sj : 2 * (S i) ^ 2 * Real.sqrt (Real.log s) ≤ Real.sqrt (S j * Real.log (S j)) := by
    have h1 : (S i) ^ 4 * (4 * Real.log s) ≤ S j * Real.log (S j) := by
      have hlog_pow4 : Real.log ((S i) ^ 4) = 4 * Real.log (S i) := by
        rw [Real.log_pow]
        norm_num
      have hlog_Sj : 4 * Real.log s ≤ Real.log (S j) := by
        calc 4 * Real.log s ≤ 4 * Real.log (S i) := by linarith
          _ = Real.log ((S i) ^ 4) := hlog_pow4.symm
          _ ≤ Real.log (S j) := Real.log_le_log (by positivity) hSj_ge
      nlinarith [pow_pos hSi_pos 4]
    calc 2 * (S i) ^ 2 * Real.sqrt (Real.log s)
        = Real.sqrt ((S i) ^ 4 * (4 * Real.log s)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
            show (S i) ^ 4 = ((S i) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity),
            show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          ring
      _ ≤ Real.sqrt (S j * Real.log (S j)) := Real.sqrt_le_sqrt h1
  have h_upper : (((e j : ℤ_[2]) - w (r j)).valuation : ℝ) ≤
      Real.exp (C * (2 : ℝ) ^ a * Real.exp ((a : ℝ) * B * (S i) ^ 2)) := by
    have hej_le : (e j : ℝ) ≤ Real.exp (B * (S i) ^ 2) := he_eq ▸ he_le i
    have hej1 : ((e j + 1 : ℕ) : ℝ) ≤ 2 * Real.exp (B * (S i) ^ 2) := by
      have h1 : (1 : ℝ) ≤ Real.exp (B * (S i) ^ 2) := Real.one_le_exp (by positivity)
      push_cast; linarith
    refine (hw_bound (r j) (e j) (he_pos j)).trans (Real.exp_le_exp.2 ?_)
    calc C * ((e j + 1 : ℕ) : ℝ) ^ a
        ≤ C * (2 * Real.exp (B * (S i) ^ 2)) ^ a := by gcongr
      _ = C * (2 : ℝ) ^ a * Real.exp ((a : ℝ) * B * (S i) ^ 2) := by
          rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
  have h_lower : C * (2 : ℝ) ^ a * Real.exp ((a : ℝ) * B * (S i) ^ 2) <
      Real.exp (c * Real.sqrt (S j * Real.log (S j))) / 2 := by
    have h_exp_prod : Real.exp ((S i) ^ 2) * Real.exp ((a : ℝ) * B * (S i) ^ 2) ≤
        Real.exp (c * Real.sqrt (S j * Real.log (S j))) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      calc (S i) ^ 2 + (a : ℝ) * B * (S i) ^ 2
          = ((a : ℝ) * B + 1) * (S i) ^ 2 := by ring
        _ ≤ (2 * c * Real.sqrt (Real.log s)) * (S i) ^ 2 := by gcongr
        _ = c * (2 * (S i) ^ 2 * Real.sqrt (Real.log s)) := by ring
        _ ≤ c * Real.sqrt (S j * Real.log (S j)) := by gcongr
    have h_es_le : Real.exp (s ^ 2) ≤ Real.exp ((S i) ^ 2) :=
      Real.exp_le_exp.2 (sq_le_sq' (by linarith [hS_ge_s i]) (hS_ge_s i))
    have h_pos_e : 0 < Real.exp ((a : ℝ) * B * (S i) ^ 2) := Real.exp_pos _
    nlinarith
  have h_contra : (((e j : ℤ_[2]) - w (r j)).valuation : ℝ) < Z j :=
    h_upper.trans_lt (Real.exp_lt_exp.2 h_lower)
  linarith [he_gt j]

/-- **Fixed-field torsion implies `ERH.Target2_oddClasses_block k` (`GoldbachResearch` PR `#1401`,
`fixed-field-torsion-block-input.md` §§1–3 eqs. (1)–(9) & `global-dyadic-consumer-investigation.md`
§4):** if for every `P : New.Parameters k` there is a finite collection of fixed number fields
`F : Fin m → Type` (`1 < [F j : ℚ]`) satisfying the written `K`-theory torsion input
`ERH.FixedFieldTorsionInput (F j) (v₂ExpKTors j)`, together with finitely many exceptional `2`-adic
weights `w : Fin R → ℤ_[2]` satisfying the fixed-host specialization comparison
`v₂(e - w r) ≤ C_comp * (v₂ExpKTors j (2 * e) + 1)` (eq. (6)) and the stabilized odd-class length
bound `log X ≤ C₀ * (∑_r max_{1 ≤ e < t'} v₂(e - w r) + x^A)` (eq. (9)), then the block target
`ERH.Target2_oddClasses_block k` holds. -/
theorem ERH.target2_oddClasses_block_of_fixedFieldTorsion
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (h_stab : ∀ (P : New.Parameters k),
      ∃ (m R A : ℕ) (F : Fin m → Type) (_ : ∀ j, Field (F j)) (_ : ∀ j, NumberField (F j))
        (v₂ExpKTors : ∀ _ : Fin m, ℕ → ℕ) (w : Fin R → ℤ_[2]) (C_comp C₀ : ℝ),
        0 < C_comp ∧ 0 < C₀ ∧
        (∀ j, 1 < Module.finrank ℚ (F j)) ∧
        (∀ j, ERH.FixedFieldTorsionInput (F j) (v₂ExpKTors j)) ∧
        (∀ (r : Fin R) (e : ℕ), 0 < e →
          ∃ j : Fin m, (((e : ℤ_[2]) - w r).valuation : ℝ) ≤
            C_comp * ((v₂ExpKTors j (2 * e) : ℝ) + 1)) ∧
        (∀ (x s t' : ℕ), 2 ≤ x → ((P.q₁ s * P.d + t' + 3 : ℕ) : ℝ) ≤ (x : ℝ) ^ 13 →
          ∃ X : ℕ, X ≠ 0 ∧
            Real.log X ≤
              C₀ * (∑ r : Fin R, (Finset.Ico 1 t').sup fun e ↦ ((e : ℤ_[2]) - w r).valuation) +
                C₀ * (x : ℝ) ^ A ∧
            ∀ (ℓ : ℕ) [New.ThePrime ℓ], ∀ᶠ O : New.CoeffRing ℓ in Filter.atTop,
              ∀ e < t', ∀ ν : ℕ,
                Module.length O (New.Selmer.shaOdd ℓ (P.E s) O e ν) ≤
                  IsDiscreteValuationRing.addVal O X)) :
    ERH.Target2_oddClasses_block k := by
  intro P
  obtain ⟨m, R, A, F, hField, hNF, v₂ExpKTors, w, C_comp, C₀, hCcomp_pos, hC₀_pos,
    hF_deg, hF_tors, hw_comp, hX_stab⟩ := h_stab P
  let _ := hField
  let _ := hNF
  -- Uniform constant `C_unif` absorbing `C_F j`, `C_comp`, and `2^5 = 32` across the finite family.
  have hC_each (j : Fin m) : ∃ C_F : ℝ, 0 < C_F ∧ ∀ n : ℕ, 2 ≤ n →
      (v₂ExpKTors j n : ℝ) ≤ Real.exp (C_F * (n : ℝ) ^ 5) :=
    hF_tors j (hF_deg j)
  choose C_F hCF_pos hCF_le using hC_each
  let C_max : ℝ := Finset.univ.sup' ⟨0, by simp⟩ (fun j : Fin (m + 1) ↦
    if h : (j : ℕ) < m then C_F ⟨j, h⟩ else 1)
  have hC_max_ge (j : Fin m) : C_F j ≤ C_max := by
    have hj : (⟨j.1, Nat.lt_succ_of_lt j.2⟩ : Fin (m + 1)) ∈ (Finset.univ : Finset (Fin (m + 1))) :=
      Finset.mem_univ _
    have hle := Finset.le_sup' (f := fun i : Fin (m + 1) ↦
      if h : (i : ℕ) < m then C_F ⟨i, h⟩ else 1) hj
    simpa [j.2] using hle
  have hC_max_pos : 0 < C_max := by
    have hj : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ∈ (Finset.univ : Finset (Fin (m + 1))) :=
      Finset.mem_univ _
    have hle := Finset.le_sup' (f := fun i : Fin (m + 1) ↦
      if h : (i : ℕ) < m then C_F ⟨i, h⟩ else 1) hj
    simp only [lt_self_iff_false, ↓reduceDIte] at hle
    linarith
  let C_unif : ℝ := 32 * C_max + 2 * C_comp + 2
  have hC_unif_pos : 0 < C_unif := by positivity
  have hw_bound (r : Fin R) (e : ℕ) (he : 0 < e) :
      (((e : ℤ_[2]) - w r).valuation : ℝ) ≤ Real.exp (C_unif * ((e + 1 : ℕ) : ℝ) ^ 5) := by
    obtain ⟨j, hj⟩ := hw_comp r e he
    have h2e : 2 ≤ 2 * e := by omega
    have hv := hCF_le j (2 * e) h2e
    have h2e_pow : ((2 * e : ℕ) : ℝ) ^ 5 ≤ 32 * ((e + 1 : ℕ) : ℝ) ^ 5 := by
      have : (e : ℝ) ≤ (e + 1 : ℕ) := by push_cast; linarith
      calc ((2 * e : ℕ) : ℝ) ^ 5 = 32 * (e : ℝ) ^ 5 := by push_cast; ring
        _ ≤ 32 * ((e + 1 : ℕ) : ℝ) ^ 5 := by gcongr
    have he1_pow : (1 : ℝ) ≤ ((e + 1 : ℕ) : ℝ) ^ 5 := one_le_pow₀ (by push_cast; linarith)
    have h_exp1 : (v₂ExpKTors j (2 * e) : ℝ) + 1 ≤
        2 * Real.exp (32 * C_max * ((e + 1 : ℕ) : ℝ) ^ 5) := by
      have h1 : Real.exp (C_F j * ((2 * e : ℕ) : ℝ) ^ 5) ≤
          Real.exp (32 * C_max * ((e + 1 : ℕ) : ℝ) ^ 5) := by
        apply Real.exp_le_exp.2
        calc C_F j * ((2 * e : ℕ) : ℝ) ^ 5
            ≤ C_max * (32 * ((e + 1 : ℕ) : ℝ) ^ 5) := by
              gcongr; exact hC_max_ge j
          _ = 32 * C_max * ((e + 1 : ℕ) : ℝ) ^ 5 := by ring
      have h_ge1 : 1 ≤ Real.exp (32 * C_max * ((e + 1 : ℕ) : ℝ) ^ 5) :=
        Real.one_le_exp (by positivity)
      linarith
    calc (((e : ℤ_[2]) - w r).valuation : ℝ)
        ≤ C_comp * (2 * Real.exp (32 * C_max * ((e + 1 : ℕ) : ℝ) ^ 5)) := by
          exact hj.trans (by gcongr)
      _ = (2 * C_comp) * Real.exp (32 * C_max * ((e + 1 : ℕ) : ℝ) ^ 5) := by ring
      _ ≤ Real.exp (2 * C_comp) * Real.exp (32 * C_max * ((e + 1 : ℕ) : ℝ) ^ 5) := by
          gcongr; exact (Real.add_one_le_exp _).trans' (by linarith)
      _ = Real.exp (2 * C_comp + 32 * C_max * ((e + 1 : ℕ) : ℝ) ^ 5) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (C_unif * ((e + 1 : ℕ) : ℝ) ^ 5) := by
          apply Real.exp_le_exp.2
          dsimp only [C_unif]
          nlinarith
  -- Use `c = 1` and `B = 13` in the ultrametric block pigeonhole lemma.
  refine ⟨1, one_pos, fun M ↦ ?_⟩
  -- Pick `M₀ ≥ max M 4` large enough that on any block `[U, U²]` with `U ≥ M₀`:
  -- (a) `2 * C₀ * (R + 1) ≤ exp (exp (√(U * log U)) / 2)`
  -- (b) `2 * C₀ * exp (A * U ^ 2) ≤ exp (exp (√(U * log U)))`
  have h_dom : ∀ᶠ U : ℝ in atTop,
      2 * C₀ * ((R : ℝ) + 1) ≤ Real.exp (Real.exp (Real.sqrt (U * Real.log U)) / 2) ∧
      Real.log (2 * C₀) + (A : ℝ) * U ^ 2 ≤ Real.exp (Real.sqrt (U * Real.log U)) :=
    ((eventually_mul_pow_lt_exp_exp_sqrt 1 (2 * C₀ * ((R : ℝ) + 1)) one_pos 0).mono
      fun U hU ↦ by simpa using hU.le).and
    (eventually_poly_le_exp_sqrt (Real.log (2 * C₀)) (A : ℝ) 2)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 h_dom
  obtain ⟨U, hU_ge, hU_4, hU_good⟩ :=
    ERH.exists_good_block_of_weight_bound hC_unif_pos hw_bound one_pos (by norm_num : (0 : ℝ) < 13)
      (max (max M 4) M₀)
  have hU_M : M ≤ U := (le_max_left M 4).trans ((le_max_left _ M₀).trans hU_ge)
  have hU_M₀ : M₀ ≤ U := (le_max_right _ M₀).trans hU_ge
  have hMU : M * U ≤ U ^ 2 := by nlinarith
  obtain ⟨hdom1, hdom2⟩ := hM₀ U hU_M₀
  refine ⟨U, U ^ 2, hU_M, hMU, fun x s t' hxU hxV hwin ↦ ?_⟩
  have hx_ge2 : 2 ≤ x := by
    have hlogx : 4 ≤ Real.log x := hU_4.trans hxU
    by_contra hx_lt
    have hx_le1 : x ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hx_le1 with rfl | rfl <;> simp at hlogx <;> linarith
  obtain ⟨X, hX_ne, hX_log, hX_odd⟩ := hX_stab x s t' hx_ge2 hwin
  refine ⟨X, hX_ne, ?_, hX_odd⟩
  have hx_pos : (0 : ℝ) < x := Nat.cast_pos.2 (by omega)
  have hlogx_ge4 : 4 ≤ Real.log x := hU_4.trans hxU
  have hlog_U_le : Real.log U ≤ Real.log (Real.log x) :=
    Real.log_le_log (by linarith) hxU
  have hsqrt_mono : Real.sqrt (U * Real.log U) ≤ Real.sqrt (Real.log x * Real.log (Real.log x)) := by
    apply Real.sqrt_le_sqrt
    have hlogU_nn : 0 ≤ Real.log U := Real.log_nonneg (by linarith)
    gcongr
  set E_val : ℝ := Real.exp (Real.sqrt (U * Real.log U))
  set E_x : ℝ := Real.exp (Real.sqrt (Real.log x * Real.log (Real.log x)))
  have hE_le : E_val ≤ E_x := Real.exp_le_exp.2 hsqrt_mono
  have hsup_le (r : Fin R) :
      (((Finset.Ico 1 t').sup fun e ↦ ((e : ℤ_[2]) - w r).valuation : ℕ) : ℝ) ≤
        Real.exp (E_val / 2) := by
    by_cases hne : (Finset.Ico 1 t').Nonempty
    · obtain ⟨e, he_mem, he_eq⟩ := Finset.exists_mem_eq_sup (Finset.Ico 1 t') hne
        (fun e ↦ ((e : ℤ_[2]) - w r).valuation)
      rw [he_eq]
      have he_pos : 0 < e := (Finset.mem_Ico.1 he_mem).1
      have he_lt : e < t' := (Finset.mem_Ico.1 he_mem).2
      have he_le_x13 : (e : ℝ) ≤ (x : ℝ) ^ 13 := by
        have h1 : (e : ℝ) ≤ ((P.q₁ s * P.d + t' + 3 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : e ≤ P.q₁ s * P.d + t' + 3)
        exact h1.trans hwin
      have he_le_exp : (e : ℝ) ≤ Real.exp (13 * U ^ 2) := by
        calc (e : ℝ) ≤ (x : ℝ) ^ 13 := he_le_x13
          _ = Real.exp (13 * Real.log x) := by
              rw [show (13 : ℝ) * Real.log x = ((13 : ℕ) : ℝ) * Real.log x by norm_num,
                Real.exp_nat_mul, Real.exp_log hx_pos]
          _ ≤ Real.exp (13 * U ^ 2) := Real.exp_le_exp.2 (by linarith)
      simpa only [one_mul, E_val] using hU_good r e he_pos he_le_exp
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sup_empty]
      simp only [bot_eq_zero', Nat.cast_zero]
      exact (Real.exp_pos _).le
  have h_sum_le : C₀ * (∑ r : Fin R,
      (((Finset.Ico 1 t').sup fun e ↦ ((e : ℤ_[2]) - w r).valuation : ℕ) : ℝ)) ≤
      Real.exp E_val / 2 := by
    calc C₀ * (∑ r : Fin R,
          (((Finset.Ico 1 t').sup fun e ↦ ((e : ℤ_[2]) - w r).valuation : ℕ) : ℝ))
        ≤ C₀ * (∑ _r : Fin R, Real.exp (E_val / 2)) := by
          gcongr with r _; exact hsup_le r
      _ = C₀ * (R : ℝ) * Real.exp (E_val / 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (Real.exp (E_val / 2) / 2) * Real.exp (E_val / 2) := by
          gcongr
          have : C₀ * (R : ℝ) ≤ C₀ * ((R : ℝ) + 1) := by nlinarith
          linarith
      _ = Real.exp E_val / 2 := by
          rw [div_mul_eq_mul_div, ← Real.exp_add, add_halves]
  have h_poly_le : C₀ * (x : ℝ) ^ A ≤ Real.exp E_val / 2 := by
    have hxA : (x : ℝ) ^ A ≤ Real.exp ((A : ℝ) * U ^ 2) := by
      calc (x : ℝ) ^ A = Real.exp ((A : ℝ) * Real.log x) := by
            rw [Real.exp_nat_mul, Real.exp_log hx_pos]
        _ ≤ Real.exp ((A : ℝ) * U ^ 2) := Real.exp_le_exp.2 (by gcongr)
    calc C₀ * (x : ℝ) ^ A ≤ C₀ * Real.exp ((A : ℝ) * U ^ 2) := by gcongr
      _ = Real.exp (Real.log (2 * C₀) + (A : ℝ) * U ^ 2) / 2 := by
          rw [Real.exp_add, Real.exp_log (by positivity)]; ring
      _ ≤ Real.exp E_val / 2 := by gcongr
  calc Real.log X
      ≤ C₀ * (∑ r : Fin R,
          (((Finset.Ico 1 t').sup fun e ↦ ((e : ℤ_[2]) - w r).valuation : ℕ) : ℝ)) +
          C₀ * (x : ℝ) ^ A := by
        simpa only [Nat.cast_sum] using hX_log
    _ ≤ Real.exp E_val / 2 + Real.exp E_val / 2 := add_le_add h_sum_le h_poly_le
    _ = Real.exp E_val := add_halves _
    _ ≤ Real.exp E_x := Real.exp_le_exp.2 hE_le
    _ = Real.exp (Real.exp (1 * Real.sqrt (Real.log x * Real.log (Real.log x)))) := by
        simp [E_x]

/-- The all-scale `ERH.Target2_oddClasses k` implies the strictly weaker block input
`ERH.Target2_oddClasses_block k`. -/
theorem ERH.target2_oddClasses_block_of_allScale
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (h_all : ERH.Target2_oddClasses k) :
    ERH.Target2_oddClasses_block k := by
  obtain ⟨C, hC⟩ := h_all
  intro P
  refine ⟨1, one_pos, fun M ↦ ?_⟩
  have h_lin : ∀ᶠ u : ℝ in atTop,
      ((13 * C : ℕ) : ℝ) * u ≤ Real.exp (Real.sqrt (u * Real.log u)) :=
    (eventually_poly_le_exp_sqrt 0 ((13 * C : ℕ) : ℝ) 1).mono fun u hu ↦ by simpa using hu
  obtain ⟨U₀, hU₀⟩ := eventually_atTop.1 h_lin
  let U : ℝ := max (max M 4) U₀
  have hU_M : M ≤ U := (le_max_left M 4).trans (le_max_left _ U₀)
  have hU_4 : 4 ≤ U := (le_max_right M 4).trans (le_max_left _ U₀)
  refine ⟨U, U ^ 2, hU_M, by nlinarith, fun x s t' hxU _ hwin ↦ ?_⟩
  obtain ⟨X, hX_ne, hX_log, hX_odd⟩ := hC P s t'
  refine ⟨X, hX_ne, ?_, hX_odd⟩
  have hx_pos : (0 : ℝ) < x := by
    have hlogx : 4 ≤ Real.log x := hU_4.trans hxU
    have hx_ne : x ≠ 0 := by
      rintro rfl
      simp at hlogx
      linarith
    exact Nat.cast_pos.2 (Nat.pos_of_ne_zero hx_ne)
  have h_u : ((13 * C : ℕ) : ℝ) * Real.log x ≤
      Real.exp (Real.sqrt (Real.log x * Real.log (Real.log x))) :=
    hU₀ (Real.log x) ((le_max_right _ U₀).trans hxU)
  calc Real.log X ≤ ((P.q₁ s * P.d + t' + 3 : ℕ) : ℝ) ^ C := hX_log
    _ ≤ ((x : ℝ) ^ 13) ^ C := pow_le_pow_left₀ (Nat.cast_nonneg _) hwin C
    _ = Real.exp (((13 * C : ℕ) : ℝ) * Real.log x) := by
        rw [← pow_mul, Real.exp_nat_mul, Real.exp_log hx_pos]
    _ ≤ Real.exp (Real.exp (1 * Real.sqrt (Real.log x * Real.log (Real.log x)))) := by
        rw [one_mul]; exact Real.exp_le_exp.2 h_u

end BlockPigeonhole

/-! ## Part 3: Gaussian / Laplace block-Landau endpoint (`global-dyadic-consumer-investigation.md` §5) -/

section BlockLandau

open scoped Classical

/-- Counterclockwise boundary integral of `f : ℂ → ℂ` around the axis-aligned rectangle
`[a, b] × [c, d]`, matching `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`. -/
private def rectIntegral (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f (x + c * I)) - (∫ x : ℝ in a..b, f (x + d * I)) +
    I * (∫ y : ℝ in c..d, f (b + y * I)) - I * (∫ y : ℝ in c..d, f (a + y * I))

private lemma rectIntegral_eq_zero_of_differentiableOn {f : ℂ → ℂ} {a b c d : ℝ}
    (hf : DifferentiableOn ℂ f (Set.uIcc a b ×ℂ Set.uIcc c d)) :
    rectIntegral f a b c d = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (a + c * I) (b + d * I)
    (by simpa [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] using hf)
  simpa [rectIntegral, smul_eq_mul, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im] using h

private lemma rectIntegral_congr {f g : ℂ → ℂ} {a b c d : ℝ}
    (h_bot : ∀ x ∈ Set.uIcc a b, f (x + c * I) = g (x + c * I))
    (h_top : ∀ x ∈ Set.uIcc a b, f (x + d * I) = g (x + d * I))
    (h_right : ∀ y ∈ Set.uIcc c d, f (b + y * I) = g (b + y * I))
    (h_left : ∀ y ∈ Set.uIcc c d, f (a + y * I) = g (a + y * I)) :
    rectIntegral f a b c d = rectIntegral g a b c d := by
  unfold rectIntegral
  rw [intervalIntegral.integral_congr h_bot, intervalIntegral.integral_congr h_top,
    intervalIntegral.integral_congr h_right, intervalIntegral.integral_congr h_left]

private lemma rectIntegral_sub {f g : ℂ → ℂ} {a b c d : ℝ}
    (hf_bot : IntervalIntegrable (fun x : ℝ ↦ f (x + c * I)) volume a b)
    (hf_top : IntervalIntegrable (fun x : ℝ ↦ f (x + d * I)) volume a b)
    (hf_right : IntervalIntegrable (fun y : ℝ ↦ f (b + y * I)) volume c d)
    (hf_left : IntervalIntegrable (fun y : ℝ ↦ f (a + y * I)) volume c d)
    (hg_bot : IntervalIntegrable (fun x : ℝ ↦ g (x + c * I)) volume a b)
    (hg_top : IntervalIntegrable (fun x : ℝ ↦ g (x + d * I)) volume a b)
    (hg_right : IntervalIntegrable (fun y : ℝ ↦ g (b + y * I)) volume c d)
    (hg_left : IntervalIntegrable (fun y : ℝ ↦ g (a + y * I)) volume c d) :
    rectIntegral (fun z ↦ f z - g z) a b c d =
      rectIntegral f a b c d - rectIntegral g a b c d := by
  unfold rectIntegral
  rw [intervalIntegral.integral_sub hf_bot hg_bot, intervalIntegral.integral_sub hf_top hg_top,
    intervalIntegral.integral_sub hf_right hg_right,
    intervalIntegral.integral_sub hf_left hg_left]
  ring

private lemma rectIntegral_const_mul (α : ℂ) (f : ℂ → ℂ) (a b c d : ℝ) :
    rectIntegral (fun z ↦ α * f z) a b c d = α * rectIntegral f a b c d := by
  unfold rectIntegral
  simp only [intervalIntegral.integral_const_mul]
  ring

private lemma rectIntegral_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ → ℂ)
    (a b c d : ℝ)
    (h_bot : ∀ i ∈ s, IntervalIntegrable (fun x : ℝ ↦ f i (x + c * I)) volume a b)
    (h_top : ∀ i ∈ s, IntervalIntegrable (fun x : ℝ ↦ f i (x + d * I)) volume a b)
    (h_right : ∀ i ∈ s, IntervalIntegrable (fun y : ℝ ↦ f i (b + y * I)) volume c d)
    (h_left : ∀ i ∈ s, IntervalIntegrable (fun y : ℝ ↦ f i (a + y * I)) volume c d) :
    rectIntegral (fun z ↦ ∑ i ∈ s, f i z) a b c d = ∑ i ∈ s, rectIntegral (f i) a b c d := by
  induction s using Finset.induction_on with
  | empty => simp [rectIntegral]
  | insert i s hi ih =>
    have h_bot_s : ∀ j ∈ s, IntervalIntegrable (fun x : ℝ ↦ f j (x + c * I)) volume a b :=
      fun j hj ↦ h_bot j (Finset.mem_insert_of_mem hj)
    have h_top_s : ∀ j ∈ s, IntervalIntegrable (fun x : ℝ ↦ f j (x + d * I)) volume a b :=
      fun j hj ↦ h_top j (Finset.mem_insert_of_mem hj)
    have h_right_s : ∀ j ∈ s, IntervalIntegrable (fun y : ℝ ↦ f j (b + y * I)) volume c d :=
      fun j hj ↦ h_right j (Finset.mem_insert_of_mem hj)
    have h_left_s : ∀ j ∈ s, IntervalIntegrable (fun y : ℝ ↦ f j (a + y * I)) volume c d :=
      fun j hj ↦ h_left j (Finset.mem_insert_of_mem hj)
    have h_sum_bot : IntervalIntegrable (fun x : ℝ ↦ ∑ j ∈ s, f j (x + c * I)) volume a b := by
      convert IntervalIntegrable.sum s h_bot_s using 1; ext x; simp
    have h_sum_top : IntervalIntegrable (fun x : ℝ ↦ ∑ j ∈ s, f j (x + d * I)) volume a b := by
      convert IntervalIntegrable.sum s h_top_s using 1; ext x; simp
    have h_sum_right : IntervalIntegrable (fun y : ℝ ↦ ∑ j ∈ s, f j (b + y * I)) volume c d := by
      convert IntervalIntegrable.sum s h_right_s using 1; ext y; simp
    have h_sum_left : IntervalIntegrable (fun y : ℝ ↦ ∑ j ∈ s, f j (a + y * I)) volume c d := by
      convert IntervalIntegrable.sum s h_left_s using 1; ext y; simp
    have ih' := ih h_bot_s h_top_s h_right_s h_left_s
    simp only [Finset.sum_insert hi, rectIntegral] at ih' ⊢
    rw [intervalIntegral.integral_add (h_bot i (Finset.mem_insert_self i s)) h_sum_bot,
      intervalIntegral.integral_add (h_top i (Finset.mem_insert_self i s)) h_sum_top,
      intervalIntegral.integral_add (h_right i (Finset.mem_insert_self i s)) h_sum_right,
      intervalIntegral.integral_add (h_left i (Finset.mem_insert_self i s)) h_sum_left, ← ih']
    ring

/-- Antiderivative of `x ↦ ((x + y * I) - ρ)⁻¹` along a horizontal segment `y ≠ ρ.im`. -/
private lemma hasDerivAt_horiz_inv (ρ : ℂ) {y : ℝ} (hy : y ≠ ρ.im) (x : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ (((1 / 2 : ℝ) * Real.log ((t - ρ.re) ^ 2 + (y - ρ.im) ^ 2) : ℝ) : ℂ) -
        I * (Real.arctan ((t - ρ.re) / (y - ρ.im)) : ℂ))
      (((x : ℂ) + (y : ℂ) * I - ρ)⁻¹) x := by
  have hy0 : y - ρ.im ≠ 0 := sub_ne_zero.2 hy
  have hden_pos : 0 < (x - ρ.re) ^ 2 + (y - ρ.im) ^ 2 := by positivity
  have hden_ne : (x - ρ.re) ^ 2 + (y - ρ.im) ^ 2 ≠ 0 := hden_pos.ne'
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log ((t - ρ.re) ^ 2 + (y - ρ.im) ^ 2))
      ((x - ρ.re) / ((x - ρ.re) ^ 2 + (y - ρ.im) ^ 2)) x := by
    have hq : HasDerivAt (fun t : ℝ ↦ (t - ρ.re) ^ 2 + (y - ρ.im) ^ 2) (2 * (x - ρ.re)) x := by
      simpa using ((hasDerivAt_id x).sub_const ρ.re).pow 2 |>.add_const ((y - ρ.im) ^ 2)
    convert (hq.log hden_ne).const_mul (1 / 2 : ℝ) using 1
    field_simp
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.arctan ((t - ρ.re) / (y - ρ.im)))
      ((y - ρ.im) / ((x - ρ.re) ^ 2 + (y - ρ.im) ^ 2)) x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (t - ρ.re) / (y - ρ.im)) (1 / (y - ρ.im)) x := by
      simpa using ((hasDerivAt_id x).sub_const ρ.re).div_const (y - ρ.im)
    convert hlin.arctan using 1
    field_simp
    ring
  have h3 : HasDerivAt
      (fun t : ℝ ↦ (((1 / 2 : ℝ) * Real.log ((t - ρ.re) ^ 2 + (y - ρ.im) ^ 2) : ℝ) : ℂ) -
        I * (Real.arctan ((t - ρ.re) / (y - ρ.im)) : ℂ))
      ((((x - ρ.re) / ((x - ρ.re) ^ 2 + (y - ρ.im) ^ 2) : ℝ) : ℂ) -
        I * (((y - ρ.im) / ((x - ρ.re) ^ 2 + (y - ρ.im) ^ 2) : ℝ) : ℂ)) x :=
    h1.ofReal_comp.sub (h2.ofReal_comp.const_mul I)
  convert h3 using 1
  have hz_eq : (x : ℂ) + (y : ℂ) * I - ρ = ((x - ρ.re : ℝ) : ℂ) + ((y - ρ.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  have hz_ne : (x : ℂ) + (y : ℂ) * I - ρ ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp at him
    exact hy0 him
  rw [inv_eq_one_div, div_eq_iff hz_ne, hz_eq]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.sub_im, Complex.mul_im,
      Complex.one_re, mul_zero, zero_mul, sub_zero, zero_add, add_zero, mul_one]
    field_simp
    ring
  · simp only [Complex.mul_im, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.sub_im, Complex.mul_re,
      Complex.one_im, mul_zero, zero_mul, sub_zero, zero_add, add_zero, mul_one]
    field_simp
    ring

/-- Antiderivative of `y ↦ I * ((x + y * I) - ρ)⁻¹` along a vertical segment `x ≠ ρ.re`. -/
private lemma hasDerivAt_vert_inv (ρ : ℂ) {x : ℝ} (hx : x ≠ ρ.re) (y : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ (((1 / 2 : ℝ) * Real.log ((x - ρ.re) ^ 2 + (t - ρ.im) ^ 2) : ℝ) : ℂ) +
        I * (Real.arctan ((t - ρ.im) / (x - ρ.re)) : ℂ))
      (I * ((x : ℂ) + (y : ℂ) * I - ρ)⁻¹) y := by
  have hx0 : x - ρ.re ≠ 0 := sub_ne_zero.2 hx
  have hden_pos : 0 < (x - ρ.re) ^ 2 + (y - ρ.im) ^ 2 := by positivity
  have hden_ne : (x - ρ.re) ^ 2 + (y - ρ.im) ^ 2 ≠ 0 := hden_pos.ne'
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log ((x - ρ.re) ^ 2 + (t - ρ.im) ^ 2))
      ((y - ρ.im) / ((x - ρ.re) ^ 2 + (y - ρ.im) ^ 2)) y := by
    have hq : HasDerivAt (fun t : ℝ ↦ (x - ρ.re) ^ 2 + (t - ρ.im) ^ 2) (2 * (y - ρ.im)) y := by
      simpa using (((hasDerivAt_id y).sub_const ρ.im).pow 2).const_add ((x - ρ.re) ^ 2)
    convert (hq.log hden_ne).const_mul (1 / 2 : ℝ) using 1
    field_simp
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.arctan ((t - ρ.im) / (x - ρ.re)))
      ((x - ρ.re) / ((x - ρ.re) ^ 2 + (y - ρ.im) ^ 2)) y := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (t - ρ.im) / (x - ρ.re)) (1 / (x - ρ.re)) y := by
      simpa using ((hasDerivAt_id y).sub_const ρ.im).div_const (x - ρ.re)
    convert hlin.arctan using 1
    field_simp
  have h3 : HasDerivAt
      (fun t : ℝ ↦ (((1 / 2 : ℝ) * Real.log ((x - ρ.re) ^ 2 + (t - ρ.im) ^ 2) : ℝ) : ℂ) +
        I * (Real.arctan ((t - ρ.im) / (x - ρ.re)) : ℂ))
      ((((y - ρ.im) / ((x - ρ.re) ^ 2 + (y - ρ.im) ^ 2) : ℝ) : ℂ) +
        I * (((x - ρ.re) / ((x - ρ.re) ^ 2 + (y - ρ.im) ^ 2) : ℝ) : ℂ)) y :=
    h1.ofReal_comp.add (h2.ofReal_comp.const_mul I)
  convert h3 using 1
  have hz_eq : (x : ℂ) + (y : ℂ) * I - ρ = ((x - ρ.re : ℝ) : ℂ) + ((y - ρ.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  have hz_ne : (x : ℂ) + (y : ℂ) * I - ρ ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    exact hx0 hre
  rw [← div_eq_mul_inv, div_eq_iff hz_ne, hz_eq]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, Complex.add_im, Complex.mul_im, mul_zero, zero_mul, sub_zero, zero_add,
      add_zero, mul_one]
    field_simp
    ring
  · simp only [Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, Complex.add_im, Complex.mul_re, mul_zero, zero_mul, sub_zero, zero_add,
      add_zero, mul_one]
    field_simp
    ring

/-- **Cauchy integral of `(z - ρ)⁻¹` around a rectangle containing `ρ` in its interior:**
`rectIntegral (fun z ↦ (z - ρ)⁻¹) a b c d = 2 * π * I`. -/
private lemma rectIntegral_inv_sub_eq {a b c d : ℝ} {ρ : ℂ}
    (ha : a < ρ.re) (hb : ρ.re < b) (hc : c < ρ.im) (hd : ρ.im < d) :
    rectIntegral (fun z ↦ (z - ρ)⁻¹) a b c d = 2 * Real.pi * I := by
  have hcont_h (y : ℝ) (hy : y ≠ ρ.im) :
      Continuous (fun x : ℝ ↦ ((x : ℂ) + (y : ℂ) * I - ρ)⁻¹) := by
    refine Continuous.inv₀ (by fun_prop) fun x h0 ↦ ?_
    have := congrArg Complex.im h0
    simp at this
    exact hy (sub_eq_zero.1 this)
  have hcont_v (x : ℝ) (hx : x ≠ ρ.re) :
      Continuous (fun y : ℝ ↦ I * ((x : ℂ) + (y : ℂ) * I - ρ)⁻¹) := by
    refine continuous_const.mul (Continuous.inv₀ (by fun_prop) fun y h0 ↦ ?_)
    have := congrArg Complex.re h0
    simp at this
    exact hx (sub_eq_zero.1 this)
  have hbot : ∫ x : ℝ in a..b, ((x : ℂ) + (c : ℂ) * I - ρ)⁻¹ =
      ((((1 / 2 : ℝ) * Real.log ((b - ρ.re) ^ 2 + (c - ρ.im) ^ 2) : ℝ) : ℂ) -
        I * (Real.arctan ((b - ρ.re) / (c - ρ.im)) : ℂ)) -
      ((((1 / 2 : ℝ) * Real.log ((a - ρ.re) ^ 2 + (c - ρ.im) ^ 2) : ℝ) : ℂ) -
        I * (Real.arctan ((a - ρ.re) / (c - ρ.im)) : ℂ)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_horiz_inv ρ hc.ne x)
      ((hcont_h c hc.ne).intervalIntegrable a b)
  have htop : ∫ x : ℝ in a..b, ((x : ℂ) + (d : ℂ) * I - ρ)⁻¹ =
      ((((1 / 2 : ℝ) * Real.log ((b - ρ.re) ^ 2 + (d - ρ.im) ^ 2) : ℝ) : ℂ) -
        I * (Real.arctan ((b - ρ.re) / (d - ρ.im)) : ℂ)) -
      ((((1 / 2 : ℝ) * Real.log ((a - ρ.re) ^ 2 + (d - ρ.im) ^ 2) : ℝ) : ℂ) -
        I * (Real.arctan ((a - ρ.re) / (d - ρ.im)) : ℂ)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_horiz_inv ρ hd.ne' x)
      ((hcont_h d hd.ne').intervalIntegrable a b)
  have hright : I * ∫ y : ℝ in c..d, ((b : ℂ) + (y : ℂ) * I - ρ)⁻¹ =
      ((((1 / 2 : ℝ) * Real.log ((b - ρ.re) ^ 2 + (d - ρ.im) ^ 2) : ℝ) : ℂ) +
        I * (Real.arctan ((d - ρ.im) / (b - ρ.re)) : ℂ)) -
      ((((1 / 2 : ℝ) * Real.log ((b - ρ.re) ^ 2 + (c - ρ.im) ^ 2) : ℝ) : ℂ) +
        I * (Real.arctan ((c - ρ.im) / (b - ρ.re)) : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hasDerivAt_vert_inv ρ hb.ne' y)
      ((hcont_v b hb.ne').intervalIntegrable c d)
  have hleft : I * ∫ y : ℝ in c..d, ((a : ℂ) + (y : ℂ) * I - ρ)⁻¹ =
      ((((1 / 2 : ℝ) * Real.log ((a - ρ.re) ^ 2 + (d - ρ.im) ^ 2) : ℝ) : ℂ) +
        I * (Real.arctan ((d - ρ.im) / (a - ρ.re)) : ℂ)) -
      ((((1 / 2 : ℝ) * Real.log ((a - ρ.re) ^ 2 + (c - ρ.im) ^ 2) : ℝ) : ℂ) +
        I * (Real.arctan ((c - ρ.im) / (a - ρ.re)) : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hasDerivAt_vert_inv ρ ha.ne y)
      ((hcont_v a ha.ne).intervalIntegrable c d)
  set p : ℝ := b - ρ.re
  set q : ℝ := ρ.re - a
  set r : ℝ := d - ρ.im
  set s : ℝ := ρ.im - c
  have hp : 0 < p := sub_pos.2 hb
  have hq : 0 < q := sub_pos.2 ha
  have hr : 0 < r := sub_pos.2 hd
  have hs : 0 < s := sub_pos.2 hc
  have hpair (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
      Real.arctan (u / v) + Real.arctan (v / u) = Real.pi / 2 := by
    have hinv : v / u = (u / v)⁻¹ := (inv_div u v).symm
    rw [hinv, Real.arctan_inv_of_pos (div_pos hu hv)]
    ring
  have h_atan :
      -Real.arctan ((b - ρ.re) / (c - ρ.im)) + Real.arctan ((a - ρ.re) / (c - ρ.im)) +
        Real.arctan ((b - ρ.re) / (d - ρ.im)) - Real.arctan ((a - ρ.re) / (d - ρ.im)) +
        Real.arctan ((d - ρ.im) / (b - ρ.re)) - Real.arctan ((c - ρ.im) / (b - ρ.re)) -
        Real.arctan ((d - ρ.im) / (a - ρ.re)) + Real.arctan ((c - ρ.im) / (a - ρ.re)) =
      2 * Real.pi := by
    have hcs : c - ρ.im = -s := by dsimp [s]; ring
    have haq : a - ρ.re = -q := by dsimp [q]; ring
    have h1 : (b - ρ.re) / (c - ρ.im) = -(p / s) := by rw [hcs, div_neg]
    have h2 : (a - ρ.re) / (c - ρ.im) = q / s := by rw [haq, hcs, neg_div_neg_eq]
    have h3 : (b - ρ.re) / (d - ρ.im) = p / r := by dsimp [p, r]
    have h4 : (a - ρ.re) / (d - ρ.im) = -(q / r) := by rw [haq, neg_div]
    have h5 : (d - ρ.im) / (b - ρ.re) = r / p := by dsimp [p, r]
    have h6 : (c - ρ.im) / (b - ρ.re) = -(s / p) := by rw [hcs, neg_div]
    have h7 : (d - ρ.im) / (a - ρ.re) = -(r / q) := by rw [haq, div_neg]
    have h8 : (c - ρ.im) / (a - ρ.re) = s / q := by rw [haq, hcs, neg_div_neg_eq]
    rw [h1, h2, h3, h4, h5, h6, h7, h8]
    simp only [Real.arctan_neg]
    linarith [hpair p s hp hs, hpair q s hq hs, hpair p r hp hr, hpair q r hq hr]
  unfold rectIntegral
  rw [hbot, htop, hright, hleft]
  have h_eq :
      ((((1 / 2 : ℝ) * Real.log ((b - ρ.re) ^ 2 + (c - ρ.im) ^ 2) : ℝ) : ℂ) -
          I * (Real.arctan ((b - ρ.re) / (c - ρ.im)) : ℂ) -
        ((((1 / 2 : ℝ) * Real.log ((a - ρ.re) ^ 2 + (c - ρ.im) ^ 2) : ℝ) : ℂ) -
          I * (Real.arctan ((a - ρ.re) / (c - ρ.im)) : ℂ))) -
      ((((1 / 2 : ℝ) * Real.log ((b - ρ.re) ^ 2 + (d - ρ.im) ^ 2) : ℝ) : ℂ) -
          I * (Real.arctan ((b - ρ.re) / (d - ρ.im)) : ℂ) -
        ((((1 / 2 : ℝ) * Real.log ((a - ρ.re) ^ 2 + (d - ρ.im) ^ 2) : ℝ) : ℂ) -
          I * (Real.arctan ((a - ρ.re) / (d - ρ.im)) : ℂ))) +
      ((((1 / 2 : ℝ) * Real.log ((b - ρ.re) ^ 2 + (d - ρ.im) ^ 2) : ℝ) : ℂ) +
          I * (Real.arctan ((d - ρ.im) / (b - ρ.re)) : ℂ) -
        ((((1 / 2 : ℝ) * Real.log ((b - ρ.re) ^ 2 + (c - ρ.im) ^ 2) : ℝ) : ℂ) +
          I * (Real.arctan ((c - ρ.im) / (b - ρ.re)) : ℂ))) -
      ((((1 / 2 : ℝ) * Real.log ((a - ρ.re) ^ 2 + (d - ρ.im) ^ 2) : ℝ) : ℂ) +
          I * (Real.arctan ((d - ρ.im) / (a - ρ.re)) : ℂ) -
        ((((1 / 2 : ℝ) * Real.log ((a - ρ.re) ^ 2 + (c - ρ.im) ^ 2) : ℝ) : ℂ) +
          I * (Real.arctan ((c - ρ.im) / (a - ρ.re)) : ℂ))) =
      I * (((-Real.arctan ((b - ρ.re) / (c - ρ.im)) + Real.arctan ((a - ρ.re) / (c - ρ.im)) +
        Real.arctan ((b - ρ.re) / (d - ρ.im)) - Real.arctan ((a - ρ.re) / (d - ρ.im)) +
        Real.arctan ((d - ρ.im) / (b - ρ.re)) - Real.arctan ((c - ρ.im) / (b - ρ.re)) -
        Real.arctan ((d - ρ.im) / (a - ρ.re)) + Real.arctan ((c - ρ.im) / (a - ρ.re)) : ℝ) : ℂ)) := by
    push_cast; ring
  rw [h_eq, h_atan]
  push_cast; ring

/-- **Cauchy integral formula on a rectangle:** for entire `K : ℂ → ℂ` and `ρ` strictly inside
`[a, b] × [c, d]`, `rectIntegral (fun z ↦ K z / (z - ρ)) a b c d = 2 * π * I * K ρ`. -/
private lemma rectIntegral_div_sub_eq {K : ℂ → ℂ} (hK : Differentiable ℂ K) {a b c d : ℝ} {ρ : ℂ}
    (ha : a < ρ.re) (hb : ρ.re < b) (hc : c < ρ.im) (hd : ρ.im < d) :
    rectIntegral (fun z ↦ K z / (z - ρ)) a b c d = 2 * Real.pi * I * K ρ := by
  have h_dslope : Differentiable ℂ (dslope K ρ) :=
    (Complex.differentiableOn_dslope (s := Set.univ) Filter.univ_mem).2 hK.differentiableOn |>
      differentiableOn_univ.1
  have h_zero : rectIntegral (dslope K ρ) a b c d = 0 :=
    rectIntegral_eq_zero_of_differentiableOn h_dslope.differentiableOn
  have h_eq (z : ℂ) (hz : z ≠ ρ) : K z / (z - ρ) = dslope K ρ z + K ρ * (z - ρ)⁻¹ := by
    rw [dslope_of_ne _ hz, slope_def_field]
    field_simp [sub_ne_zero.2 hz]
    ring
  have h_ne_bot (x : ℝ) : (x : ℂ) + (c : ℂ) * I ≠ ρ := fun h ↦
    hc.ne (by simpa using congrArg Complex.im h)
  have h_ne_top (x : ℝ) : (x : ℂ) + (d : ℂ) * I ≠ ρ := fun h ↦
    hd.ne' (by simpa using congrArg Complex.im h)
  have h_ne_right (y : ℝ) : (b : ℂ) + (y : ℂ) * I ≠ ρ := fun h ↦
    hb.ne' (by simpa using congrArg Complex.re h)
  have h_ne_left (y : ℝ) : (a : ℂ) + (y : ℂ) * I ≠ ρ := fun h ↦
    ha.ne (by simpa using congrArg Complex.re h)
  have h_congr := rectIntegral_congr (a := a) (b := b) (c := c) (d := d)
    (f := fun z ↦ K z / (z - ρ)) (g := fun z ↦ dslope K ρ z - (-(K ρ) * (z - ρ)⁻¹))
    (fun x _ ↦ by rw [h_eq _ (h_ne_bot x)]; ring)
    (fun x _ ↦ by rw [h_eq _ (h_ne_top x)]; ring)
    (fun y _ ↦ by rw [h_eq _ (h_ne_right y)]; ring)
    (fun y _ ↦ by rw [h_eq _ (h_ne_left y)]; ring)
  rw [h_congr]
  have h_int_d : ∀ (γ : ℝ → ℂ), Continuous γ → ∀ u v : ℝ,
      IntervalIntegrable (fun t ↦ dslope K ρ (γ t)) volume u v := fun γ hγ _ _ ↦
    (h_dslope.continuous.comp hγ).intervalIntegrable _ _
  have h_int_inv (γ : ℝ → ℂ) (hγ : Continuous γ) (hne : ∀ t, γ t ≠ ρ) (u v : ℝ) :
      IntervalIntegrable (fun t ↦ -(K ρ) * (γ t - ρ)⁻¹) volume u v :=
    (continuous_const.mul (Continuous.inv₀ (hγ.sub continuous_const)
      (fun t ↦ sub_ne_zero.2 (hne t)))).intervalIntegrable _ _
  rw [rectIntegral_sub
    (h_int_d _ (by fun_prop) a b) (h_int_d _ (by fun_prop) a b)
    (h_int_d _ (by fun_prop) c d) (h_int_d _ (by fun_prop) c d)
    (h_int_inv _ (by fun_prop) h_ne_bot a b) (h_int_inv _ (by fun_prop) h_ne_top a b)
    (h_int_inv _ (by fun_prop) h_ne_right c d) (h_int_inv _ (by fun_prop) h_ne_left c d),
    h_zero, rectIntegral_const_mul, rectIntegral_inv_sub_eq ha hb hc hd]
  ring

/-- A meromorphic function on `ℂ` has only finitely many non-analytic points in any compact set. -/
private lemma finite_nonAnalytic_of_isCompact {Φ : ℂ → ℂ} (hΦ : Meromorphic Φ)
    {K : Set ℂ} (hK : IsCompact K) :
    (K ∩ {z : ℂ | ¬AnalyticAt ℂ Φ z}).Finite := by
  have h_open (z : ℂ) : ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧
      ∀ w ∈ U, w ≠ z → AnalyticAt ℂ Φ w := by
    have h_ev := (hΦ z).eventually_analyticAt
    rw [eventually_nhdsWithin_iff, _root_.eventually_nhds_iff] at h_ev
    obtain ⟨U, hU, hU_open, hzU⟩ := h_ev
    exact ⟨U, hU_open, hzU, fun w hw hne ↦ hU w hw hne⟩
  choose U hU_open hzU hU_an using h_open
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU_open (fun z _ ↦ Set.mem_iUnion.2 ⟨z, hzU z⟩)
  refine (t.finite_toSet).subset fun z ⟨hzK, hz_not⟩ ↦ ?_
  have hz_cov := ht hzK
  simp only [Set.mem_iUnion] at hz_cov
  obtain ⟨w, hw_t, hzw⟩ := hz_cov
  by_cases heq : z = w
  · exact heq ▸ hw_t
  · exact absurd (hU_an w z hzw heq) hz_not

/-- **Rectangular residue theorem for simple poles:** if `Φ` is meromorphic on `ℂ` with at most
simple poles of residue `r ρ` in `re ρ > 0`, `0 < a < b`, `c < d`, and `Φ` is analytic at every
point of the boundary of `R = [a, b] × [c, d]`, then for every entire `K : ℂ → ℂ` and the finset
`S` of non-analytic points of `Φ` in `R`:
`rectIntegral (fun z ↦ Φ z * K z) a b c d = 2 * π * I * ∑ ρ ∈ S, r ρ * K ρ`. -/
private lemma rectIntegral_mul_eq_sum_residues {Φ r K : ℂ → ℂ}
    (hΦ : Meromorphic Φ)
    (hΦ_res : ∀ ρ : ℂ, 0 < ρ.re → Tendsto (fun z ↦ (z - ρ) * Φ z) (𝓝[≠] ρ) (𝓝 (r ρ)))
    (hK : Differentiable ℂ K) {a b c d : ℝ} (ha0 : 0 < a) (hab : a < b) (hcd : c < d)
    (h_bdy : ∀ z ∈ (Set.uIcc a b ×ℂ Set.uIcc c d),
      (z.re = a ∨ z.re = b ∨ z.im = c ∨ z.im = d) → AnalyticAt ℂ Φ z)
    (S : Finset ℂ) (hS : ∀ z : ℂ, z ∈ S ↔ z ∈ (Set.uIcc a b ×ℂ Set.uIcc c d) ∧ ¬AnalyticAt ℂ Φ z) :
    rectIntegral (fun z ↦ Φ z * K z) a b c d =
      2 * Real.pi * I * ∑ ρ ∈ S, r ρ * K ρ := by
  let R : Set ℂ := Set.uIcc a b ×ℂ Set.uIcc c d
  have hS_int (ρ : ℂ) (hρ : ρ ∈ S) : a < ρ.re ∧ ρ.re < b ∧ c < ρ.im ∧ ρ.im < d := by
    obtain ⟨hρR, hρ_not⟩ := (hS ρ).1 hρ
    have hre : ρ.re ∈ Set.Icc a b := by simpa [Set.uIcc_of_le hab.le] using hρR.1
    have him : ρ.im ∈ Set.Icc c d := by simpa [Set.uIcc_of_le hcd.le] using hρR.2
    refine ⟨lt_of_le_of_ne hre.1 (fun h ↦ hρ_not (h_bdy ρ hρR (Or.inl h.symm))),
      lt_of_le_of_ne hre.2 (fun h ↦ hρ_not (h_bdy ρ hρR (Or.inr (Or.inl h)))),
      lt_of_le_of_ne him.1 (fun h ↦ hρ_not (h_bdy ρ hρR (Or.inr (Or.inr (Or.inl h.symm))))),
      lt_of_le_of_ne him.2 (fun h ↦ hρ_not (h_bdy ρ hρR (Or.inr (Or.inr (Or.inr h)))))⟩
  -- Define `H z = Φ z - ∑ ρ ∈ S, r ρ / (z - ρ)` and its removable-singularity extension `H_ext`.
  let H (z : ℂ) : ℂ := Φ z - ∑ ρ ∈ S, r ρ / (z - ρ)
  let H_ext (z : ℂ) : ℂ := if z ∈ S then limUnder (𝓝[≠] z) H else H z
  have hH_diff (z₀ : ℂ) (hz₀ : z₀ ∈ R) : DifferentiableAt ℂ H_ext z₀ := by
    by_cases hzS : z₀ ∈ S
    · -- At `z₀ ∈ S`: `(z - z₀) * H z → 0`, so removable singularity theorem gives differentiability.
      have hz₀_re : 0 < z₀.re := ha0.trans (hS_int z₀ hzS).1
      have h_ev_an := (hΦ z₀).eventually_analyticAt
      have h_ne_others : ∀ᶠ z in 𝓝[≠] z₀, ∀ ρ ∈ S, ρ ≠ z₀ → z ≠ ρ := by
        refine eventually_all_finset S |>.2 fun ρ _ ↦ ?_
        by_cases hρ : ρ = z₀
        · exact Filter.Eventually.of_forall fun _ h ↦ absurd hρ h
        · exact eventually_nhdsWithin_of_eventually_nhds
            (isOpen_ne.mem_nhds (Ne.symm hρ)) |>.mono fun z hz _ ↦ hz
      have h_ev_eq : H_ext =ᶠ[𝓝[≠] z₀] H := by
        filter_upwards [self_mem_nhdsWithin, h_ne_others] with z hz_ne h_oth
        have hz_notS : z ∉ S := fun hzS' ↦ by
          by_cases hEq : z = z₀
          · exact hz_ne hEq
          · exact h_oth z hzS' hEq rfl
        simp [H_ext, hz_notS]
      have h_ev_diff : ∀ᶠ z in 𝓝[≠] z₀, DifferentiableAt ℂ H z := by
        filter_upwards [h_ev_an, self_mem_nhdsWithin, h_ne_others] with z hz_an hz_ne h_oth
        have h1 : DifferentiableAt ℂ Φ z := hz_an.differentiableAt
        have h2 : DifferentiableAt ℂ (fun w ↦ ∑ ρ ∈ S, r ρ / (w - ρ)) z := by
          refine DifferentiableAt.fun_sum fun ρ hρ ↦ DifferentiableAt.div (differentiableAt_const _)
            (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.2 ?_)
          by_cases hEq : ρ = z₀
          · exact hEq ▸ hz_ne
          · exact h_oth ρ hρ hEq
        exact h1.sub h2
      have h_tendsto_zero : Tendsto (fun z ↦ (z - z₀) * H z) (𝓝[≠] z₀) (𝓝 0) := by
        have h_sum_split (z : ℂ) (hz : z ≠ z₀) :
            (z - z₀) * H z = ((z - z₀) * Φ z - r z₀) -
              ∑ ρ ∈ S.erase z₀, (z - z₀) * (r ρ / (z - ρ)) := by
          dsimp only [H]
          rw [mul_sub, Finset.mul_sum, ← Finset.add_sum_erase S _ hzS,
            mul_div_cancel₀ _ (sub_ne_zero.2 hz)]
          ring
        have h_part1 : Tendsto (fun z ↦ (z - z₀) * Φ z - r z₀) (𝓝[≠] z₀) (𝓝 0) := by
          simpa only [sub_self] using (hΦ_res z₀ hz₀_re).sub (tendsto_const_nhds (x := r z₀))
        have h_part2 : Tendsto (fun z ↦ ∑ ρ ∈ S.erase z₀, (z - z₀) * (r ρ / (z - ρ)))
            (𝓝[≠] z₀) (𝓝 0) := by
          have hcont : ContinuousAt (fun z ↦ ∑ ρ ∈ S.erase z₀, (z - z₀) * (r ρ / (z - ρ))) z₀ := by
            have h_each : ∀ ρ ∈ S.erase z₀,
                ContinuousAt (fun z ↦ (z - z₀) * (r ρ / (z - ρ))) z₀ := fun ρ hρ ↦ by
              have hne : z₀ - ρ ≠ 0 := sub_ne_zero.2 (Finset.ne_of_mem_erase hρ).symm
              fun_prop (disch := exact hne)
            have h_gen : ∀ (t : Finset ℂ),
                (∀ ρ ∈ t, ContinuousAt (fun z ↦ (z - z₀) * (r ρ / (z - ρ))) z₀) →
                ContinuousAt (fun z ↦ ∑ ρ ∈ t, (z - z₀) * (r ρ / (z - ρ))) z₀ := by
              intro t
              induction t using Finset.induction_on with
              | empty => intro _; simpa using continuousAt_const
              | insert ρ t hρt ih =>
                intro ht
                simp only [Finset.sum_insert hρt]
                exact (ht ρ (Finset.mem_insert_self ρ t)).add
                  (ih fun ρ' hρ' ↦ ht ρ' (Finset.mem_insert_of_mem hρ'))
            exact h_gen (S.erase z₀) h_each
          simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
        have h_sub := h_part1.sub h_part2
        rw [sub_zero] at h_sub
        exact h_sub.congr' (eventually_nhdsWithin_iff.2 (Filter.Eventually.of_forall fun z hz ↦
          (h_sum_split z hz).symm))
      -- Apply `Complex.differentiableOn_update_limUnder_insert_of_isLittleO` to `H` on a punctured ball.
      obtain ⟨ε, hε, h_ball⟩ := Metric.mem_nhdsWithin_iff.1 h_ev_diff
      have h_diff_on : DifferentiableOn ℂ H (Metric.ball z₀ ε \ {z₀}) := fun z hz ↦
        (h_ball hz).differentiableWithinAt
      have h_mem_nhds : Metric.ball z₀ ε \ {z₀} ∈ 𝓝[≠] z₀ :=
        sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds z₀ hε) {z₀}
      have h_isLittleO : (fun z ↦ H z - H z₀) =o[𝓝[≠] z₀] (fun z ↦ (z - z₀)⁻¹) := by
        rw [Asymptotics.isLittleO_iff_tendsto']
        · have h_tend : Tendsto (fun z ↦ (z - z₀) * H z - (z - z₀) * H z₀) (𝓝[≠] z₀) (𝓝 0) := by
            have h2 : Tendsto (fun z ↦ (z - z₀) * H z₀) (𝓝[≠] z₀) (𝓝 0) := by
              have hcont : ContinuousAt (fun z ↦ (z - z₀) * H z₀) z₀ := by fun_prop
              simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
            simpa using h_tendsto_zero.sub h2
          exact h_tend.congr' (eventually_nhdsWithin_iff.2 (Filter.Eventually.of_forall fun z hz ↦ by
            have : z - z₀ ≠ 0 := sub_ne_zero.2 hz
            field_simp))
        · exact eventually_nhdsWithin_iff.2 (Filter.Eventually.of_forall fun z hz h0 ↦
            absurd h0 (inv_ne_zero (sub_ne_zero.2 hz)))
      have h_upd_diff := Complex.differentiableOn_update_limUnder_insert_of_isLittleO
        h_mem_nhds h_diff_on h_isLittleO
      have h_upd_at : DifferentiableAt ℂ (Function.update H z₀ (limUnder (𝓝[≠] z₀) H)) z₀ := by
        refine h_upd_diff.differentiableAt ?_
        have h_eq_ball : insert z₀ (Metric.ball z₀ ε \ {z₀}) = Metric.ball z₀ ε := by
          ext z; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
          constructor
          · rintro (rfl | ⟨hz, _⟩); exact Metric.mem_ball_self hε; exact hz
          · intro hz; by_cases h : z = z₀; exact Or.inl h; exact Or.inr ⟨hz, h⟩
        rw [h_eq_ball]
        exact Metric.ball_mem_nhds z₀ hε
      have h_eq_nhds : H_ext =ᶠ[𝓝 z₀] Function.update H z₀ (limUnder (𝓝[≠] z₀) H) := by
        rw [Filter.EventuallyEq, Metric.eventually_nhds_iff]
        have h_punc : H_ext =ᶠ[𝓝[≠] z₀] Function.update H z₀ (limUnder (𝓝[≠] z₀) H) :=
          h_ev_eq.trans (eventually_nhdsWithin_iff.2 (Filter.Eventually.of_forall fun z hz ↦ by
            exact (Function.update_of_ne hz _ H).symm))
        obtain ⟨δ, hδ, hδ_eq⟩ := Metric.mem_nhdsWithin_iff.1 h_punc
        refine ⟨δ, hδ, fun z hz ↦ ?_⟩
        by_cases hEq : z = z₀
        · subst hEq; simp [H_ext, hzS]
        · exact hδ_eq ⟨Metric.mem_ball.2 hz, hEq⟩
      exact h_upd_at.congr_of_eventuallyEq h_eq_nhds
    · -- At `z₀ ∉ S`: `Φ` is analytic at `z₀`, and `z₀ ∉ S` means `H_ext = H` near `z₀`.
      have hΦ_an : AnalyticAt ℂ Φ z₀ := by
        by_contra hnot
        exact hzS ((hS z₀).2 ⟨hz₀, hnot⟩)
      have h_ne_S : ∀ᶠ z in 𝓝 z₀, ∀ ρ ∈ S, z ≠ ρ := by
        refine eventually_all_finset S |>.2 fun ρ hρ ↦ isOpen_ne.mem_nhds ?_
        rintro rfl; exact hzS hρ
      have h_eq_nhds : H_ext =ᶠ[𝓝 z₀] H := by
        filter_upwards [h_ne_S] with z hz
        have hz_not : z ∉ S := fun hmem ↦ hz z hmem rfl
        simp [H_ext, hz_not]
      have hH_at : DifferentiableAt ℂ H z₀ := by
        refine hΦ_an.differentiableAt.sub (DifferentiableAt.fun_sum fun ρ hρ ↦
          DifferentiableAt.div (differentiableAt_const _)
            (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.2 ?_))
        rintro rfl; exact hzS hρ
      exact hH_at.congr_of_eventuallyEq h_eq_nhds
  have hHK_zero : rectIntegral (fun z ↦ H_ext z * K z) a b c d = 0 :=
    rectIntegral_eq_zero_of_differentiableOn fun z hz ↦
      ((hH_diff z hz).mul (hK z)).differentiableWithinAt
  have h_bdy_notS (z : ℂ) (hzR : z ∈ R) (hb : z.re = a ∨ z.re = b ∨ z.im = c ∨ z.im = d) :
      z ∉ S := fun hzS ↦ ((hS z).1 hzS).2 (h_bdy z hzR hb)
  have h_bot_mem (x : ℝ) (hx : x ∈ Set.uIcc a b) : (x : ℂ) + (c : ℂ) * I ∈ R :=
    ⟨by simpa using hx, by simp⟩
  have h_top_mem (x : ℝ) (hx : x ∈ Set.uIcc a b) : (x : ℂ) + (d : ℂ) * I ∈ R :=
    ⟨by simpa using hx, by simp⟩
  have h_right_mem (y : ℝ) (hy : y ∈ Set.uIcc c d) : (b : ℂ) + (y : ℂ) * I ∈ R :=
    ⟨by simp, by simpa using hy⟩
  have h_left_mem (y : ℝ) (hy : y ∈ Set.uIcc c d) : (a : ℂ) + (y : ℂ) * I ∈ R :=
    ⟨by simp, by simpa using hy⟩
  have hH_zero : rectIntegral (fun z ↦ H z * K z) a b c d = 0 := by
    rw [← hHK_zero]
    refine rectIntegral_congr
      (fun x hx ↦ by
        have hn := h_bdy_notS _ (h_bot_mem x hx) (Or.inr (Or.inr (Or.inl (by simp))))
        simp [H_ext, hn])
      (fun x hx ↦ by
        have hn := h_bdy_notS _ (h_top_mem x hx) (Or.inr (Or.inr (Or.inr (by simp))))
        simp [H_ext, hn])
      (fun y hy ↦ by
        have hn := h_bdy_notS _ (h_right_mem y hy) (Or.inr (Or.inl (by simp)))
        simp [H_ext, hn])
      (fun y hy ↦ by
        have hn := h_bdy_notS _ (h_left_mem y hy) (Or.inl (by simp))
        simp [H_ext, hn])
  -- Now split `H z * K z = Φ z * K z - ∑ ρ ∈ S, r ρ * (K z / (z - ρ))`.
  have h_int_ΦK (γ : ℝ → ℂ) (hγ : Continuous γ) (u v : ℝ)
      (h_an : ∀ t ∈ Set.uIcc u v, AnalyticAt ℂ Φ (γ t)) :
      IntervalIntegrable (fun t ↦ Φ (γ t) * K (γ t)) volume u v := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    exact ((h_an t ht).continuousAt.comp_continuousWithinAt hγ.continuousWithinAt).mul
      (hK.continuous.comp hγ).continuousWithinAt
  have h_int_pole (ρ : ℂ) (hρ : ρ ∈ S) (γ : ℝ → ℂ) (hγ : Continuous γ) (u v : ℝ)
      (hne : ∀ t ∈ Set.uIcc u v, γ t ≠ ρ) :
      IntervalIntegrable (fun t ↦ r ρ * (K (γ t) / (γ t - ρ))) volume u v := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    exact continuousWithinAt_const.mul ((hK.continuous.comp hγ).continuousWithinAt.div
      (hγ.continuousWithinAt.sub continuousWithinAt_const) (sub_ne_zero.2 (hne t ht)))
  have h_int_sum (γ : ℝ → ℂ) (hγ : Continuous γ) (u v : ℝ)
      (hne : ∀ ρ ∈ S, ∀ t ∈ Set.uIcc u v, γ t ≠ ρ) :
      IntervalIntegrable (fun t ↦ ∑ ρ ∈ S, r ρ * (K (γ t) / (γ t - ρ))) volume u v := by
    convert IntervalIntegrable.sum S fun ρ hρ ↦ h_int_pole ρ hρ γ hγ u v (hne ρ hρ) using 1
    ext t; simp
  have h_congr2 :
      rectIntegral (fun z ↦ H z * K z) a b c d =
        rectIntegral (fun z ↦ Φ z * K z - ∑ ρ ∈ S, r ρ * (K z / (z - ρ))) a b c d :=
    rectIntegral_congr
      (fun _ _ ↦ by simp only [H, sub_mul, Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
      (fun _ _ ↦ by simp only [H, sub_mul, Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
      (fun _ _ ↦ by simp only [H, sub_mul, Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
      (fun _ _ ↦ by simp only [H, sub_mul, Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [h_congr2, rectIntegral_sub
    (h_int_ΦK _ (by fun_prop) a b fun x hx ↦ h_bdy _ (h_bot_mem x hx) (Or.inr (Or.inr (Or.inl (by simp)))))
    (h_int_ΦK _ (by fun_prop) a b fun x hx ↦ h_bdy _ (h_top_mem x hx) (Or.inr (Or.inr (Or.inr (by simp)))))
    (h_int_ΦK _ (by fun_prop) c d fun y hy ↦ h_bdy _ (h_right_mem y hy) (Or.inr (Or.inl (by simp))))
    (h_int_ΦK _ (by fun_prop) c d fun y hy ↦ h_bdy _ (h_left_mem y hy) (Or.inl (by simp)))
    (h_int_sum _ (by fun_prop) a b fun ρ hρ x hx h0 ↦ h_bdy_notS _ (h_bot_mem x hx)
      (Or.inr (Or.inr (Or.inl (by simp)))) (by rw [h0]; exact hρ))
    (h_int_sum _ (by fun_prop) a b fun ρ hρ x hx h0 ↦ h_bdy_notS _ (h_top_mem x hx)
      (Or.inr (Or.inr (Or.inr (by simp)))) (by rw [h0]; exact hρ))
    (h_int_sum _ (by fun_prop) c d fun ρ hρ y hy h0 ↦ h_bdy_notS _ (h_right_mem y hy)
      (Or.inr (Or.inl (by simp))) (by rw [h0]; exact hρ))
    (h_int_sum _ (by fun_prop) c d fun ρ hρ y hy h0 ↦ h_bdy_notS _ (h_left_mem y hy)
      (Or.inl (by simp)) (by rw [h0]; exact hρ))] at hH_zero
  have h_eq_sum : rectIntegral (fun z ↦ Φ z * K z) a b c d =
      rectIntegral (fun z ↦ ∑ ρ ∈ S, r ρ * (K z / (z - ρ))) a b c d := sub_eq_zero.1 hH_zero
  rw [h_eq_sum, rectIntegral_sum S (fun ρ z ↦ r ρ * (K z / (z - ρ))) a b c d
    (fun ρ hρ ↦ h_int_pole ρ hρ _ (by fun_prop) a b fun x hx h0 ↦
      h_bdy_notS _ (h_bot_mem x hx) (Or.inr (Or.inr (Or.inl (by simp)))) (by rw [h0]; exact hρ))
    (fun ρ hρ ↦ h_int_pole ρ hρ _ (by fun_prop) a b fun x hx h0 ↦
      h_bdy_notS _ (h_top_mem x hx) (Or.inr (Or.inr (Or.inr (by simp)))) (by rw [h0]; exact hρ))
    (fun ρ hρ ↦ h_int_pole ρ hρ _ (by fun_prop) c d fun y hy h0 ↦
      h_bdy_notS _ (h_right_mem y hy) (Or.inr (Or.inl (by simp))) (by rw [h0]; exact hρ))
    (fun ρ hρ ↦ h_int_pole ρ hρ _ (by fun_prop) c d fun y hy h0 ↦
      h_bdy_notS _ (h_left_mem y hy) (Or.inl (by simp)) (by rw [h0]; exact hρ)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
  obtain ⟨h1, h2, h3, h4⟩ := hS_int ρ hρ
  rw [rectIntegral_const_mul, rectIntegral_div_sub_eq hK h1 h2 h3 h4]
  ring

/-- **Gaussian inverse Laplace identity (`global-dyadic-consumer-investigation.md` §5):**
for `Φ(3 + iy) = ∫_{v > 0} E(v) e^{(-2 - iy) v} dv` with `|E(v)| ≤ C e^v`, `β > 0`, `c > 0`, `u > 0`,
and `Q_c(z) = (z - β) + c (z - β)^2`:
`(1 / (2 π)) ∫_{-∞}^∞ Φ(3 + iy) e^{u Q_c(3 + iy)} dy` equals the positive Gaussian average
`(4 π c u)^{-1/2} ∫_0^∞ E(v) e^{(1 - β) v} exp(-(v - u)^2 / (4 c u)) dv`. -/
private lemma gaussian_laplace_identity {E : ℝ → ℝ} {C : ℝ} (hE : Measurable E)
    (hE_growth : ∀ v ≥ (0 : ℝ), |E v| ≤ C * Real.exp v)
    {Φ : ℂ → ℂ}
    (hΦ_eq : ∀ s : ℂ, 2 < s.re → Φ s = ∫ v : ℝ in Ioi 0, (E v : ℂ) * cexp ((1 - s) * (v : ℂ)))
    {β c u : ℝ} (hc : 0 < c) (hu : 0 < u) :
    (1 / (2 * Real.pi : ℂ)) *
        ∫ y : ℝ, Φ (3 + y * I) *
          cexp ((u : ℂ) * (((3 + y * I) - β) + (c : ℂ) * ((3 + y * I) - β) ^ 2)) =
      (((1 / Real.sqrt (4 * Real.pi * c * u)) *
        ∫ v : ℝ in Ioi 0,
          E v * Real.exp ((1 - β) * v) * Real.exp (-((v - u) ^ 2 / (4 * c * u))) : ℝ) : ℂ) := by
  let s₀ : ℝ := 3 - β
  let Q (y : ℝ) : ℂ := ((3 + (y : ℂ) * I) - β) + (c : ℂ) * ((3 + (y : ℂ) * I) - β) ^ 2
  have hQ_re (y : ℝ) : ((u : ℂ) * Q y).re = u * (s₀ + c * s₀ ^ 2) - u * c * y ^ 2 := by
    have hsq : ((3 + (y : ℂ) * I) - β) ^ 2 =
        (((s₀ ^ 2 - y ^ 2 : ℝ) : ℂ)) + (((2 * s₀ * y : ℝ) : ℂ)) * I := by
      dsimp only [s₀]
      apply Complex.ext
      · simp [sq]
      · simp [sq]; ring
    dsimp only [Q]
    rw [hsq]
    simp only [s₀, Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im, Complex.add_im, Complex.sub_im,
      Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hΦ3 (y : ℝ) : Φ (3 + y * I) = ∫ v : ℝ in Ioi 0, (E v : ℂ) * cexp ((-2 - y * I) * (v : ℂ)) := by
    have hre : 2 < (3 + (y : ℂ) * I).re := by simp; norm_num
    rw [hΦ_eq _ hre]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
    congr 2; ring
  have hC_nn : 0 ≤ C := by
    have h0 := hE_growth 0 le_rfl
    rw [Real.exp_zero, mul_one] at h0
    exact (abs_nonneg _).trans h0
  -- Fubini on `ℝ × Ioi 0`: product integrability of `(y, v) ↦ E v * cexp((-2 - iy) v + u Q y)`.
  let F (y v : ℝ) : ℂ := (E v : ℂ) * cexp ((-2 - (y : ℂ) * I) * (v : ℂ)) * cexp ((u : ℂ) * Q y)
  have h_int_y : Integrable (fun y : ℝ ↦ Real.exp (u * (s₀ + c * s₀ ^ 2) - u * c * y ^ 2)) volume := by
    have h1 : Integrable (fun y : ℝ ↦ Real.exp (-(u * c) * y ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by positivity)
    convert h1.const_mul (Real.exp (u * (s₀ + c * s₀ ^ 2))) using 1
    ext y; rw [← Real.exp_add]; congr 1; ring
  have h_int_v : Integrable (fun v : ℝ ↦ C * Real.exp (-v)) (volume.restrict (Ioi 0)) := by
    have h1 := integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0
    simpa [IntegrableOn] using h1.const_mul C
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (volume.prod (volume.restrict (Ioi 0))) := by
    have hE_m : Measurable (fun p : ℝ × ℝ ↦ (E p.2 : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (hE.comp measurable_snd)
    have h1 : Measurable (fun p : ℝ × ℝ ↦ cexp ((-2 - (p.1 : ℂ) * I) * (p.2 : ℂ))) := by fun_prop
    have h2 : Measurable (fun p : ℝ × ℝ ↦ cexp ((u : ℂ) * Q p.1)) := by
      dsimp only [Q]; fun_prop
    exact ((hE_m.mul h1).mul h2).aestronglyMeasurable
  have hF_int : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioi 0))) := by
    refine (h_int_y.mul_prod h_int_v).mono' hF_meas ?_
    have h_ae : ∀ᵐ p : ℝ × ℝ ∂(volume.prod (volume.restrict (Ioi 0))), 0 < p.2 := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)]
      exact Filter.Eventually.of_forall fun _ ↦ ae_restrict_mem measurableSet_Ioi
    filter_upwards [h_ae] with ⟨y, v⟩ hv
    change ‖F y v‖ ≤ _
    dsimp only [F]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, Complex.norm_exp,
      hQ_re y]
    have hre_v : ((-2 - (y : ℂ) * I) * (v : ℂ)).re = -2 * v := by simp
    rw [hre_v]
    calc |E v| * Real.exp (-2 * v) * Real.exp (u * (s₀ + c * s₀ ^ 2) - u * c * y ^ 2)
        ≤ (C * Real.exp v) * Real.exp (-2 * v) *
            Real.exp (u * (s₀ + c * s₀ ^ 2) - u * c * y ^ 2) := by
          gcongr; exact hE_growth v hv.le
      _ = Real.exp (u * (s₀ + c * s₀ ^ 2) - u * c * y ^ 2) * (C * Real.exp (-v)) := by
          have : Real.exp v * Real.exp (-2 * v) = Real.exp (-v) := by
            rw [← Real.exp_add]; congr 1; ring
          calc C * Real.exp v * Real.exp (-2 * v) *
                Real.exp (u * (s₀ + c * s₀ ^ 2) - u * c * y ^ 2)
              = C * (Real.exp v * Real.exp (-2 * v)) *
                Real.exp (u * (s₀ + c * s₀ ^ 2) - u * c * y ^ 2) := by ring
            _ = C * Real.exp (-v) *
                Real.exp (u * (s₀ + c * s₀ ^ 2) - u * c * y ^ 2) := by rw [this]
            _ = Real.exp (u * (s₀ + c * s₀ ^ 2) - u * c * y ^ 2) * (C * Real.exp (-v)) := by ring
  -- Evaluate the inner Gaussian integral in `y` for each `v`.
  have h_inner (v : ℝ) :
      ∫ y : ℝ, F y v =
        (E v : ℂ) * (((Real.sqrt (Real.pi / (u * c)) *
          Real.exp ((1 - β) * v - (v - u) ^ 2 / (4 * c * u)) : ℝ) : ℂ)) := by
    have h_factor (y : ℝ) : F y v = (E v : ℂ) *
        cexp ((-(u * c : ℝ) : ℂ) * (y : ℂ) ^ 2 +
          (I * ((u - v + 2 * u * c * s₀ : ℝ) : ℂ)) * (y : ℂ) +
          ((u * s₀ + u * c * s₀ ^ 2 - 2 * v : ℝ) : ℂ)) := by
      dsimp only [F, Q, s₀]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      linear_combination (u : ℂ) * (c : ℂ) * (y : ℂ) ^ 2 * Complex.I_sq
    simp_rw [h_factor, MeasureTheory.integral_const_mul]
    congr 1
    have hb_re : ((-(u * c : ℝ) : ℂ)).re < 0 := by
      simp; positivity
    rw [integral_cexp_quadratic hb_re]
    have h_sqrt : (Real.pi / -(-(u * c : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
        ((Real.sqrt (Real.pi / (u * c)) : ℝ) : ℂ) := by
      rw [neg_neg, ← Complex.ofReal_div, Real.sqrt_eq_rpow,
        Complex.ofReal_cpow (by positivity)]
      norm_num
    have h_exp_arg :
        ((u * s₀ + u * c * s₀ ^ 2 - 2 * v : ℝ) : ℂ) -
          (I * ((u - v + 2 * u * c * s₀ : ℝ) : ℂ)) ^ 2 / (4 * (-(u * c : ℝ) : ℂ)) =
        (((1 - β) * v - (v - u) ^ 2 / (4 * c * u) : ℝ) : ℂ) := by
      have huc : (u : ℂ) * (c : ℂ) ≠ 0 := by
        exact_mod_cast (mul_pos hu hc).ne'
      have hucR : u * c ≠ 0 := (mul_pos hu hc).ne'
      rw [mul_pow, Complex.I_sq, neg_one_mul]
      dsimp only [s₀]
      push_cast
      field_simp [huc, hu.ne', hc.ne']
      ring
    rw [h_sqrt, h_exp_arg, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  -- Swap integrals via Fubini and simplify constants.
  have h_lhs :
      ∫ y : ℝ, Φ (3 + y * I) * cexp ((u : ℂ) * Q y) = ∫ y : ℝ, ∫ v : ℝ in Ioi 0, F y v := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [hΦ3 y, ← MeasureTheory.integral_mul_const]
  rw [h_lhs, MeasureTheory.integral_integral_swap hF_int]
  simp_rw [h_inner]
  have h_const :
      (1 / (2 * Real.pi : ℂ)) * ((Real.sqrt (Real.pi / (u * c)) : ℝ) : ℂ) =
        ((1 / Real.sqrt (4 * Real.pi * c * u) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_one,
      ← Complex.ofReal_div, ← Complex.ofReal_mul]
    congr 1
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsq : Real.sqrt (Real.pi / (u * c)) = Real.sqrt Real.pi / Real.sqrt (u * c) :=
      Real.sqrt_div hpi.le _
    have h4 : Real.sqrt (4 * Real.pi * c * u) = 2 * Real.sqrt Real.pi * Real.sqrt (u * c) := by
      rw [show 4 * Real.pi * c * u = (2 ^ 2 * Real.pi) * (u * c) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [hsq, h4]
    have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 hpi).ne'
    have hsuc : Real.sqrt (u * c) ≠ 0 := (Real.sqrt_pos.2 (mul_pos hu hc)).ne'
    have hsq_pi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt hpi.le
    field_simp
    nlinarith [hsq_pi]
  have h_pull :
      ∫ v : ℝ in Ioi 0,
        (E v : ℂ) * (((Real.sqrt (Real.pi / (u * c)) *
          Real.exp ((1 - β) * v - (v - u) ^ 2 / (4 * c * u)) : ℝ) : ℂ)) =
      ((Real.sqrt (Real.pi / (u * c)) : ℝ) : ℂ) *
        (((∫ v : ℝ in Ioi 0,
          E v * Real.exp ((1 - β) * v) * Real.exp (-((v - u) ^ 2 / (4 * c * u))) : ℝ) : ℂ)) := by
    have h_ofReal :
        (((∫ v : ℝ in Ioi 0,
            E v * Real.exp ((1 - β) * v) * Real.exp (-((v - u) ^ 2 / (4 * c * u))) : ℝ) : ℂ)) =
          ∫ v : ℝ in Ioi 0,
            (((E v * Real.exp ((1 - β) * v) * Real.exp (-((v - u) ^ 2 / (4 * c * u))) : ℝ) : ℂ)) :=
      (Complex.ofRealCLM.integral_comp_comm
        (by
          -- Integrability follows directly from `hF_int` via `h_inner`, or directly from `hE_growth`.
          have h_quad : Integrable (fun v : ℝ ↦
              Real.exp (-(1 / (4 * c * u)) * (v - (u + 2 * (2 - β) * c * u)) ^ 2)) volume :=
            (integrable_exp_neg_mul_sq (show 0 < 1 / (4 * c * u) by positivity)).comp_sub_right _
          have h_dom : IntegrableOn (fun v : ℝ ↦
              C * Real.exp ((2 - β) * v - (v - u) ^ 2 / (4 * c * u))) (Ioi 0) := by
            have h_all : Integrable (fun v : ℝ ↦
                C * Real.exp ((2 - β) * v - (v - u) ^ 2 / (4 * c * u))) volume := by
              convert h_quad.const_mul (C * Real.exp ((2 - β) * u + (2 - β) ^ 2 * c * u)) using 1
              ext v
              rw [mul_assoc C, ← Real.exp_add]
              congr 2
              field_simp [hc.ne', hu.ne']
              ring
            exact h_all.integrableOn
          refine h_dom.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
          calc |E v| * Real.exp ((1 - β) * v) * Real.exp (-((v - u) ^ 2 / (4 * c * u)))
              ≤ C * Real.exp v * Real.exp ((1 - β) * v) * Real.exp (-((v - u) ^ 2 / (4 * c * u))) := by
                gcongr; exact hE_growth v hv.le
            _ = C * Real.exp ((2 - β) * v - (v - u) ^ 2 / (4 * c * u)) := by
                rw [mul_assoc C, ← Real.exp_add, mul_assoc C, ← Real.exp_add]; congr 2; ring)).symm
    rw [h_ofReal, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
    rw [sub_eq_add_neg, Real.exp_add]
    push_cast
    ring
  rw [h_pull, ← mul_assoc, h_const, ← Complex.ofReal_mul]

/-- **Uniform upper bound on the positive Gaussian average on middle intervals `[2 U, V / 2]`
(`global-dyadic-consumer-investigation.md` §5):** if `|E v| ≤ C e^v` for `v ≥ 0`, `0 < c < 1 / 48`,
`β > 0`, `1 ≤ U`, `4 * U ≤ V`, and `E v ≤ C' e^{(β - 1) v}` on `[U, V]`, then for EVERY
`u ∈ [2 U, V / 2]`, the Gaussian average is bounded above by `max C' 0 + 2 * C / √(4 π c)`
independently of `U`, `V`, and `u`. -/
private lemma gaussian_average_le_const {E : ℝ → ℝ} {C C' β c U V u : ℝ}
    (hE : Measurable E) (hE_growth : ∀ v ≥ (0 : ℝ), |E v| ≤ C * Real.exp v)
    (hβ : 0 < β) (hc : 0 < c) (hc48 : c < 1 / 48)
    (hU : 1 ≤ U) (hUV : 4 * U ≤ V)
    (hblock : ∀ v ∈ Set.Icc U V, E v ≤ C' * Real.exp ((β - 1) * v))
    (hu_lo : 2 * U ≤ u) (hu_hi : u ≤ V / 2) :
    (1 / Real.sqrt (4 * Real.pi * c * u)) *
        ∫ v : ℝ in Ioi 0,
          E v * Real.exp ((1 - β) * v) * Real.exp (-((v - u) ^ 2 / (4 * c * u))) ≤
      max C' 0 + 2 * C / Real.sqrt (4 * Real.pi * c) := by
  have hu_pos : 0 < u := by linarith
  have hu_ge1 : 1 ≤ u := by linarith
  have hC_nn : 0 ≤ C := by
    have h0 := hE_growth 0 le_rfl
    rw [Real.exp_zero, mul_one] at h0
    exact (abs_nonneg _).trans h0
  let g (v : ℝ) : ℝ := E v * Real.exp ((1 - β) * v) * Real.exp (-((v - u) ^ 2 / (4 * c * u)))
  let G (v : ℝ) : ℝ := Real.exp (-((v - u) ^ 2 / (4 * c * u)))
  -- Integrability of `g` on `Ioi 0`: `|g v| ≤ C * exp(2 v - (v - u)^2 / (4 c u))`.
  have hg_int_dom : IntegrableOn (fun v : ℝ ↦ C * Real.exp (2 * v - (v - u) ^ 2 / (4 * c * u)))
      (Ioi 0) := by
    have h_quad : Integrable (fun v : ℝ ↦ Real.exp (-(1 / (4 * c * u)) * (v - (u + 4 * c * u)) ^ 2))
        volume :=
      (integrable_exp_neg_mul_sq (show 0 < 1 / (4 * c * u) by positivity)).comp_sub_right _
    have h_all : Integrable (fun v : ℝ ↦ C * Real.exp (2 * v - (v - u) ^ 2 / (4 * c * u))) volume := by
      convert h_quad.const_mul (C * Real.exp (2 * u + 4 * c * u)) using 1
      ext v
      rw [mul_assoc C, ← Real.exp_add]
      congr 2
      field_simp [hc.ne', hu_pos.ne']
      ring
    exact h_all.integrableOn
  have hg_int : IntegrableOn g (Ioi 0) := by
    refine hg_int_dom.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ ?_)
    have h1 : |E v * Real.exp ((1 - β) * v) * Real.exp (-((v - u) ^ 2 / (4 * c * u)))| ≤
        C * Real.exp v * Real.exp ((1 - β) * v) * Real.exp (-((v - u) ^ 2 / (4 * c * u))) := by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      gcongr; exact hE_growth v hv.le
    have h2 : C * Real.exp v * Real.exp ((1 - β) * v) * Real.exp (-((v - u) ^ 2 / (4 * c * u))) ≤
        C * Real.exp (2 * v - (v - u) ^ 2 / (4 * c * u)) := by
      rw [mul_assoc C, ← Real.exp_add, mul_assoc C, ← Real.exp_add]
      gcongr
      have hv_pos : 0 < v := hv
      nlinarith
    exact h1.trans h2
  -- Split `Ioi 0 = Ioc 0 U ∪ Ioc U V ∪ Ioi V`.
  have h_split1 : Ioi (0 : ℝ) = Ioc 0 U ∪ Ioi U := (Set.Ioc_union_Ioi_eq_Ioi (by linarith)).symm
  have h_split2 : Ioi U = Ioc U V ∪ Ioi V := (Set.Ioc_union_Ioi_eq_Ioi (by linarith)).symm
  have h_int_split :
      ∫ v in Ioi 0, g v =
        (∫ v in Ioc 0 U, g v) + (∫ v in Ioc U V, g v) + (∫ v in Ioi V, g v) := by
    rw [h_split1, MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hg_int.mono_set (Set.Ioc_subset_Ioi_self)) (hg_int.mono_set (Set.Ioi_subset_Ioi (by linarith))),
      h_split2, MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hg_int.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (by linarith))))
      (hg_int.mono_set (Set.Ioi_subset_Ioi (by linarith))), add_assoc]
  -- 1. Middle block `Ioc U V`: `g v ≤ max C' 0 * G v`, integral of `G` over `ℝ` is `√(4 π c u)`.
  have hG_int : Integrable G volume := by
    have h := (integrable_exp_neg_mul_sq (show 0 < 1 / (4 * c * u) by positivity)).comp_sub_right u
    convert h using 1
    ext v; dsimp [G]; congr 1; ring
  have hG_total : ∫ v : ℝ, G v = Real.sqrt (4 * Real.pi * c * u) := by
    have h_shift : ∫ v : ℝ, G v = ∫ t : ℝ, Real.exp (-(1 / (4 * c * u)) * t ^ 2) := by
      rw [← MeasureTheory.integral_sub_right_eq_self (μ := volume)
        (fun t : ℝ ↦ Real.exp (-(1 / (4 * c * u)) * t ^ 2)) u]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
      dsimp only [G]; congr 1; ring
    rw [h_shift, integral_gaussian]
    congr 1; field_simp
  have h_mid : ∫ v in Ioc U V, g v ≤ max C' 0 * Real.sqrt (4 * Real.pi * c * u) := by
    have h_pt : ∀ v ∈ Ioc U V, g v ≤ max C' 0 * G v := fun v hv ↦ by
      have hv_cc : v ∈ Set.Icc U V := Set.Ioc_subset_Icc_self hv
      have h1 : E v * Real.exp ((1 - β) * v) ≤ max C' 0 := by
        calc E v * Real.exp ((1 - β) * v)
            ≤ (C' * Real.exp ((β - 1) * v)) * Real.exp ((1 - β) * v) := by
              gcongr; exact hblock v hv_cc
          _ = C' * Real.exp (((β - 1) + (1 - β)) * v) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
          _ = C' := by simp
          _ ≤ max C' 0 := le_max_left _ _
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    calc ∫ v in Ioc U V, g v
        ≤ ∫ v in Ioc U V, max C' 0 * G v :=
          MeasureTheory.setIntegral_mono_on (hg_int.mono_set (Set.Ioc_subset_Ioi_self.trans
            (Set.Ioi_subset_Ioi (by linarith)))) (hG_int.const_mul _).integrableOn
            measurableSet_Ioc h_pt
      _ = max C' 0 * ∫ v in Ioc U V, G v := MeasureTheory.integral_const_mul _ _
      _ ≤ max C' 0 * ∫ v : ℝ, G v :=
          mul_le_mul_of_nonneg_left
            (MeasureTheory.setIntegral_le_integral hG_int
              (Filter.Eventually.of_forall fun v ↦ (Real.exp_pos _).le))
            (le_max_right C' 0)
      _ = max C' 0 * Real.sqrt (4 * Real.pi * c * u) := by rw [hG_total]
  -- 2. Left tail `Ioc 0 U`: `u - v ≥ u / 2`, so `(v - u)^2 / (4 c u) ≥ u / (16 c) ≥ 3 u`, `g v ≤ C e^{-u}`.
  have h_left : ∫ v in Ioc 0 U, g v ≤ C := by
    have h_pt : ∀ v ∈ Ioc 0 U, g v ≤ C * Real.exp (-u) := fun v hv ↦ by
      have hv0 : 0 < v := hv.1
      have hvU : v ≤ U := hv.2
      have h_uv : u / 2 ≤ u - v := by linarith
      have h_sq : u ^ 2 / 4 ≤ (v - u) ^ 2 := by
        have : (u / 2) ^ 2 ≤ (u - v) ^ 2 := by nlinarith
        linarith
      have h_3u : 3 * u ≤ (v - u) ^ 2 / (4 * c * u) := by
        rw [le_div_iff₀ (by positivity)]
        have : 12 * c * u ^ 2 ≤ u ^ 2 / 4 := by nlinarith
        linarith
      have h1 : g v ≤ C * Real.exp v * Real.exp ((1 - β) * v) * Real.exp (-((v - u) ^ 2 / (4 * c * u))) := by
        dsimp only [g]
        gcongr
        exact (le_abs_self _).trans (hE_growth v hv0.le)
      calc g v ≤ C * Real.exp (v + (1 - β) * v - (v - u) ^ 2 / (4 * c * u)) := by
            refine h1.trans_eq ?_
            rw [mul_assoc C, ← Real.exp_add, mul_assoc C, ← Real.exp_add]; ring_nf
        _ ≤ C * Real.exp (-u) := by
            gcongr
            nlinarith
    have h_const_int : IntegrableOn (fun _ : ℝ ↦ C * Real.exp (-u)) (Ioc 0 U) :=
      integrableOn_const (by simp)
    calc ∫ v in Ioc 0 U, g v
        ≤ ∫ _ in Ioc 0 U, C * Real.exp (-u) :=
          MeasureTheory.setIntegral_mono_on (hg_int.mono_set Set.Ioc_subset_Ioi_self)
            h_const_int measurableSet_Ioc h_pt
      _ = U * (C * Real.exp (-u)) := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by linarith), sub_zero]
      _ ≤ C * (u * Real.exp (-u)) := by
          have hUe : 0 ≤ C * Real.exp (-u) := mul_nonneg hC_nn (Real.exp_pos _).le
          calc U * (C * Real.exp (-u)) ≤ u * (C * Real.exp (-u)) :=
                mul_le_mul_of_nonneg_right (by linarith) hUe
            _ = C * (u * Real.exp (-u)) := by ring
      _ ≤ C * 1 := by
          gcongr
          rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos u), one_mul]
          linarith [Real.add_one_le_exp u]
      _ = C := mul_one C
  -- 3. Right tail `Ioi V`: `v ≥ V ≥ 2 u`, so `(v - u)^2 / (4 c u) ≥ v / (8 c) ≥ 6 v`, `g v ≤ C e^{-4 v}`.
  have h_right : ∫ v in Ioi V, g v ≤ C := by
    have h_pt : ∀ v ∈ Ioi V, g v ≤ C * Real.exp (-4 * v) := fun v hv ↦ by
      have hvV : V < v := hv
      have hv0 : 0 < v := by linarith
      have h_6v : 6 * v ≤ (v - u) ^ 2 / (4 * c * u) := by
        rw [le_div_iff₀ (by positivity)]
        have h_diff1 : u ≤ v - u := by linarith
        have h_diff2 : v / 2 ≤ v - u := by linarith
        have h_prod : u * (v / 2) ≤ (v - u) ^ 2 := by nlinarith
        nlinarith
      have h1 : g v ≤ C * Real.exp v * Real.exp ((1 - β) * v) * Real.exp (-((v - u) ^ 2 / (4 * c * u))) := by
        dsimp only [g]
        gcongr
        exact (le_abs_self _).trans (hE_growth v hv0.le)
      calc g v ≤ C * Real.exp (v + (1 - β) * v - (v - u) ^ 2 / (4 * c * u)) := by
            refine h1.trans_eq ?_
            rw [mul_assoc C, ← Real.exp_add, mul_assoc C, ← Real.exp_add]; ring_nf
        _ ≤ C * Real.exp (-4 * v) := by
            gcongr
            nlinarith
    have h_exp4 : IntegrableOn (fun v : ℝ ↦ C * Real.exp (-4 * v)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (a := (-4 : ℝ)) (by norm_num) 0).const_mul C
    calc ∫ v in Ioi V, g v
        ≤ ∫ v in Ioi V, C * Real.exp (-4 * v) :=
          MeasureTheory.setIntegral_mono_on (hg_int.mono_set (Set.Ioi_subset_Ioi (by linarith)))
            (h_exp4.mono_set (Set.Ioi_subset_Ioi (by linarith))) measurableSet_Ioi h_pt
      _ ≤ ∫ v in Ioi 0, C * Real.exp (-4 * v) :=
          MeasureTheory.setIntegral_mono_set h_exp4
            (Filter.Eventually.of_forall fun v ↦ by positivity)
            (Filter.Eventually.of_forall fun _ hv ↦ Set.Ioi_subset_Ioi (by linarith) hv)
      _ = C * (1 / 4) := by
          rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-4 : ℝ) < 0) 0]
          norm_num
      _ ≤ C := by linarith
  -- Combine the 3 bounds.
  have hsq_ge : Real.sqrt (4 * Real.pi * c) ≤ Real.sqrt (4 * Real.pi * c * u) :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_right (by positivity) hu_ge1)
  have hsq_pos : 0 < Real.sqrt (4 * Real.pi * c) := Real.sqrt_pos.2 (by positivity)
  have hsqu_pos : 0 < Real.sqrt (4 * Real.pi * c * u) := Real.sqrt_pos.2 (by positivity)
  have h_sum : ∫ v in Ioi 0, g v ≤ max C' 0 * Real.sqrt (4 * Real.pi * c * u) + 2 * C := by
    rw [h_int_split]; linarith
  calc (1 / Real.sqrt (4 * Real.pi * c * u)) * ∫ v in Ioi 0, g v
      ≤ (1 / Real.sqrt (4 * Real.pi * c * u)) *
          (max C' 0 * Real.sqrt (4 * Real.pi * c * u) + 2 * C) := by gcongr
    _ = max C' 0 + 2 * C / Real.sqrt (4 * Real.pi * c * u) := by
        field_simp [hsqu_pos.ne']
    _ ≤ max C' 0 + 2 * C / Real.sqrt (4 * Real.pi * c) := by gcongr

/-- For `IsPolar E r` (with transform `Φ` and exponential bound `|E v| ≤ C e^v`), `Φ` is analytic
on `{s | 2 < s.re}`, uniformly bounded by `C` on `{re s = 3}`, and satisfies `r (star ρ) = star (r ρ)`
for all `0 < ρ.re`. -/
private lemma isPolar_properties {E : ℝ → ℝ} {C : ℝ} {Φ r : ℂ → ℂ}
    (hE : Measurable E) (hΦ : Meromorphic Φ)
    (hE_growth : ∀ v ≥ (0 : ℝ), |E v| ≤ C * Real.exp v)
    (hΦ_eq : ∀ s : ℂ, 2 < s.re → Φ s = ∫ v : ℝ in Ioi 0, (E v : ℂ) * cexp ((1 - s) * (v : ℂ)))
    (hΦ_res : ∀ ρ : ℂ, 0 < ρ.re → Tendsto (fun z ↦ (z - ρ) * Φ z) (𝓝[≠] ρ) (𝓝 (r ρ))) :
    (∀ s : ℂ, 2 < s.re → AnalyticAt ℂ Φ s) ∧
    (∀ y : ℝ, ‖Φ (3 + y * I)‖ ≤ C) ∧
    (∀ ρ : ℂ, 0 < ρ.re → r (star ρ) = star (r ρ)) := by
  have hC_nn : 0 ≤ C := by
    have h0 := hE_growth 0 le_rfl
    rw [Real.exp_zero, mul_one] at h0
    exact (abs_nonneg _).trans h0
  -- 1. Analyticity on `re s > 2` via `C / (s - 2) - complexMGF` (using `C e^v - E v ≥ 0`).
  have h_an_gt2 : ∀ s : ℂ, 2 < s.re → AnalyticAt ℂ Φ s := by
    let density (v : ℝ) : ℝ := C * Real.exp (2 * v) - E v * Real.exp v
    let μ : Measure ℝ := (volume.restrict (Ioi 0)).withDensity fun v ↦ (density v).toNNReal
    have h_dens_nn (v : ℝ) (hv : 0 < v) : 0 ≤ density v := by
      have h1 : E v * Real.exp v ≤ C * Real.exp v * Real.exp v := by
        gcongr; exact (le_abs_self _).trans (hE_growth v hv.le)
      have h2 : Real.exp v * Real.exp v = Real.exp (2 * v) := by
        rw [← Real.exp_add]; ring_nf
      dsimp only [density]
      nlinarith
    have h_mgf (s : ℂ) (hs : 2 < s.re) :
        s.re ∈ ProbabilityTheory.integrableExpSet (fun v : ℝ ↦ -|v|) μ ∧
        ProbabilityTheory.complexMGF (fun v : ℝ ↦ -|v|) μ s =
          (C : ℂ) / (s - 2) - Φ s := by
      have hs2 : ((2 : ℂ) - s).re < 0 := by simpa using sub_neg.2 hs
      have h_int1 : Integrable (fun v : ℝ ↦ (C : ℂ) * cexp (((2 : ℂ) - s) * v))
          (volume.restrict (Ioi 0)) :=
        (integrableOn_exp_mul_complex_Ioi hs2 0).const_mul (C : ℂ)
      have h_int2 : Integrable (fun v : ℝ ↦ (E v : ℂ) * cexp ((1 - s) * v))
          (volume.restrict (Ioi 0)) :=
        New.integrableOn_laplace_of_abs_le (α := 1) hE (by simpa using hE_growth) (by linarith)
      have h_eq : (fun v : ℝ ↦ (C : ℂ) * cexp (((2 : ℂ) - s) * v) - (E v : ℂ) * cexp ((1 - s) * v)) =ᵐ[
          volume.restrict (Ioi 0)]
          fun v : ℝ ↦ ((density v).toNNReal : ℝ) • cexp (s * (-|v| : ℝ)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
        rw [Real.coe_toNNReal (density v) (h_dens_nn v hv)]
        simp only [density, abs_of_pos hv, Complex.real_smul]
        have he1 : cexp (((2 : ℂ) - s) * (v : ℂ)) = (Real.exp (2 * v) : ℂ) * cexp (s * (-v : ℂ)) := by
          rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
        have he2 : cexp ((1 - s) * (v : ℂ)) = (Real.exp v : ℂ) * cexp (s * (-v : ℂ)) := by
          rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; ring
        rw [he1, he2]
        push_cast; ring
      have h_int_μ : Integrable (fun v : ℝ ↦ cexp (s * (-|v| : ℝ))) μ := by
        rw [integrable_withDensity_iff_integrable_smul (by fun_prop)]
        refine (h_int1.sub h_int2).congr ?_
        filter_upwards [h_eq] with v hv
        simpa [NNReal.smul_def] using hv
      refine ⟨h_int_μ.norm.congr (by simp [Complex.norm_exp]), ?_⟩
      calc ProbabilityTheory.complexMGF (fun v : ℝ ↦ -|v|) μ s
          = ∫ v : ℝ in Ioi 0, (density v).toNNReal • cexp (s * (-|v| : ℝ)) :=
            integral_withDensity_eq_integral_smul (by fun_prop) _
        _ = ∫ v : ℝ in Ioi 0, ((C : ℂ) * cexp (((2 : ℂ) - s) * v) - (E v : ℂ) * cexp ((1 - s) * v)) := by
            refine (MeasureTheory.integral_congr_ae ?_).symm
            filter_upwards [h_eq] with v hv
            simpa [NNReal.smul_def] using hv
        _ = (C : ℂ) / (s - 2) - Φ s := by
            rw [MeasureTheory.integral_sub h_int1 h_int2, MeasureTheory.integral_const_mul,
              integral_exp_mul_complex_Ioi hs2, ← neg_sub s 2, neg_div_neg_eq, ← hΦ_eq s hs]
            simp [div_eq_mul_inv]
    intro s hs
    have h_int_set : Set.Ioi (2 : ℝ) ⊆ interior (ProbabilityTheory.integrableExpSet (fun v : ℝ ↦ -|v|) μ) :=
      interior_maximal (fun x hx ↦ (h_mgf x (by simpa using hx)).1) isOpen_Ioi
    have h_an_mgf : AnalyticAt ℂ (ProbabilityTheory.complexMGF (fun v : ℝ ↦ -|v|) μ) s :=
      ProbabilityTheory.analyticAt_complexMGF (h_int_set hs)
    have h_an_inv : AnalyticAt ℂ (fun z : ℂ ↦ (C : ℂ) / (z - 2)) s := by
      have hsne : s - 2 ≠ 0 := sub_ne_zero.2 (fun h0 ↦ by simp [h0] at hs)
      exact analyticAt_const.div (analyticAt_id.sub analyticAt_const) hsne
    have h_eq_nhds : Φ =ᶠ[𝓝 s] fun z : ℂ ↦ (C : ℂ) / (z - 2) -
        ProbabilityTheory.complexMGF (fun v : ℝ ↦ -|v|) μ z := by
      filter_upwards [(isOpen_lt (continuous_const (y := (2 : ℝ))) Complex.continuous_re).mem_nhds hs]
        with z hz
      rw [(h_mgf z hz).2]
      ring
    exact (h_an_inv.sub h_an_mgf).congr h_eq_nhds.symm
  -- 2. Uniform bound `‖Φ (3 + y * I)‖ ≤ C` on the line `re s = 3`.
  have h_bound3 (y : ℝ) : ‖Φ (3 + y * I)‖ ≤ C := by
    have hre : 2 < (3 + (y : ℂ) * I).re := by simp; norm_num
    rw [hΦ_eq _ hre]
    have h_int : IntegrableOn (fun v : ℝ ↦ C * Real.exp (-v)) (Ioi 0) := by
      change Integrable (fun v : ℝ ↦ C * Real.exp (-v)) (volume.restrict (Ioi 0))
      simpa only [neg_one_mul] using
        (integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0).const_mul C
    calc ‖∫ v : ℝ in Ioi 0, (E v : ℂ) * cexp ((1 - (3 + (y : ℂ) * I)) * (v : ℂ))‖
        ≤ ∫ v : ℝ in Ioi 0, ‖(E v : ℂ) * cexp ((1 - (3 + (y : ℂ) * I)) * (v : ℂ))‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ v : ℝ in Ioi 0, C * Real.exp (-v) := by
          refine MeasureTheory.setIntegral_mono_on
            (New.integrableOn_laplace_of_abs_le (α := 1) hE (by simpa using hE_growth) (by linarith)).norm
            h_int measurableSet_Ioi fun v hv ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
          have hre_v : ((1 - (3 + (y : ℂ) * I)) * (v : ℂ)).re = -2 * v := by simp; ring
          rw [hre_v]
          calc |E v| * Real.exp (-2 * v) ≤ (C * Real.exp v) * Real.exp (-2 * v) := by
                gcongr; exact hE_growth v hv.le
            _ = C * Real.exp (-v) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ = C := by
          rw [MeasureTheory.integral_const_mul,
            show (∫ a : ℝ in Ioi 0, Real.exp (-a)) = ∫ a : ℝ in Ioi 0, Real.exp ((-1 : ℝ) * a) by
              simp,
            integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0]
          norm_num
  -- 3. Conjugate symmetry: `Φ_conj s = star (Φ (star s))` agrees with `Φ` on `re s > 2`.
  let Φc (s : ℂ) : ℂ := star (Φ (star s))
  have hΦc_eq_gt2 (s : ℂ) (hs : 2 < s.re) : Φc s = Φ s := by
    have hs_star : 2 < (star s).re := by simpa using hs
    dsimp only [Φc]
    rw [hΦ_eq (star s) hs_star, hΦ_eq s hs]
    have h_conj_int := Complex.conjCLE.integral_comp_comm
      (μ := volume.restrict (Ioi 0))
      (fun v : ℝ ↦ (E v : ℂ) * cexp ((1 - star s) * (v : ℂ)))
    change Complex.conjCLE (∫ v : ℝ in Ioi 0, (E v : ℂ) * cexp ((1 - star s) * (v : ℂ))) = _
    rw [← h_conj_int]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
    change star ((E v : ℂ) * cexp ((1 - star s) * (v : ℂ))) = _
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      map_sub, map_one, Complex.conj_ofReal, ← Complex.star_def, star_star]
  have h_an_conj_iff {f : ℂ → ℂ} {z : ℂ} :
      AnalyticAt ℂ (fun w ↦ star (f (star w))) z ↔ AnalyticAt ℂ f (star z) := by
    have h_fwd {g : ℂ → ℂ} {w₀ : ℂ} (hg : AnalyticAt ℂ g (star w₀)) :
        AnalyticAt ℂ (fun w ↦ star (g (star w))) w₀ := by
      obtain ⟨r, hr, hball⟩ := hg.exists_ball_analyticOnNhd
      have hdiff : DifferentiableOn ℂ (fun w ↦ star (g (star w))) (Metric.ball w₀ r) := fun w hw ↦ by
        have hw' : star w ∈ Metric.ball (star w₀) r := by
          simpa [Metric.mem_ball, Complex.dist_conj_conj] using hw
        have hd := (hball (star w) hw').differentiableAt.conj_conj
        have h_eq : (⇑(starRingEnd ℂ) ∘ g ∘ ⇑(starRingEnd ℂ)) = fun u ↦ star (g (star u)) := rfl
        rw [h_eq, show (starRingEnd ℂ) (star w) = w from star_star w] at hd
        exact hd.differentiableWithinAt
      exact hdiff.analyticAt (Metric.ball_mem_nhds w₀ hr)
    refine ⟨fun h ↦ ?_, h_fwd⟩
    have h' := h_fwd (w₀ := star z) (by simpa using h)
    simpa [star_star] using h'
  have hΦc_mero : Meromorphic Φc := fun z ↦ by
    obtain ⟨n, hn⟩ := hΦ (star z)
    refine ⟨n, ?_⟩
    have h_an : AnalyticAt ℂ (fun w ↦ star (((star w - star z) ^ n • Φ (star w)))) z :=
      h_an_conj_iff.2 hn
    refine h_an.congr (Filter.Eventually.of_forall fun w ↦ ?_)
    simp [Φc, smul_eq_mul, star_mul', star_pow, star_sub]
  -- By identity theorem on `ℂ`, `Φc =ᶠ[𝓝[≠] z] Φ` for every `z : ℂ`.
  have hΦc_ev (z : ℂ) : Φc =ᶠ[𝓝[≠] z] Φ := by
    let a : ℝ := min z.re 0 - 1
    exact New.eventuallyEq_of_eq_far_right (a := a) (b := 2)
      (fun w _ ↦ hΦc_mero w) (fun w _ ↦ hΦ w) hΦc_eq_gt2 (by dsimp [a]; linarith [min_le_left z.re 0])
  have h_r_conj (ρ : ℂ) (hρ : 0 < ρ.re) : r (star ρ) = star (r ρ) := by
    have hρ' : 0 < (star ρ).re := by simpa using hρ
    have h1 : Tendsto (fun z ↦ (z - ρ) * Φc z) (𝓝[≠] ρ) (𝓝 (r ρ)) :=
      (hΦ_res ρ hρ).congr' ((hΦc_ev ρ).mono fun z hz ↦ by dsimp only; rw [hz])
    have h2 : Tendsto (fun z ↦ star ((z - ρ) * Φc z)) (𝓝[≠] ρ) (𝓝 (star (r ρ))) :=
      (continuous_star.tendsto (r ρ)).comp h1
    have h_conj_map : Tendsto (star : ℂ → ℂ) (𝓝[≠] (star ρ)) (𝓝[≠] ρ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(continuous_star.tendsto (star ρ)).mono_left nhdsWithin_le_nhds |>.trans
        (by rw [star_star]), eventually_nhdsWithin_iff.2 (Filter.Eventually.of_forall fun w hw ↦ ?_)⟩
      intro hEq
      exact hw (by simpa [star_star] using congrArg star hEq)
    have h3 : Tendsto (fun w ↦ (w - star ρ) * Φ w) (𝓝[≠] (star ρ)) (𝓝 (star (r ρ))) := by
      have hcomp := h2.comp h_conj_map
      refine hcomp.congr' (Filter.Eventually.of_forall fun w ↦ ?_)
      simp [Φc, star_mul', star_sub]
    exact tendsto_nhds_unique (hΦ_res (star ρ) hρ') h3
  exact ⟨h_an_gt2, h_bound3, h_r_conj⟩

/-- Every nonempty open interval `(a, b)` contains a point outside any given finite set `F`. -/
private lemma exists_mem_Ioo_notMem_finset {a b : ℝ} (hab : a < b) (F : Finset ℝ) :
    ∃ x ∈ Set.Ioo a b, x ∉ F := by
  have hinf : (Set.Ioo a b).Infinite := Set.Ioo_infinite hab
  obtain ⟨x, hx_ioo, hx_not⟩ := hinf.exists_notMem_finset F
  exact ⟨x, hx_ioo, hx_not⟩

/-- **Contour-shift error bound:** on a rectangle `[σ₁, 3] × [-T', T']` avoiding poles on its
boundary where `Re Q(x ± i T') ≤ -1` and `Re Q(σ₁ + i y) ≤ 0`, the Gaussian average differs from
the real part of the residue sum by at most a uniform constant `B_err` for all `u ≥ 1`. -/
private lemma gaussian_contour_err_le {E : ℝ → ℝ} {C β c σ₁ T' M_e : ℝ} {Φ r : ℂ → ℂ}
    (hE : Measurable E) (hΦ : Meromorphic Φ)
    (hE_growth : ∀ v ≥ (0 : ℝ), |E v| ≤ C * Real.exp v)
    (hΦ_eq : ∀ s : ℂ, 2 < s.re → Φ s = ∫ v : ℝ in Ioi 0, (E v : ℂ) * cexp ((1 - s) * (v : ℂ)))
    (hΦ_res : ∀ ρ : ℂ, 0 < ρ.re → Tendsto (fun z ↦ (z - ρ) * Φ z) (𝓝[≠] ρ) (𝓝 (r ρ)))
    (h_an_gt2 : ∀ s : ℂ, 2 < s.re → AnalyticAt ℂ Φ s)
    (h_bound3 : ∀ y : ℝ, ‖Φ (3 + y * I)‖ ≤ C)
    (hC_nn : 0 ≤ C) (hc_pos : 0 < c) (hσ₁_pos : 0 < σ₁) (hσ₁_lt_3 : σ₁ < 3) (hT'_pos : 0 < T')
    (h_bdy : ∀ z ∈ (Set.uIcc σ₁ 3 ×ℂ Set.uIcc (-T') T'),
      (z.re = σ₁ ∨ z.re = 3 ∨ z.im = -T' ∨ z.im = T') → AnalyticAt ℂ Φ z)
    (S : Finset ℂ) (hS_iff : ∀ z : ℂ, z ∈ S ↔ z ∈ (Set.uIcc σ₁ 3 ×ℂ Set.uIcc (-T') T') ∧ ¬AnalyticAt ℂ Φ z)
    (hQ_horiz : ∀ x ∈ Set.uIcc σ₁ 3, ∀ s : ℝ, |s| = T' →
      ((((x : ℂ) + (s : ℂ) * I - β) + (c : ℂ) * ((x : ℂ) + (s : ℂ) * I - β) ^ 2)).re ≤ -1)
    (hQ_left : ∀ y : ℝ,
      ((((σ₁ : ℂ) + (y : ℂ) * I - β) + (c : ℂ) * ((σ₁ : ℂ) + (y : ℂ) * I - β) ^ 2)).re ≤ 0)
    (hMe_nn : 0 ≤ M_e)
    (hMe_bot : ∀ x ∈ Set.uIcc σ₁ 3, ‖Φ (x + (-T') * I)‖ ≤ M_e)
    (hMe_top : ∀ x ∈ Set.uIcc σ₁ 3, ‖Φ (x + T' * I)‖ ≤ M_e)
    (hMe_left : ∀ y ∈ Set.uIcc (-T') T', ‖Φ (σ₁ + y * I)‖ ≤ M_e)
    {u : ℝ} (hu1 : 1 ≤ u) :
    |((1 / Real.sqrt (4 * Real.pi * c * u)) *
        ∫ v : ℝ in Ioi 0,
          E v * Real.exp ((1 - β) * v) * Real.exp (-((v - u) ^ 2 / (4 * c * u)))) -
      (∑ ρ ∈ S, r ρ * cexp ((u : ℂ) * ((ρ - β) + (c : ℂ) * (ρ - β) ^ 2))).re| ≤
      (2 * M_e * (3 - σ₁) + M_e * (2 * T') + 2 * C * Real.sqrt (Real.pi / c)) / (2 * Real.pi) := by
  have hu : 0 < u := by linarith
  have hT'_neg_lt : -T' < T' := by linarith
  let Q (z : ℂ) : ℂ := (z - β) + (c : ℂ) * (z - β) ^ 2
  have hQ_re (z : ℂ) : (Q z).re = (z.re - β) + c * ((z.re - β) ^ 2 - z.im ^ 2) := by
    have hsq : ((z - (β : ℂ)) ^ 2).re = (z.re - β) ^ 2 - z.im ^ 2 := by simp [sq]
    dsimp only [Q]
    rw [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hsq]
  let Ku (z : ℂ) : ℂ := cexp ((u : ℂ) * Q z)
  have hKu_diff : Differentiable ℂ Ku := by dsimp [Ku, Q]; fun_prop
  have h_res := rectIntegral_mul_eq_sum_residues hΦ hΦ_res hKu_diff
    hσ₁_pos hσ₁_lt_3 hT'_neg_lt h_bdy S hS_iff
  have h_gauss := gaussian_laplace_identity (β := β) hE hE_growth hΦ_eq hc_pos hu
  let φ (y : ℝ) : ℂ := Φ (3 + y * I) * Ku (3 + y * I)
  have hφ_norm (y : ℝ) : ‖φ y‖ ≤ C * Real.exp (u * ((3 - β) + c * (3 - β) ^ 2 - c * y ^ 2)) := by
    dsimp only [φ, Ku]
    rw [norm_mul, Complex.norm_exp]
    have hre : ((u : ℂ) * Q (3 + (y : ℂ) * I)).re = u * ((3 - β) + c * (3 - β) ^ 2 - c * y ^ 2) := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hQ_re]
      simp only [Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.im_ofNat,
        Complex.mul_im]
      ring
    rw [hre]
    exact mul_le_mul_of_nonneg_right (h_bound3 y) (Real.exp_pos _).le
  have hφ_int : Integrable φ volume := by
    have h_dom : Integrable (fun y : ℝ ↦ C * Real.exp (u * ((3 - β) + c * (3 - β) ^ 2 - c * y ^ 2)))
        volume := by
      have h1 : Integrable (fun y : ℝ ↦ Real.exp (-(u * c) * y ^ 2)) volume :=
        integrable_exp_neg_mul_sq (by positivity)
      convert h1.const_mul (C * Real.exp (u * ((3 - β) + c * (3 - β) ^ 2))) using 1
      ext y; rw [mul_assoc C, ← Real.exp_add]; congr 2; ring
    have hφ_cont : Continuous φ := by
      have hΦ3_cont : Continuous (fun y : ℝ ↦ Φ (3 + (y : ℂ) * I)) :=
        continuous_iff_continuousAt.2 fun y ↦
          ContinuousAt.comp (f := fun t : ℝ ↦ (3 : ℂ) + (t : ℂ) * I) (g := Φ)
            (h_an_gt2 (3 + (y : ℂ) * I) (by simp; norm_num)).continuousAt
            (by fun_prop : Continuous (fun t : ℝ ↦ (3 : ℂ) + (t : ℂ) * I)).continuousAt
      exact hΦ3_cont.mul (hKu_diff.continuous.comp (by fun_prop))
    exact h_dom.mono' hφ_cont.aestronglyMeasurable (Filter.Eventually.of_forall hφ_norm)
  have h_split_tail :
      (∫ y : ℝ, φ y) = (∫ y in (-T')..T', φ y) + ∫ y in (Set.Ioc (-T') T')ᶜ, φ y := by
    rw [intervalIntegral.integral_of_le hT'_neg_lt.le,
      ← MeasureTheory.integral_add_compl measurableSet_Ioc hφ_int]
  have h_diff_C :
      (1 / (2 * Real.pi : ℂ)) * (∫ y : ℝ, φ y) - (∑ ρ ∈ S, r ρ * Ku ρ) =
        (1 / (2 * Real.pi * I)) *
          (-(∫ x in σ₁..3, Φ (x + (-T') * I) * Ku (x + (-T') * I)) +
            (∫ x in σ₁..3, Φ (x + T' * I) * Ku (x + T' * I)) +
            I * (∫ y in (-T')..T', Φ (σ₁ + y * I) * Ku (σ₁ + y * I)) +
            I * (∫ y in (Set.Ioc (-T') T')ᶜ, φ y)) := by
    have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
    have hI_ne : (I : ℂ) ≠ 0 := Complex.I_ne_zero
    unfold rectIntegral at h_res
    simp only [Complex.ofReal_neg, Complex.ofReal_ofNat] at h_res
    rw [h_split_tail]
    apply mul_left_cancel₀ (mul_ne_zero hpi_ne hI_ne)
    have h_res' :
        I * (∫ y in (-T')..T', φ y) =
          2 * Real.pi * I * (∑ ρ ∈ S, r ρ * Ku ρ) -
            (∫ x in σ₁..3, Φ (x + (-T') * I) * Ku (x + (-T') * I)) +
            (∫ x in σ₁..3, Φ (x + T' * I) * Ku (x + T' * I)) +
            I * (∫ y in (-T')..T', Φ (σ₁ + y * I) * Ku (σ₁ + y * I)) := by
      dsimp only [φ]; linear_combination h_res
    calc (2 * Real.pi : ℂ) * I * ((1 / (2 * Real.pi : ℂ)) *
            ((∫ y in (-T')..T', φ y) + ∫ y in (Set.Ioc (-T') T')ᶜ, φ y) -
            ∑ ρ ∈ S, r ρ * Ku ρ)
        = I * (∫ y in (-T')..T', φ y) + I * (∫ y in (Set.Ioc (-T') T')ᶜ, φ y) -
            2 * Real.pi * I * (∑ ρ ∈ S, r ρ * Ku ρ) := by field_simp
      _ = -(∫ x in σ₁..3, Φ (x + (-T') * I) * Ku (x + (-T') * I)) +
            (∫ x in σ₁..3, Φ (x + T' * I) * Ku (x + T' * I)) +
            I * (∫ y in (-T')..T', Φ (σ₁ + y * I) * Ku (σ₁ + y * I)) +
            I * (∫ y in (Set.Ioc (-T') T')ᶜ, φ y) := by linear_combination h_res'
      _ = (2 * Real.pi : ℂ) * I * ((1 / (2 * Real.pi * I)) *
            (-(∫ x in σ₁..3, Φ (x + (-T') * I) * Ku (x + (-T') * I)) +
              (∫ x in σ₁..3, Φ (x + T' * I) * Ku (x + T' * I)) +
              I * (∫ y in (-T')..T', Φ (σ₁ + y * I) * Ku (σ₁ + y * I)) +
              I * (∫ y in (Set.Ioc (-T') T')ᶜ, φ y))) := by field_simp
  have h_bot_norm : ‖∫ x in σ₁..3, Φ (x + (-T') * I) * Ku (x + (-T') * I)‖ ≤ M_e * (3 - σ₁) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M_e) fun x hx ↦ ?_).trans_eq ?_
    · rw [Set.uIoc_of_le hσ₁_lt_3.le] at hx
      have hx' : x ∈ Set.uIcc σ₁ 3 := by rw [Set.uIcc_of_le hσ₁_lt_3.le]; exact ⟨hx.1.le, hx.2⟩
      rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      have hq : (Q (x + (-T') * I)).re ≤ 0 :=
        (hQ_horiz x hx' (-T') (by simp [abs_of_pos hT'_pos])).trans (by norm_num)
      calc ‖Φ (x + (-T') * I)‖ * Real.exp (u * (Q (x + (-T') * I)).re)
          ≤ M_e * 1 := mul_le_mul (hMe_bot x hx') (Real.exp_le_one_iff.2 (by nlinarith))
            (Real.exp_pos _).le hMe_nn
        _ = M_e := mul_one M_e
    · rw [abs_of_pos (sub_pos.2 hσ₁_lt_3)]
  have h_top_norm : ‖∫ x in σ₁..3, Φ (x + T' * I) * Ku (x + T' * I)‖ ≤ M_e * (3 - σ₁) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M_e) fun x hx ↦ ?_).trans_eq ?_
    · rw [Set.uIoc_of_le hσ₁_lt_3.le] at hx
      have hx' : x ∈ Set.uIcc σ₁ 3 := by rw [Set.uIcc_of_le hσ₁_lt_3.le]; exact ⟨hx.1.le, hx.2⟩
      rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      have hq : (Q (x + T' * I)).re ≤ 0 :=
        (hQ_horiz x hx' T' (by simp [abs_of_pos hT'_pos])).trans (by norm_num)
      calc ‖Φ (x + T' * I)‖ * Real.exp (u * (Q (x + T' * I)).re)
          ≤ M_e * 1 := mul_le_mul (hMe_top x hx') (Real.exp_le_one_iff.2 (by nlinarith))
            (Real.exp_pos _).le hMe_nn
        _ = M_e := mul_one M_e
    · rw [abs_of_pos (sub_pos.2 hσ₁_lt_3)]
  have h_left_norm : ‖∫ y in (-T')..T', Φ (σ₁ + y * I) * Ku (σ₁ + y * I)‖ ≤ M_e * (2 * T') := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M_e) fun y hy ↦ ?_).trans_eq ?_
    · rw [Set.uIoc_of_le hT'_neg_lt.le] at hy
      have hy' : y ∈ Set.uIcc (-T') T' := by rw [Set.uIcc_of_le hT'_neg_lt.le]; exact ⟨hy.1.le, hy.2⟩
      rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      calc ‖Φ (σ₁ + y * I)‖ * Real.exp (u * (Q (σ₁ + y * I)).re)
          ≤ M_e * 1 := mul_le_mul (hMe_left y hy') (Real.exp_le_one_iff.2 (by nlinarith [hQ_left y]))
            (Real.exp_pos _).le hMe_nn
        _ = M_e := mul_one M_e
    · rw [show T' - (-T') = 2 * T' by ring, abs_of_pos (by linarith)]
  have h_tail_norm : ‖∫ y in (Set.Ioc (-T') T')ᶜ, φ y‖ ≤ 2 * C * Real.sqrt (Real.pi / c) := by
    have h_base := hQ_horiz 3 Set.right_mem_uIcc T' (abs_of_pos hT'_pos)
    have h_base' : (3 - β) + c * (3 - β) ^ 2 - c * T' ^ 2 ≤ -1 := by
      have hre := hQ_re ((3 : ℂ) + (T' : ℂ) * I)
      dsimp only [Q] at hre
      simp only [Complex.ofReal_ofNat] at h_base
      rw [hre] at h_base
      have h1 : ((3 : ℂ) + (T' : ℂ) * I).re = 3 := by simp
      have h2 : ((3 : ℂ) + (T' : ℂ) * I).im = T' := by simp
      rw [h1, h2] at h_base
      linarith
    have h_compl_eq : (Set.Ioc (-T') T')ᶜ = Set.Iic (-T') ∪ Set.Ioi T' := Set.compl_Ioc
    have h_disj : Disjoint (Set.Iic (-T')) (Set.Ioi T') :=
      Set.disjoint_left.2 fun y hy1 hy2 ↦ by linarith [Set.mem_Iic.1 hy1, Set.mem_Ioi.1 hy2]
    have h_bound_shift (y s : ℝ) (hy_sq : (y - s) ^ 2 ≤ y ^ 2 - T' ^ 2) :
        ‖φ y‖ ≤ C * Real.exp (-c * (y - s) ^ 2) := by
      refine (hφ_norm y).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC_nn)
      have h1 : (3 - β) + c * (3 - β) ^ 2 - c * y ^ 2 ≤ -c * (y - s) ^ 2 := by
        have : c * (y - s) ^ 2 ≤ c * (y ^ 2 - T' ^ 2) := mul_le_mul_of_nonneg_left hy_sq hc_pos.le
        linarith
      have h2 : -c * (y - s) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (y - s)]
      nlinarith
    have h_int_shift (s : ℝ) : Integrable (fun y : ℝ ↦ C * Real.exp (-c * (y - s) ^ 2)) volume :=
      ((integrable_exp_neg_mul_sq hc_pos).comp_sub_right s).const_mul C
    have h_tot_shift (s : ℝ) : ∫ y : ℝ, C * Real.exp (-c * (y - s) ^ 2) = C * Real.sqrt (Real.pi / c) := by
      rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_sub_right_eq_self (μ := volume) (fun t : ℝ ↦ Real.exp (-c * t ^ 2)) s,
        integral_gaussian]
    have h_left_tail : ∫ y in Set.Iic (-T'), ‖φ y‖ ≤ C * Real.sqrt (Real.pi / c) := by
      calc ∫ y in Set.Iic (-T'), ‖φ y‖
          ≤ ∫ y in Set.Iic (-T'), C * Real.exp (-c * (y - (-T')) ^ 2) :=
            MeasureTheory.setIntegral_mono_on hφ_int.norm.integrableOn
              (h_int_shift (-T')).integrableOn measurableSet_Iic fun y hy ↦
                h_bound_shift y (-T') (by nlinarith [Set.mem_Iic.1 hy])
        _ ≤ ∫ y : ℝ, C * Real.exp (-c * (y - (-T')) ^ 2) :=
            MeasureTheory.setIntegral_le_integral (h_int_shift (-T'))
              (Filter.Eventually.of_forall fun _ ↦ by positivity)
        _ = C * Real.sqrt (Real.pi / c) := h_tot_shift (-T')
    have h_right_tail : ∫ y in Set.Ioi T', ‖φ y‖ ≤ C * Real.sqrt (Real.pi / c) := by
      calc ∫ y in Set.Ioi T', ‖φ y‖
          ≤ ∫ y in Set.Ioi T', C * Real.exp (-c * (y - T') ^ 2) :=
            MeasureTheory.setIntegral_mono_on hφ_int.norm.integrableOn
              (h_int_shift T').integrableOn measurableSet_Ioi fun y hy ↦
                h_bound_shift y T' (by nlinarith [Set.mem_Ioi.1 hy])
        _ ≤ ∫ y : ℝ, C * Real.exp (-c * (y - T') ^ 2) :=
            MeasureTheory.setIntegral_le_integral (h_int_shift T')
              (Filter.Eventually.of_forall fun _ ↦ by positivity)
        _ = C * Real.sqrt (Real.pi / c) := h_tot_shift T'
    calc ‖∫ y in (Set.Ioc (-T') T')ᶜ, φ y‖
        ≤ ∫ y in (Set.Ioc (-T') T')ᶜ, ‖φ y‖ := MeasureTheory.norm_integral_le_integral_norm _
      _ = (∫ y in Set.Iic (-T'), ‖φ y‖) + (∫ y in Set.Ioi T', ‖φ y‖) := by
          rw [h_compl_eq, MeasureTheory.setIntegral_union h_disj measurableSet_Ioi
            hφ_int.norm.integrableOn hφ_int.norm.integrableOn]
      _ ≤ 2 * C * Real.sqrt (Real.pi / c) := by linarith
  have h_norm_diff :
      ‖(1 / (2 * Real.pi : ℂ)) * (∫ y : ℝ, φ y) - (∑ ρ ∈ S, r ρ * Ku ρ)‖ ≤
        (2 * M_e * (3 - σ₁) + M_e * (2 * T') + 2 * C * Real.sqrt (Real.pi / c)) / (2 * Real.pi) := by
    rw [h_diff_C, norm_mul, one_div, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
      ← div_eq_inv_mul]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc ‖-(∫ x in σ₁..3, Φ (x + (-T') * I) * Ku (x + (-T') * I)) +
            (∫ x in σ₁..3, Φ (x + T' * I) * Ku (x + T' * I)) +
            I * (∫ y in (-T')..T', Φ (σ₁ + y * I) * Ku (σ₁ + y * I)) +
            I * (∫ y in (Set.Ioc (-T') T')ᶜ, φ y)‖
        ≤ ‖-(∫ x in σ₁..3, Φ (x + (-T') * I) * Ku (x + (-T') * I))‖ +
            ‖∫ x in σ₁..3, Φ (x + T' * I) * Ku (x + T' * I)‖ +
            ‖I * (∫ y in (-T')..T', Φ (σ₁ + y * I) * Ku (σ₁ + y * I))‖ +
            ‖I * (∫ y in (Set.Ioc (-T') T')ᶜ, φ y)‖ := by
          have h1 := norm_add_le
            (-(∫ x in σ₁..3, Φ (x + (-T') * I) * Ku (x + (-T') * I)) +
              (∫ x in σ₁..3, Φ (x + T' * I) * Ku (x + T' * I)) +
              I * (∫ y in (-T')..T', Φ (σ₁ + y * I) * Ku (σ₁ + y * I)))
            (I * (∫ y in (Set.Ioc (-T') T')ᶜ, φ y))
          have h2 := norm_add_le
            (-(∫ x in σ₁..3, Φ (x + (-T') * I) * Ku (x + (-T') * I)) +
              (∫ x in σ₁..3, Φ (x + T' * I) * Ku (x + T' * I)))
            (I * (∫ y in (-T')..T', Φ (σ₁ + y * I) * Ku (σ₁ + y * I)))
          have h3 := norm_add_le
            (-(∫ x in σ₁..3, Φ (x + (-T') * I) * Ku (x + (-T') * I)))
            (∫ x in σ₁..3, Φ (x + T' * I) * Ku (x + T' * I))
          linarith
      _ ≤ 2 * M_e * (3 - σ₁) + M_e * (2 * T') + 2 * C * Real.sqrt (Real.pi / c) := by
          rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul]
          linarith
  have h_re_diff :
      (((1 / (2 * Real.pi : ℂ)) * (∫ y : ℝ, φ y) - (∑ ρ ∈ S, r ρ * Ku ρ)).re) =
        ((1 / Real.sqrt (4 * Real.pi * c * u)) *
          ∫ v : ℝ in Ioi 0,
            E v * Real.exp ((1 - β) * v) * Real.exp (-((v - u) ^ 2 / (4 * c * u)))) -
        (∑ ρ ∈ S, r ρ * cexp ((u : ℂ) * Q ρ)).re := by
    rw [Complex.sub_re]
    congr 1
    have := congrArg Complex.re h_gauss
    simpa [φ, Ku, Q] using this
  rw [← h_re_diff]
  exact (Complex.abs_re_le_norm _).trans h_norm_diff

/-- **Gaussian / Laplace block-Landau endpoint (`GoldbachResearch` PR `#1401`,
`global-dyadic-consumer-investigation.md` §5, Roadmap §10.10):**
suppose `New.IsPolar E r`, `β > 0`, `0 ≤ (r x).re` for every real `x > β`, and `E v ≤ C' e^{(β-1)v}`
on arbitrarily long blocks `[U, V]` with `U → ∞` and `V / U → ∞` (`∀ M, ∃ U V, M ≤ U ∧ M * U ≤ V`).
Then `r ρ₀ = 0` for every `ρ₀` with `β < ρ₀.re`. -/
theorem New.IsPolar.landau_of_blocks {E : ℝ → ℝ} {r : ℂ → ℂ} (h : New.IsPolar E r)
    {β C' : ℝ} (hβ : 0 < β)
    (hr : ∀ x : ℝ, β < x → 0 ≤ (r x).re)
    (hE_blocks : ∀ M : ℝ, ∃ U V : ℝ, M ≤ U ∧ M * U ≤ V ∧
      ∀ v ∈ Set.Icc U V, E v ≤ C' * Real.exp ((β - 1) * v))
    {ρ₀ : ℂ} (hρ₀ : β < ρ₀.re) :
    r ρ₀ = 0 := by
  by_contra hr₀_ne
  obtain ⟨hE, C, Φ, hΦ, hE_growth, hΦ_eq, hΦ_res⟩ := h
  obtain ⟨h_an_gt2, h_bound3, h_r_conj⟩ := isPolar_properties hE hΦ hE_growth hΦ_eq hΦ_res
  have hC_nn : 0 ≤ C := by
    have h0 := hE_growth 0 le_rfl
    rw [Real.exp_zero, mul_one] at h0
    exact (abs_nonneg _).trans h0
  have h_not_an_of_r_ne {ρ : ℂ} (hρ : 0 < ρ.re) (hne : r ρ ≠ 0) : ¬AnalyticAt ℂ Φ ρ := fun han ↦
    hne (tendsto_nhds_unique (hΦ_res ρ hρ) (New.tendsto_sub_mul_of_continuousAt han.continuousAt))
  have hρ₀_re_le : ρ₀.re ≤ 2 := by
    by_contra hgt
    exact h_not_an_of_r_ne (hβ.trans hρ₀) hr₀_ne (h_an_gt2 ρ₀ (not_le.1 hgt))
  -- Step 1: Choose `c₀`, `T`, finite-avoidance rectangle `R = [σ₁, 3] × [-T', T']`, and `c ∈ (c₀/2, c₀)`.
  let c₀ : ℝ := min (1 / 50) (min (1 / (4 * β)) ((ρ₀.re - β) / (2 * (ρ₀.im ^ 2 + 1))))
  have hc₀_pos : 0 < c₀ := by
    refine lt_min (by norm_num) (lt_min (by positivity) ?_)
    have : 0 < ρ₀.re - β := sub_pos.2 hρ₀
    positivity
  have hc₀_le_50 : c₀ ≤ 1 / 50 := min_le_left _ _
  have hc₀_le_β : c₀ ≤ 1 / (4 * β) := (min_le_right _ _).trans (min_le_left _ _)
  have hc₀_le_ρ : c₀ ≤ (ρ₀.re - β) / (2 * (ρ₀.im ^ 2 + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  let T : ℝ := max (|ρ₀.im| + 1)
    (Real.sqrt ((|3 - β| + c₀ * (3 - β) ^ 2 + 2) / (c₀ / 2)) + 1)
  have hT_pos : 0 < T := lt_of_lt_of_le (by positivity : 0 < |ρ₀.im| + 1) (le_max_left _ _)
  let K_box : Set ℂ := Set.Icc (β / 2) 3 ×ℂ Set.Icc (-(2 * T)) (2 * T)
  have hS_box_fin : (K_box ∩ {z : ℂ | ¬AnalyticAt ℂ Φ z}).Finite :=
    finite_nonAnalytic_of_isCompact hΦ (isCompact_Icc.reProdIm isCompact_Icc)
  let S_box : Finset ℂ := hS_box_fin.toFinset
  have hS_box_mem (z : ℂ) : z ∈ S_box ↔ z ∈ K_box ∧ ¬AnalyticAt ℂ Φ z := by simp [S_box]
  obtain ⟨σ₁, hσ₁_ioo, hσ₁_not⟩ :=
    exists_mem_Ioo_notMem_finset (show β / 2 < β by linarith) (S_box.image Complex.re)
  obtain ⟨T', hT'_ioo, hT'_not⟩ :=
    exists_mem_Ioo_notMem_finset (show T < 2 * T by linarith)
      (S_box.image (fun z : ℂ ↦ |z.im|))
  have hσ₁_pos : 0 < σ₁ := by linarith [hσ₁_ioo.1]
  have hσ₁_lt_β : σ₁ < β := hσ₁_ioo.2
  have hσ₁_lt_3 : σ₁ < 3 := by linarith [hρ₀_re_le, hρ₀, hσ₁_lt_β]
  have hT'_pos : 0 < T' := hT_pos.trans hT'_ioo.1
  have hT'_neg_lt : -T' < T' := by linarith
  let R_set : Set ℂ := Set.uIcc σ₁ 3 ×ℂ Set.uIcc (-T') T'
  have hR_sub_K : R_set ⊆ K_box := fun z ⟨hre, him⟩ ↦ by
    rw [Set.uIcc_of_le hσ₁_lt_3.le] at hre
    rw [Set.uIcc_of_le hT'_neg_lt.le] at him
    exact ⟨⟨by linarith [hσ₁_ioo.1, hre.1], hre.2⟩,
      ⟨by linarith [hT'_ioo.2, him.1], by linarith [hT'_ioo.2, him.2]⟩⟩
  have h_bdy : ∀ z ∈ R_set,
      (z.re = σ₁ ∨ z.re = 3 ∨ z.im = -T' ∨ z.im = T') → AnalyticAt ℂ Φ z := by
    intro z hzR hcase
    by_contra hnot
    have hzS : z ∈ S_box := (hS_box_mem z).2 ⟨hR_sub_K hzR, hnot⟩
    rcases hcase with hre1 | hre3 | him1 | him2
    · exact hσ₁_not (Finset.mem_image.2 ⟨z, hzS, hre1⟩)
    · exact hnot (h_an_gt2 z (by linarith))
    · exact hT'_not (Finset.mem_image.2 ⟨z, hzS, by rw [him1, abs_neg, abs_of_pos hT'_pos]⟩)
    · exact hT'_not (Finset.mem_image.2 ⟨z, hzS, by rw [him2, abs_of_pos hT'_pos]⟩)
  let S : Finset ℂ := S_box.filter (fun z ↦ z ∈ R_set)
  have hS_iff (z : ℂ) : z ∈ S ↔ z ∈ R_set ∧ ¬AnalyticAt ℂ Φ z := by
    simp only [S, Finset.mem_filter, hS_box_mem]
    exact ⟨fun ⟨⟨_, hn⟩, hr⟩ ↦ ⟨hr, hn⟩, fun ⟨hr, hn⟩ ↦ ⟨⟨hR_sub_K hr, hn⟩, hr⟩⟩
  have hρ₀_R : ρ₀ ∈ R_set := by
    refine ⟨?_, ?_⟩
    · rw [Set.uIcc_of_le hσ₁_lt_3.le]; exact ⟨by linarith, by linarith⟩
    · rw [Set.uIcc_of_le hT'_neg_lt.le]
      have h1 : |ρ₀.im| ≤ T' := by
        have hT1 : |ρ₀.im| + 1 ≤ T := le_max_left _ _
        linarith [hT'_ioo.1]
      exact abs_le.1 h1
  have hρ₀_S : ρ₀ ∈ S := (hS_iff ρ₀).2 ⟨hρ₀_R, h_not_an_of_r_ne (hβ.trans hρ₀) hr₀_ne⟩
  let badC : Finset ℝ := (S ×ˢ S).image fun p ↦
    -(p.1.re - p.2.re) /
      (((p.1.re - β) ^ 2 - p.1.im ^ 2) - ((p.2.re - β) ^ 2 - p.2.im ^ 2))
  obtain ⟨c, hc_ioo, hc_not⟩ :=
    exists_mem_Ioo_notMem_finset (show c₀ / 2 < c₀ by linarith) badC
  have hc_pos : 0 < c := by linarith [hc_ioo.1]
  have hc_lt_48 : c < 1 / 48 := by linarith [hc_ioo.2, hc₀_le_50]
  have hc_β_lt : c * β < 1 / 4 := by
    have : c * β < c₀ * β := mul_lt_mul_of_pos_right hc_ioo.2 hβ
    have h2 : c₀ * β ≤ 1 / 4 := by
      calc c₀ * β ≤ (1 / (4 * β)) * β := mul_le_mul_of_nonneg_right hc₀_le_β hβ.le
        _ = 1 / 4 := by field_simp [hβ.ne']
    linarith
  let Q (z : ℂ) : ℂ := (z - β) + (c : ℂ) * (z - β) ^ 2
  have hQ_re (z : ℂ) : (Q z).re = (z.re - β) + c * ((z.re - β) ^ 2 - z.im ^ 2) := by
    have hsq : ((z - (β : ℂ)) ^ 2).re = (z.re - β) ^ 2 - z.im ^ 2 := by simp [sq]
    dsimp only [Q]
    rw [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hsq]
  have hQ_im (z : ℂ) : (Q z).im = z.im * (1 + 2 * c * (z.re - β)) := by
    have hsq : ((z - (β : ℂ)) ^ 2).im = 2 * (z.re - β) * z.im := by simp [sq]; ring
    dsimp only [Q]
    rw [Complex.add_im, Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hsq]
    ring
  have hQ_conj (z : ℂ) : Q (star z) = star (Q z) := by
    dsimp only [Q]; simp [star_sub, star_add, star_mul', star_pow]
  have hQ_ρ₀_pos : 0 < (Q ρ₀).re := by
    rw [hQ_re]
    have h1 : c * ρ₀.im ^ 2 < (ρ₀.re - β) / 2 := by
      have h2 : c * (ρ₀.im ^ 2 + 1) < (ρ₀.re - β) / 2 := by
        calc c * (ρ₀.im ^ 2 + 1) < c₀ * (ρ₀.im ^ 2 + 1) :=
              mul_lt_mul_of_pos_right hc_ioo.2 (by positivity)
          _ ≤ ((ρ₀.re - β) / (2 * (ρ₀.im ^ 2 + 1))) * (ρ₀.im ^ 2 + 1) :=
              mul_le_mul_of_nonneg_right hc₀_le_ρ (by positivity)
          _ = (ρ₀.re - β) / 2 := by field_simp
      nlinarith
    nlinarith [sq_nonneg (ρ₀.re - β)]
  have hQ_unique (ρ₁ ρ₂ : ℂ) (h₁ : ρ₁ ∈ S) (h₂ : ρ₂ ∈ S) (heq : (Q ρ₁).re = (Q ρ₂).re) :
      ρ₁ = ρ₂ ∨ ρ₁ = star ρ₂ := by
    rw [hQ_re, hQ_re] at heq
    set A : ℝ := ρ₁.re - ρ₂.re
    set D : ℝ := ((ρ₁.re - β) ^ 2 - ρ₁.im ^ 2) - ((ρ₂.re - β) ^ 2 - ρ₂.im ^ 2)
    have hlin : A + c * D = 0 := by dsimp [A, D]; linarith
    by_cases hD : D = 0
    · have hA : A = 0 := by rw [hD, mul_zero, add_zero] at hlin; exact hlin
      have hre : ρ₁.re = ρ₂.re := sub_eq_zero.1 hA
      have him_sq : ρ₁.im ^ 2 = ρ₂.im ^ 2 := by dsimp [D] at hD; rw [hre] at hD; linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 him_sq with him | him
      · exact Or.inl (Complex.ext hre him)
      · exact Or.inr (Complex.ext (by simpa using hre) (by simpa using him))
    · exfalso
      have hc_eq : c = -A / D := by rw [eq_div_iff hD]; linarith
      exact hc_not (Finset.mem_image.2 ⟨(ρ₁, ρ₂), Finset.mem_product.2 ⟨h₁, h₂⟩, hc_eq.symm⟩)
  have hQ_horiz (x : ℝ) (hx : x ∈ Set.uIcc σ₁ 3) (s : ℝ) (hs : |s| = T') :
      (Q (x + s * I)).re ≤ -1 := by
    rw [Set.uIcc_of_le hσ₁_lt_3.le] at hx
    rw [hQ_re]
    have hre : ((x : ℂ) + (s : ℂ) * I).re = x := by simp
    have him : ((x : ℂ) + (s : ℂ) * I).im = s := by simp
    rw [hre, him, ← sq_abs s, hs]
    have hT_sq : (|3 - β| + c₀ * (3 - β) ^ 2 + 2) / (c₀ / 2) ≤ T' ^ 2 := by
      have h1 : Real.sqrt ((|3 - β| + c₀ * (3 - β) ^ 2 + 2) / (c₀ / 2)) ≤ T' := by
        have hT2 : Real.sqrt ((|3 - β| + c₀ * (3 - β) ^ 2 + 2) / (c₀ / 2)) + 1 ≤ T := le_max_right _ _
        linarith [hT'_ioo.1]
      have h2 := Real.sq_sqrt (show 0 ≤ (|3 - β| + c₀ * (3 - β) ^ 2 + 2) / (c₀ / 2) by positivity)
      nlinarith [Real.sqrt_nonneg ((|3 - β| + c₀ * (3 - β) ^ 2 + 2) / (c₀ / 2))]
    have hcT : |3 - β| + c₀ * (3 - β) ^ 2 + 2 ≤ c * T' ^ 2 := by
      have h1 : |3 - β| + c₀ * (3 - β) ^ 2 + 2 ≤ T' ^ 2 * (c₀ / 2) :=
        (div_le_iff₀ (by positivity)).1 hT_sq
      nlinarith [hc_ioo.1, sq_nonneg T']
    have hx_le : x - β ≤ |3 - β| := (by linarith [hx.2] : x - β ≤ 3 - β).trans (le_abs_self _)
    have hx_sq : (x - β) ^ 2 ≤ (3 - β) ^ 2 := by
      have hβ_le2 : β ≤ 2 := by linarith [hρ₀, hρ₀_re_le]
      have hlo : -(3 - β) ≤ x - β := by linarith [hx.1, hσ₁_ioo.1, hβ_le2]
      have hhi : x - β ≤ 3 - β := by linarith [hx.2]
      nlinarith
    nlinarith [hc_ioo.2, sq_nonneg (3 - β)]
  have hQ_left (y : ℝ) : (Q (σ₁ + y * I)).re ≤ 0 := by
    rw [hQ_re]
    have hre : ((σ₁ : ℂ) + (y : ℂ) * I).re = σ₁ := by simp
    have him : ((σ₁ : ℂ) + (y : ℂ) * I).im = y := by simp
    rw [hre, him]
    have h1 : c * (β - σ₁) ≤ 1 / 4 := by
      have : β - σ₁ ≤ β := by linarith
      nlinarith [hc_β_lt]
    have h2 : (σ₁ - β) + c * (σ₁ - β) ^ 2 = -(β - σ₁) * (1 - c * (β - σ₁)) := by ring
    nlinarith [sq_nonneg y]
  have hΦ_edge_bound : ∃ M_e : ℝ, 0 ≤ M_e ∧
      (∀ x ∈ Set.uIcc σ₁ 3, ‖Φ (x + (-T') * I)‖ ≤ M_e) ∧
      (∀ x ∈ Set.uIcc σ₁ 3, ‖Φ (x + T' * I)‖ ≤ M_e) ∧
      (∀ y ∈ Set.uIcc (-T') T', ‖Φ (σ₁ + y * I)‖ ≤ M_e) := by
    have h_bdd_seg {a₁ b₁ : ℝ} {γ : ℝ → ℂ} (hγ : Continuous γ)
        (han : ∀ t ∈ Set.uIcc a₁ b₁, AnalyticAt ℂ Φ (γ t)) :
        ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.uIcc a₁ b₁, ‖Φ (γ t)‖ ≤ M := by
      have hcont : ContinuousOn (fun t ↦ ‖Φ (γ t)‖) (Set.uIcc a₁ b₁) := fun t ht ↦
        ((han t ht).continuousAt.comp_continuousWithinAt hγ.continuousWithinAt).norm
      obtain ⟨M, hM⟩ := (isCompact_uIcc.image_of_continuousOn hcont).bddAbove
      exact ⟨max M 0, le_max_right _ _, fun t ht ↦ (hM ⟨t, ht, rfl⟩).trans (le_max_left _ _)⟩
    obtain ⟨M₁, hM₁_nn, hM₁⟩ := h_bdd_seg (a₁ := σ₁) (b₁ := 3)
      (γ := fun x : ℝ ↦ (x : ℂ) + ((-T' : ℝ) : ℂ) * I) (by fun_prop)
      (fun x hx ↦ h_bdy _ ⟨by simpa using hx, by simp⟩ (Or.inr (Or.inr (Or.inl (by simp)))))
    obtain ⟨M₂, hM₂_nn, hM₂⟩ := h_bdd_seg (a₁ := σ₁) (b₁ := 3)
      (γ := fun x : ℝ ↦ (x : ℂ) + (T' : ℂ) * I) (by fun_prop)
      (fun x hx ↦ h_bdy _ ⟨by simpa using hx, by simp⟩ (Or.inr (Or.inr (Or.inr (by simp)))))
    obtain ⟨M₃, hM₃_nn, hM₃⟩ := h_bdd_seg (a₁ := -T') (b₁ := T')
      (γ := fun y : ℝ ↦ (σ₁ : ℂ) + (y : ℂ) * I) (by fun_prop)
      (fun y hy ↦ h_bdy _ ⟨by simp, by simpa using hy⟩ (Or.inl (by simp)))
    exact ⟨max M₁ (max M₂ M₃), hM₁_nn.trans (le_max_left _ _),
      fun x hx ↦ (hM₁ x hx).trans (le_max_left _ _),
      fun x hx ↦ (hM₂ x hx).trans ((le_max_left _ _).trans (le_max_right _ _)),
      fun y hy ↦ (hM₃ y hy).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  obtain ⟨M_e, hMe_nn, hMe_bot, hMe_top, hMe_left⟩ := hΦ_edge_bound
  let B_err : ℝ := (2 * M_e * (3 - σ₁) + M_e * (2 * T') + 2 * C * Real.sqrt (Real.pi / c)) / (2 * Real.pi)
  have h_contour_err (u : ℝ) (hu1 : 1 ≤ u) :
      |((1 / Real.sqrt (4 * Real.pi * c * u)) *
          ∫ v : ℝ in Ioi 0,
            E v * Real.exp ((1 - β) * v) * Real.exp (-((v - u) ^ 2 / (4 * c * u)))) -
        (∑ ρ ∈ S, r ρ * cexp ((u : ℂ) * Q ρ)).re| ≤ B_err :=
    gaussian_contour_err_le hE hΦ hE_growth hΦ_eq hΦ_res h_an_gt2 h_bound3 hC_nn hc_pos
      hσ₁_pos hσ₁_lt_3 hT'_pos h_bdy S hS_iff hQ_horiz hQ_left hMe_nn hMe_bot hMe_top hMe_left hu1
  -- Step 3: Dominant pole analysis on `S_nz = {ρ ∈ S | r ρ ≠ 0}`.
  let S_nz : Finset ℂ := S.filter (fun ρ ↦ r ρ ≠ 0)
  have hρ₀_nz : ρ₀ ∈ S_nz := Finset.mem_filter.2 ⟨hρ₀_S, hr₀_ne⟩
  have hS_nz_ne : S_nz.Nonempty := ⟨ρ₀, hρ₀_nz⟩
  let lam : ℝ := S_nz.sup' hS_nz_ne (fun ρ ↦ (Q ρ).re)
  have hlam_pos : 0 < lam := hQ_ρ₀_pos.trans_le (Finset.le_sup' (fun ρ ↦ (Q ρ).re) hρ₀_nz)
  let S_max : Finset ℂ := S_nz.filter (fun ρ ↦ (Q ρ).re = lam)
  let S_rest : Finset ℂ := S_nz.filter (fun ρ ↦ (Q ρ).re < lam)
  obtain ⟨ρ₁, hρ₁_nz, hρ₁_lam⟩ := Finset.exists_mem_eq_sup' hS_nz_ne (fun ρ ↦ (Q ρ).re)
  have hρ₁_S : ρ₁ ∈ S := (Finset.mem_filter.1 hρ₁_nz).1
  have hρ₁_rne : r ρ₁ ≠ 0 := (Finset.mem_filter.1 hρ₁_nz).2
  have hρ₁_re_ge : σ₁ ≤ ρ₁.re := by
    have h1 := ((hS_iff ρ₁).1 hρ₁_S).1.1
    rw [Set.uIcc_of_le hσ₁_lt_3.le] at h1; exact h1.1
  -- Split `∑_{ρ ∈ S} = ∑_{ρ ∈ S_max} + ∑_{ρ ∈ S_rest}`.
  have h_sum_split (u : ℝ) :
      (∑ ρ ∈ S, r ρ * cexp ((u : ℂ) * Q ρ)) =
        (∑ ρ ∈ S_max, r ρ * cexp ((u : ℂ) * Q ρ)) +
        (∑ ρ ∈ S_rest, r ρ * cexp ((u : ℂ) * Q ρ)) := by
    have h_nz_eq : ∑ ρ ∈ S, r ρ * cexp ((u : ℂ) * Q ρ) =
        ∑ ρ ∈ S_nz, r ρ * cexp ((u : ℂ) * Q ρ) := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun ρ ↦ r ρ ≠ 0)]
      have h0 : ∑ ρ ∈ S.filter (fun ρ ↦ ¬r ρ ≠ 0), r ρ * cexp ((u : ℂ) * Q ρ) = 0 :=
        Finset.sum_eq_zero fun ρ hρ ↦ by
          have : r ρ = 0 := not_not.1 (Finset.mem_filter.1 hρ).2
          simp [this]
      rw [h0, add_zero]
    rw [h_nz_eq, ← Finset.sum_filter_add_sum_filter_not S_nz (fun ρ ↦ (Q ρ).re = lam)]
    congr 1
    refine Finset.sum_congr (Finset.ext fun ρ ↦ ?_) (fun _ _ ↦ rfl)
    simp only [S_rest, Finset.mem_filter]
    constructor
    · rintro ⟨hρ, hne⟩
      exact ⟨hρ, lt_of_le_of_ne (Finset.le_sup' (fun z ↦ (Q z).re) hρ) hne⟩
    · rintro ⟨hρ, hlt⟩
      exact ⟨hρ, hlt.ne⟩
  -- Spectral gap `η > 0` for `S_rest`.
  have h_rest_bound : ∃ (η C_rest : ℝ), 0 < η ∧ 0 ≤ C_rest ∧
      ∀ u : ℝ, 0 ≤ u →
        ‖∑ ρ ∈ S_rest, r ρ * cexp ((u : ℂ) * Q ρ)‖ ≤ C_rest * Real.exp ((lam - η) * u) := by
    by_cases hne : S_rest.Nonempty
    · let lam₂ : ℝ := S_rest.sup' hne (fun ρ ↦ (Q ρ).re)
      obtain ⟨ρ₂, hρ₂, hlam₂⟩ := Finset.exists_mem_eq_sup' hne (fun ρ ↦ (Q ρ).re)
      have hη_pos : 0 < lam - lam₂ := by
        have hlt : (Q ρ₂).re < lam := (Finset.mem_filter.1 hρ₂).2
        have heq : lam₂ = (Q ρ₂).re := hlam₂
        linarith
      refine ⟨lam - lam₂, ∑ ρ ∈ S_rest, ‖r ρ‖, hη_pos, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _,
        fun u hu ↦ ?_⟩
      calc ‖∑ ρ ∈ S_rest, r ρ * cexp ((u : ℂ) * Q ρ)‖
          ≤ ∑ ρ ∈ S_rest, ‖r ρ * cexp ((u : ℂ) * Q ρ)‖ := norm_sum_le _ _
        _ ≤ ∑ ρ ∈ S_rest, ‖r ρ‖ * Real.exp ((lam - (lam - lam₂)) * u) := by
            refine Finset.sum_le_sum fun ρ hρ ↦ ?_
            rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero, sub_sub_cancel]
            have hle : (Q ρ).re ≤ lam₂ := Finset.le_sup' (fun z ↦ (Q z).re) hρ
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (norm_nonneg _)
        _ = (∑ ρ ∈ S_rest, ‖r ρ‖) * Real.exp ((lam - (lam - lam₂)) * u) := (Finset.sum_mul _ _ _).symm
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
      exact ⟨1, 0, one_pos, le_rfl, fun _ _ ↦ by simp⟩
  obtain ⟨η, C_rest, hη_pos, hCrest_nn, h_rest⟩ := h_rest_bound
  have hρ₁_lam' : (Q ρ₁).re = lam := hρ₁_lam.symm
  -- Lower-bound witness on arbitrarily long intervals `[2 U, V / 2]`:
  have h_lead : ∃ (c_lead L_step : ℝ), 0 < c_lead ∧ 0 < L_step ∧
      ∀ a b : ℝ, a + L_step ≤ b → ∃ u ∈ Set.Icc a b,
        c_lead * Real.exp (lam * u) ≤ (∑ ρ ∈ S_max, r ρ * cexp ((u : ℂ) * Q ρ)).re := by
    by_cases him0 : ρ₁.im = 0
    · -- Case 1: Single real pole `ρ₁ = x₀ > β`, `S_max = {ρ₁}`, `0 < (r ρ₁).re`.
      have hS_max_eq : S_max = {ρ₁} := by
        ext ρ
        simp only [S_max, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hρ_nz, hρ_lam⟩
          rcases hQ_unique ρ ρ₁ (Finset.mem_filter.1 hρ_nz).1 hρ₁_S (hρ_lam.trans hρ₁_lam'.symm)
            with h | h
          · exact h
          · have hstar : star ρ₁ = ρ₁ := Complex.ext (by simp) (by simp [him0])
            exact h.trans hstar
        · rintro rfl; exact ⟨hρ₁_nz, hρ₁_lam'⟩
      have hρ₁_gt_β : β < ρ₁.re := by
        have h1 : 0 < (Q ρ₁).re := hρ₁_lam'.symm ▸ hlam_pos
        rw [hQ_re, him0] at h1
        have h2 : 0 < 1 + c * (ρ₁.re - β) := by
          have : -(β) < ρ₁.re - β := by linarith [hσ₁_pos, hρ₁_re_ge]
          nlinarith [hc_β_lt]
        have h3 : (ρ₁.re - β) * (1 + c * (ρ₁.re - β)) =
            (ρ₁.re - β) + c * ((ρ₁.re - β) ^ 2 - (0 : ℝ) ^ 2) := by ring
        nlinarith
      have hρ₁_real : (ρ₁.re : ℂ) = ρ₁ := Complex.ext rfl (by simp [him0])
      have h_r_im : (r ρ₁).im = 0 := by
        have hstar : star ρ₁ = ρ₁ := Complex.ext (by simp) (by simp [him0])
        have hsym := h_r_conj ρ₁ (hβ.trans hρ₁_gt_β)
        rw [hstar] at hsym
        have := congrArg Complex.im hsym
        simp at this
        linarith
      have h_r_re_pos : 0 < (r ρ₁).re := by
        have h_nn : 0 ≤ (r ρ₁).re := by rw [← hρ₁_real]; exact hr ρ₁.re hρ₁_gt_β
        refine lt_of_le_of_ne h_nn fun h0 ↦ hρ₁_rne (Complex.ext h0.symm h_r_im)
      refine ⟨(r ρ₁).re, 1, h_r_re_pos, one_pos, fun a b hab ↦ ⟨a, ⟨le_rfl, by linarith⟩, ?_⟩⟩
      rw [hS_max_eq, Finset.sum_singleton]
      have hQ_im0 : (Q ρ₁).im = 0 := by rw [hQ_im, him0, zero_mul]
      have hQ_eq_lam : Q ρ₁ = (lam : ℂ) := Complex.ext hρ₁_lam' hQ_im0
      rw [hQ_eq_lam, ← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_comm a lam]
    · -- Case 2: Conjugate pair `{ρ₁', star ρ₁'}` with `ρ₁'.im > 0`, `ω > 0`.
      have hR_star {z : ℂ} (hz : z ∈ R_set) : star z ∈ R_set := by
        obtain ⟨hre, him⟩ := hz
        change (star z).re ∈ Set.uIcc σ₁ 3 ∧ (star z).im ∈ Set.uIcc (-T') T'
        rw [Set.uIcc_of_le hT'_neg_lt.le] at him ⊢
        exact ⟨by simpa using hre, by
          simp only [Complex.star_def, Complex.conj_im]
          exact ⟨by linarith [him.2], by linarith [him.1]⟩⟩
      let ρ' : ℂ := if 0 < ρ₁.im then ρ₁ else star ρ₁
      have hρ'_im : 0 < ρ'.im := by
        dsimp only [ρ']
        split_ifs with h
        · exact h
        · simp; exact lt_of_le_of_ne (not_lt.1 h) him0
      have hρ'_R : ρ' ∈ R_set := by
        dsimp only [ρ']
        split_ifs
        · exact ((hS_iff ρ₁).1 hρ₁_S).1
        · exact hR_star ((hS_iff ρ₁).1 hρ₁_S).1
      have hρ'_re_ge : σ₁ ≤ ρ'.re := by
        have h1 : ρ'.re ∈ Set.uIcc σ₁ 3 := hρ'_R.1
        rw [Set.uIcc_of_le hσ₁_lt_3.le] at h1
        exact h1.1
      have hρ'_re_pos : 0 < ρ'.re := hσ₁_pos.trans_le hρ'_re_ge
      have hρ'_rne : r ρ' ≠ 0 := by
        dsimp only [ρ']
        split_ifs
        · exact hρ₁_rne
        · rw [h_r_conj ρ₁ (hσ₁_pos.trans_le hρ₁_re_ge)]
          exact star_ne_zero.2 hρ₁_rne
      have hρ'_S : ρ' ∈ S := (hS_iff ρ').2 ⟨hρ'_R, h_not_an_of_r_ne hρ'_re_pos hρ'_rne⟩
      have hρ'_nz : ρ' ∈ S_nz := Finset.mem_filter.2 ⟨hρ'_S, hρ'_rne⟩
      have hρ'_lam : (Q ρ').re = lam := by
        dsimp only [ρ']
        split_ifs
        · exact hρ₁_lam'
        · rw [hQ_conj, Complex.star_def, Complex.conj_re]; exact hρ₁_lam'
      have hstar_R : star ρ' ∈ R_set := hR_star hρ'_R
      have hstar_rne : r (star ρ') ≠ 0 := by
        rw [h_r_conj ρ' hρ'_re_pos]; exact star_ne_zero.2 hρ'_rne
      have hstar_S : star ρ' ∈ S :=
        (hS_iff (star ρ')).2 ⟨hstar_R, h_not_an_of_r_ne (by simpa using hρ'_re_pos) hstar_rne⟩
      have hstar_nz : star ρ' ∈ S_nz := Finset.mem_filter.2 ⟨hstar_S, hstar_rne⟩
      have hstar_ne : star ρ' ≠ ρ' := fun h ↦ by
        have := congrArg Complex.im h; simp at this; linarith
      have hS_max_eq : S_max = {ρ', star ρ'} := by
        ext ρ
        simp only [S_max, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hρ_nz, hρ_lam⟩
          exact hQ_unique ρ ρ' (Finset.mem_filter.1 hρ_nz).1 hρ'_S (hρ_lam.trans hρ'_lam.symm)
        · rintro (rfl | rfl)
          · exact ⟨hρ'_nz, hρ'_lam⟩
          · exact ⟨hstar_nz, by rw [hQ_conj, Complex.star_def, Complex.conj_re]; exact hρ'_lam⟩
      let ω : ℝ := (Q ρ').im
      have hω_pos : 0 < ω := by
        dsimp only [ω]
        rw [hQ_im]
        have hfac : 0 < 1 + 2 * c * (ρ'.re - β) := by
          have : -β < ρ'.re - β := by linarith [hσ₁_pos, hρ'_re_ge]
          nlinarith [hc_β_lt]
        exact mul_pos hρ'_im hfac
      let θ : ℝ := Complex.arg (r ρ')
      refine ⟨2 * ‖r ρ'‖, 2 * Real.pi / ω, by positivity [norm_pos_iff.2 hρ'_rne], by positivity,
        fun a b hab ↦ ?_⟩
      let k : ℤ := ⌈(a * ω + θ) / (2 * Real.pi)⌉
      let u : ℝ := (2 * Real.pi * (k : ℝ) - θ) / ω
      have hu_lo : a ≤ u := by
        dsimp only [u]
        rw [le_div_iff₀ hω_pos]
        have hk : (a * ω + θ) / (2 * Real.pi) ≤ (k : ℝ) := Int.le_ceil _
        have h2pi : 0 < 2 * Real.pi := by positivity
        have := (div_le_iff₀ h2pi).1 hk
        linarith
      have hu_hi : u ≤ b := by
        dsimp only [u]
        have hk : (k : ℝ) < (a * ω + θ) / (2 * Real.pi) + 1 := Int.ceil_lt_add_one _
        have h2pi : 0 < 2 * Real.pi := by positivity
        have h1 : 2 * Real.pi * (k : ℝ) - θ < a * ω + 2 * Real.pi := by
          have := (mul_lt_mul_of_pos_left hk h2pi)
          field_simp [h2pi.ne'] at this
          linarith
        have h2 : (2 * Real.pi * (k : ℝ) - θ) / ω < a + 2 * Real.pi / ω := by
          rw [div_lt_iff₀ hω_pos]
          have : (a + 2 * Real.pi / ω) * ω = a * ω + 2 * Real.pi := by field_simp [hω_pos.ne']
          linarith
        linarith
      refine ⟨u, ⟨hu_lo, hu_hi⟩, ?_⟩
      rw [hS_max_eq, Finset.sum_pair hstar_ne.symm, h_r_conj ρ' hρ'_re_pos, hQ_conj]
      have h_pair_eq :
          (r ρ' * cexp ((u : ℂ) * Q ρ') + star (r ρ') * cexp ((u : ℂ) * star (Q ρ'))).re =
            2 * (r ρ' * cexp ((u : ℂ) * Q ρ')).re := by
        have hstar_term : star (r ρ') * cexp ((u : ℂ) * star (Q ρ')) =
            star (r ρ' * cexp ((u : ℂ) * Q ρ')) := by
          rw [star_mul', Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]
        rw [hstar_term, Complex.add_re, Complex.star_def, Complex.conj_re]
        ring
      rw [h_pair_eq]
      have h_polar : r ρ' = (‖r ρ'‖ : ℂ) * cexp ((θ : ℂ) * I) :=
        (Complex.norm_mul_exp_arg_mul_I (r ρ')).symm
      have hQ_decomp : (u : ℂ) * Q ρ' = ((lam * u : ℝ) : ℂ) + ((ω * u : ℝ) : ℂ) * I := by
        apply Complex.ext
        · simp [hρ'_lam]; ring
        · simp [ω]; ring
      have h_prod : r ρ' * cexp ((u : ℂ) * Q ρ') =
          ((‖r ρ'‖ * Real.exp (lam * u) : ℝ) : ℂ) * cexp (((θ + ω * u : ℝ) : ℂ) * I) := by
        calc r ρ' * cexp ((u : ℂ) * Q ρ')
            = ((‖r ρ'‖ : ℂ) * cexp ((θ : ℂ) * I)) *
                ((Real.exp (lam * u) : ℂ) * cexp (((ω * u : ℝ) : ℂ) * I)) := by
              rw [← h_polar, hQ_decomp, Complex.exp_add, ← Complex.ofReal_exp]
          _ = ((‖r ρ'‖ : ℂ) * (Real.exp (lam * u) : ℂ)) *
              (cexp ((θ : ℂ) * I) * cexp (((ω * u : ℝ) : ℂ) * I)) := by ring
          _ = ((‖r ρ'‖ * Real.exp (lam * u) : ℝ) : ℂ) * cexp (((θ + ω * u : ℝ) : ℂ) * I) := by
              rw [← Complex.exp_add, ← Complex.ofReal_mul]
              congr 1
              exact congrArg cexp (by push_cast; ring)
      rw [h_prod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
      have h_ang : θ + ω * u = (k : ℝ) * (2 * Real.pi) := by
        dsimp only [u]; field_simp [hω_pos.ne']; ring
      rw [h_ang, Real.cos_int_mul_two_pi, mul_one]
      ring_nf; rfl
  -- Step 4: Contradict the uniform upper bound on a sufficiently large block `[U, V]`.
  obtain ⟨c_lead, L_step, hclead_pos, hLstep_pos, h_lead_pt⟩ := h_lead
  let B_top : ℝ := max C' 0 + 2 * C / Real.sqrt (4 * Real.pi * c)
  have h_ev_contra : ∀ᶠ u : ℝ in atTop,
      B_top + B_err < c_lead * Real.exp (lam * u) - C_rest * Real.exp ((lam - η) * u) := by
    have h1 : ∀ᶠ u : ℝ in atTop, C_rest * Real.exp (-η * u) ≤ c_lead / 2 := by
      have h_lim : Tendsto (fun u : ℝ ↦ C_rest * Real.exp (-η * u)) atTop (𝓝 0) := by
        have h_neg : Tendsto (fun u : ℝ ↦ -η * u) atTop atBot :=
          (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hη_pos)).congr
            (fun u ↦ by simp [neg_mul])
        simpa using (Real.tendsto_exp_atBot.comp h_neg).const_mul C_rest
      exact h_lim.eventually (ge_mem_nhds (half_pos hclead_pos))
    have h2 : ∀ᶠ u : ℝ in atTop, B_top + B_err < (c_lead / 2) * Real.exp (lam * u) := by
      have h_lim : Tendsto (fun u : ℝ ↦ (c_lead / 2) * Real.exp (lam * u)) atTop atTop :=
        (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hlam_pos)).const_mul_atTop
          (by positivity)
      exact h_lim.eventually_gt_atTop (B_top + B_err)
    filter_upwards [h1, h2] with u hu1 hu2
    have h_fac : C_rest * Real.exp ((lam - η) * u) =
        (C_rest * Real.exp (-η * u)) * Real.exp (lam * u) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [h_fac]
    nlinarith [Real.exp_pos (lam * u)]
  obtain ⟨u₀, hu₀⟩ := eventually_atTop.1 h_ev_contra
  let M : ℝ := max (max (max u₀ 1) 4) (4 + 2 * L_step)
  obtain ⟨U, V, hMU, hMUV, hblock⟩ := hE_blocks M
  have hU_ge1 : 1 ≤ U := (le_max_right u₀ 1).trans ((le_max_left _ 4).trans ((le_max_left _ _).trans hMU))
  have hU_ge_u0 : u₀ ≤ U := (le_max_left u₀ 1).trans ((le_max_left _ 4).trans ((le_max_left _ _).trans hMU))
  have hM_ge4 : 4 ≤ M := (le_max_right _ 4).trans (le_max_left _ _)
  have hUV_4 : 4 * U ≤ V := (mul_le_mul_of_nonneg_right hM_ge4 (by linarith)).trans hMUV
  have h_gap : 2 * U + L_step ≤ V / 2 := by
    have hM_gap : 4 + 2 * L_step ≤ M := le_max_right _ _
    have h1 : (4 + 2 * L_step) * U ≤ V :=
      (mul_le_mul_of_nonneg_right hM_gap (by linarith)).trans hMUV
    nlinarith
  obtain ⟨u, ⟨hu_lo, hu_hi⟩, hu_lead⟩ := h_lead_pt (2 * U) (V / 2) h_gap
  have hu_ge1 : 1 ≤ u := by linarith
  have hu_ge_u0 : u₀ ≤ u := by linarith
  have h_upper := gaussian_average_le_const hE hE_growth hβ hc_pos hc_lt_48 hU_ge1 hUV_4 hblock
    hu_lo hu_hi
  have h_err := h_contour_err u hu_ge1
  have h_rest_u := h_rest u (by linarith)
  have h_sum_re :
      c_lead * Real.exp (lam * u) - C_rest * Real.exp ((lam - η) * u) ≤
        (∑ ρ ∈ S, r ρ * cexp ((u : ℂ) * Q ρ)).re := by
    rw [h_sum_split u, Complex.add_re]
    have h_abs_rest : -(C_rest * Real.exp ((lam - η) * u)) ≤
        (∑ ρ ∈ S_rest, r ρ * cexp ((u : ℂ) * Q ρ)).re := by
      have h1 := (Complex.abs_re_le_norm (∑ ρ ∈ S_rest, r ρ * cexp ((u : ℂ) * Q ρ))).trans h_rest_u
      linarith [neg_abs_le (∑ ρ ∈ S_rest, r ρ * cexp ((u : ℂ) * Q ρ)).re]
    linarith
  have h_contra := hu₀ u hu_ge_u0
  have h_err_lo : (∑ ρ ∈ S, r ρ * cexp ((u : ℂ) * Q ρ)).re - B_err ≤
      (1 / Real.sqrt (4 * Real.pi * c * u)) *
        ∫ v : ℝ in Ioi 0,
          E v * Real.exp ((1 - β) * v) * Real.exp (-((v - u) ^ 2 / (4 * c * u))) := by
    linarith [neg_le_of_abs_le h_err]
  dsimp only [B_top] at h_contra
  linarith

/-- **Block propagation lemma (`global-dyadic-consumer-investigation.md` §5, Roadmap §10.10):**
block counterpart of `New.IsPolar.order_eq_of_le_real` using `New.IsPolar.landau_of_blocks`. -/
theorem New.IsPolar.order_eq_of_le_real_of_blocks {u : ℝ → ℝ} {r : ℂ → ℂ} (h_polar : New.IsPolar u r)
    {h β : ℝ} (hh : 0 < h) (hβ : 0 < β) {n t : ℂ → ℕ}
    (hr_one : r 1 = 0)
    (hr : ∀ s : ℂ, β < s.re → s ≠ 1 → r s = ((n s : ℂ) - t s) / h / (s * (1 - s)))
    (h_ge_one : ∀ x : ℝ, 1 ≤ x → n x = 0 ∧ t x = 0)
    (h_real : ∀ x : ℝ, β < x → x < 1 → t x ≤ n x)
    (h_blocks : ∀ M : ℝ, ∃ U V : ℝ, M ≤ U ∧ M * U ≤ V ∧
      ∀ v ∈ Set.Icc U V, u v ≤ Real.exp ((β - 1) * v))
    {ρ : ℂ} (hρ_ne : ρ ≠ 1) (hρ_re : β < ρ.re) :
    t ρ = n ρ := by
  have h_nonneg (x : ℝ) (hx : β < x) : 0 ≤ (r x).re := by
    rcases lt_trichotomy x 1 with hx_lt | rfl | hx_gt
    · have hx_ne : (x : ℂ) ≠ 1 := by exact_mod_cast hx_lt.ne
      have h_real_eq : r x = ((((n x : ℝ) - t x) / h / (x * (1 - x)) : ℝ) : ℂ) := by
        rw [hr x (by simpa using hx) hx_ne]; push_cast; rfl
      rw [h_real_eq, Complex.ofReal_re]
      have h_num : (0 : ℝ) ≤ (n x : ℝ) - t x := sub_nonneg.2 (Nat.cast_le.2 (h_real x hx hx_lt))
      have h_denom : 0 ≤ x * (1 - x) := mul_nonneg (by linarith) (sub_nonneg.2 hx_lt.le)
      positivity
    · simp [hr_one]
    · have hx_ne : (x : ℂ) ≠ 1 := by exact_mod_cast hx_gt.ne'
      obtain ⟨hn, ht⟩ := h_ge_one x hx_gt.le
      rw [hr x (by simpa using hx) hx_ne, hn, ht]; simp
  have h_landau : r ρ = 0 :=
    h_polar.landau_of_blocks hβ h_nonneg (C' := 1) (by simpa using h_blocks) hρ_re
  have hρ_ne_zero : ρ ≠ 0 := ne_zero_of_re_pos (hβ.trans hρ_re)
  rw [hr ρ hρ_re hρ_ne] at h_landau
  have h_sub_zero : (n ρ : ℂ) - t ρ = 0 := by
    simpa [hρ_ne_zero, sub_ne_zero.2 hρ_ne.symm, hh.ne'] using h_landau
  exact_mod_cast (sub_eq_zero.1 h_sub_zero).symm

end BlockLandau

/-! ## Part 4: Direct block consumer without `ERH.Target2_oddClasses` (`global-dyadic-consumer-investigation.md` §5a) -/

section BlockConsumer

/-- For any `c > 0` and `ε > 0`, eventually for large `x : ℕ` we have
`Real.exp (c * Real.sqrt (Real.log x * Real.log (Real.log x))) ≤ (x : ℝ) ^ ε`. -/
private lemma eventually_exp_sqrt_le_rpow (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop,
      Real.exp (c * Real.sqrt (Real.log x * Real.log (Real.log x))) ≤ (x : ℝ) ^ ε := by
  have h_lim : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero
  have h_u : ∀ᶠ u : ℝ in atTop, c * Real.sqrt (u * Real.log u) ≤ ε * u := by
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      h_lim.eventually (gt_mem_nhds (show 0 < (ε / c) ^ 2 by positivity))] with u hu hdiv
    have hu_pos : 0 < u := zero_lt_one.trans_le hu
    have hlog_lt : Real.log u < (ε / c) ^ 2 * u := (div_lt_iff₀ hu_pos).1 hdiv
    have hsq : u * Real.log u ≤ ((ε / c) * u) ^ 2 := by
      have : u * Real.log u ≤ u * ((ε / c) ^ 2 * u) :=
        mul_le_mul_of_nonneg_left hlog_lt.le hu_pos.le
      linarith [show u * ((ε / c) ^ 2 * u) = ((ε / c) * u) ^ 2 by ring]
    have hrt : Real.sqrt (u * Real.log u) ≤ (ε / c) * u :=
      (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    calc c * Real.sqrt (u * Real.log u) ≤ c * ((ε / c) * u) := by gcongr
      _ = ε * u := by field_simp [hc.ne']
  have h_log_tend : Tendsto (fun x : ℕ ↦ Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, h_log_tend.eventually h_u] with x hx2 hxu
  have hx_pos : (0 : ℝ) < x := Nat.cast_pos.2 (by omega)
  calc Real.exp (c * Real.sqrt (Real.log x * Real.log (Real.log x)))
      ≤ Real.exp (ε * Real.log x) := Real.exp_le_exp.2 hxu
    _ = (x : ℝ) ^ ε := by rw [Real.rpow_def_of_pos hx_pos, mul_comm]

/-- Admissible data existence retaining BOTH the lower bound `(x : ℝ) ^ ε ≤ D.logB` and the upper
bound `D.logB ≤ 2 * (x : ℝ) ^ ε` (from `New.eventually_exists_data`). -/
private lemma eventually_exists_data_scales_both {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : New.Parameters k) (S : P.SourceProfile) {ε : ℝ} (hε : 0 < ε)
    (hε_lt : ε < 1 / 100) :
    ∀ᶠ x : ℕ in atTop, ∃ D : New.Data P,
      D.natX = x ∧ D.x = x ∧
      (x : ℝ) ^ ε ≤ D.logB ∧ D.logB ≤ 2 * (x : ℝ) ^ ε ∧
      (x : ℝ) ^ (1 / 2 : ℝ) ≤ D.m ∧ (x : ℝ) ^ (ε / 12) ≤ D.logX₁ ∧ D.src = S := by
  have h_two : ∀ᶠ x : ℕ in atTop, (2 : ℝ) ≤ (x : ℝ) ^ (ε / 12) :=
    ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  filter_upwards [New.eventually_exists_data P S hε hε_lt, h_two,
      eventually_ge_atTop 1]
    with x ⟨D, hx, _, _, _, _, hx₁_ge, ⟨hb_lo, hb_hi⟩, hsrc⟩ hx_two hx_one
  have hx_ge : (1 : ℝ) ≤ x := mod_cast hx_one
  have hx_eq : D.x = x := by rw [← hx, ← D.exp_logX]
  refine ⟨D, hx, hx_eq, hb_lo, by linarith [one_le_rpow hx_ge hε.le], ?_, ?_, hsrc⟩
  · rw [← hx_eq, New.Data.x, ← Real.exp_mul, mul_one_div]
    exact (Set.mem_Icc.1 D.m_mem).1
  · have h_sq : (x : ℝ) ^ (ε / 6) = (x : ℝ) ^ (ε / 12) * (x : ℝ) ^ (ε / 12) := by
      rw [← Real.rpow_add (by positivity)]; ring_nf
    nlinarith

/-- On each good block, the actual finite-depth odd cocycles over ℤ_ℓ have integral
joint charges. The available logarithmic mass is the block allowance times the number of
columns. Both the charges and their prime support may depend on the scale and host. -/
def ERH.Target2_jointOddCosts_block (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] : Prop :=
  ∀ P : New.Parameters k, ∃ c : ℝ, 0 < c ∧
    ∀ M : ℝ, ∃ U V : ℝ, M ≤ U ∧ M * U ≤ V ∧
      ∀ (x s t : ℕ), U ≤ Real.log x → Real.log x ≤ V →
        ((P.q₁ s * P.d + t + 3 : ℕ) : ℝ) ≤ (x : ℝ) ^ 13 →
        ∃ cost : ℕ → ℕ,
          (∀ T : Finset ℕ, (∀ ℓ ∈ T, ℓ.Prime) →
            ∑ ℓ ∈ T, (cost ℓ : ℝ) * Real.log ℓ ≤
              t * Real.exp (Real.exp (c * Real.sqrt (Real.log x * Real.log (Real.log x))))) ∧
          ∀ (ℓ : ℕ) [New.ThePrime ℓ],
            ∑ e ∈ range t, Module.length ℤ_[ℓ] (New.Selmer.shaOdd ℓ (P.E s) ℤ_[ℓ] e (cost ℓ + 1))
              ≤ cost ℓ

/-- The established block input supplies the joint charges on the very same blocks. -/
theorem ERH.Target2_oddClasses_block.jointOddCosts {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (h : ERH.Target2_oddClasses_block k) :
    ERH.Target2_jointOddCosts_block k := by
  intro P
  obtain ⟨c, hc, blocks⟩ := h P
  refine ⟨c, hc, fun M ↦ ?_⟩
  obtain ⟨U, V, hU, hV, good⟩ := blocks M
  refine ⟨U, V, hU, hV, fun x s t hUx hxV hwin ↦ ?_⟩
  obtain ⟨X, hX, hlog, hbound⟩ := good x s t hUx hxV hwin
  refine ⟨fun ℓ ↦ t * padicValNat ℓ X, fun T hT ↦ ?_, fun ℓ _ ↦ ?_⟩
  · simp only [Nat.cast_mul, mul_assoc, ← mul_sum]
    exact mul_le_mul_of_nonneg_left ((New.Selmer.sum_padicValNat_mul_log_le T hT le_rfl).trans hlog)
      (Nat.cast_nonneg _)
  · obtain ⟨O, hO⟩ := (hbound ℓ).exists
    let ν := t * padicValNat ℓ X + 1
    calc
      _ ≤ ∑ _e ∈ range t, (padicValNat ℓ X : ℕ∞) := by
        refine sum_le_sum fun e he ↦ ENat.toENNReal_le_natCast.mp ?_
        rw [← New.Selmer.normLength_shaOdd_eq_base O]
        exact (New.CoeffRing.normLength_mono (hO e (mem_range.mp he) ν)).trans_eq
          (by simp [New.ellVal_natCast hX])
      _ = _ := by simp [nsmul_eq_mul]

/-- Joint odd-column bounds on the integer scales of each block yield the one-sided
prime remainder bound on trimmed real blocks. -/
theorem New.blocks_primeRemainderRay_le_rpow_of_jointOddCosts {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : New.Parameters k) (S : P.SourceProfile)
    (h_int : P.HasStandardDataIntegrality S)
    (h_odd_block : ERH.Target2_jointOddCosts_block k)
    (C₀ : ℝ)
    (h_star_of_reg : ∀ D : New.Data P, D.src = S → C₀ ≤ D.logX →
      (∃ θ : New.PrimePadicIso → D.MFoldTwist, D.IsRegularFamily θ) →
      D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ M : ℝ, ∃ U V : ℝ, M ≤ U ∧ M * U ≤ V ∧
      ∀ v ∈ Set.Icc U V,
        New.primeRemainderRay k P.quadChar P.q₀ (Real.exp v) ≤ Real.exp ((-1 / 2 + ε) * v) := by
  obtain ⟨c, hc_pos, h_blocks⟩ := h_odd_block P
  obtain ⟨δ, hδ, hδ_lt, hδε⟩ : ∃ δ > (0 : ℝ), δ < 1 / 100 ∧ 7 * δ ≤ ε := by
    refine ⟨min (1 / 200) (ε / 7), by positivity, ?_, ?_⟩
    · linarith [min_le_left (1 / 200) (ε / 7)]
    · linarith [min_le_right (1 / 200) (ε / 7)]
  set C_rem : ℝ := 64 * Module.finrank ℚ k * Module.finrank (New.abelianSubfield k) k *
    P.q₀.totient + 2 * Module.finrank ℚ k + 1
  set D_lip : ℝ := 4 * Real.log 2 * Module.finrank ℚ k - (New.cycloRelDeg k P.q₀ : ℝ)⁻¹
  have hD_lip_nn : 0 ≤ D_lip := by
    have h_inv : (New.cycloRelDeg k P.q₀ : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (mod_cast New.cycloRelDeg_pos k P.q₀)
    have h_deg : (1 : ℝ) ≤ Module.finrank ℚ k := mod_cast Module.finrank_pos (R := ℚ) (M := k)
    have : (2 : ℝ) ≤ 4 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    dsimp only [D_lip]; nlinarith
  set t_exp : ℝ := -1 / 2 + 6 * δ with ht_exp
  have ht_ge : -1 ≤ t_exp := by linarith
  have ht_le : t_exp ≤ 0 := by linarith
  have hη_le (v : New.FinPlace k) : ‖P.quadChar v.asIdeal‖ ≤ 1 :=
    (New.quadRayClassChar_im_eq_zero_and_norm_le_one P.δ_totPos P.four_dvd_one_add_δ v.asIdeal).2
  -- Collect all eventual-in-`x` properties: data existence, PNT at `x₁`, and `exp(c √(log x log log x)) ≤ x^δ`.
  have h_ev_x : ∀ᶠ x : ℕ in atTop,
      1 ≤ x ∧
      Real.exp (c * Real.sqrt (Real.log x * Real.log (Real.log x))) ≤ (x : ℝ) ^ δ ∧
      (∃ D : New.Data P, D.natX = x ∧ D.x = x ∧
        (x : ℝ) ^ δ ≤ D.logB ∧ D.logB ≤ 2 * (x : ℝ) ^ δ ∧
        (x : ℝ) ^ (1 / 2 : ℝ) ≤ D.m ∧ (x : ℝ) ^ (δ / 12) ≤ D.logX₁ ∧ D.src = S) ∧
      (∀ l : ℝ, 66 * Real.log x ≤ l →
        |New.primeRemainderRay k P.quadChar P.q₀ (Real.exp l)| ≤ (x : ℝ) ^ (-2 : ℝ) ∧
        |New.primeRemainderMixed k P.quadChar (Real.exp l)| ≤ (x : ℝ) ^ (-2 : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1, eventually_exp_sqrt_le_rpow c δ hc_pos hδ,
      eventually_exists_data_scales_both P S hδ hδ_lt,
      New.eventually_abs_primeRemainderRay_exp_le P (A := 2) (by norm_num)] with x hx1 h_sq h_data h_pnt
    exact ⟨hx1, h_sq, h_data,
      by simpa only [show (33 : ℝ) * 2 = 66 by norm_num] using h_pnt⟩
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 h_ev_x
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop hδ).eventually_ge_atTop (2 * C_rem + D_lip))
  intro M
  let M' : ℝ := max (max (max M 2) (Real.log ((max (X₀ + 2) 2 : ℕ) : ℝ) + 2))
    (max (Real.log (max Y₀ 2) + 2) (2 * max M 2 + 2))
  obtain ⟨U, V, hMU₀, hMUV₀, h_good⟩ := h_blocks (max M' C₀)
  have hMU : M' ≤ U := (le_max_left M' C₀).trans hMU₀
  have hC₀U : C₀ ≤ U := (le_max_right M' C₀).trans hMU₀
  have hMUV : M' * U ≤ V :=
    (mul_le_mul_of_nonneg_right (le_max_left M' C₀)
      (le_trans (by norm_num) ((le_max_right M 2).trans
        ((le_max_left _ _).trans ((le_max_left _ _).trans hMU))))).trans hMUV₀
  have hU_ge2 : 2 ≤ U := (le_max_right M 2).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hMU))
  have hM'_ge : 2 * max M 2 + 2 ≤ M' := (le_max_right _ _).trans (le_max_right _ _)
  -- Trim `[U, V]` to `[U + 1, V]`: for every `v ∈ [U + 1, V]`, `⌊exp v⌋₊` has `log ⌊exp v⌋₊ ∈ [U, V]`.
  refine ⟨U + 1, V, by linarith [(le_max_left M 2).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hMU))],
    ?_, fun v hv ↦ ?_⟩
  · have hM_le : M ≤ max M 2 := le_max_left M 2
    have hmax_nn : 0 ≤ max M 2 := le_trans (by norm_num) (le_max_right M 2)
    have h1 : M * (U + 1) ≤ (max M 2) * (2 * U) := by nlinarith
    have h2 : (2 * max M 2 + 2) * U ≤ V :=
      (mul_le_mul_of_nonneg_right hM'_ge (by linarith)).trans hMUV
    nlinarith
  · set y : ℝ := Real.exp v
    set x : ℕ := ⌊y⌋₊
    have hy_ge2 : 2 ≤ y := by
      have hv1 : 2 ≤ v := by linarith [hv.1, hU_ge2]
      calc (2 : ℝ) ≤ v + 1 := by linarith
        _ ≤ Real.exp v := Real.add_one_le_exp v
    have hy_pos : 0 < y := by linarith
    have hy_one : 1 ≤ y := by linarith
    have hx_le_y : (x : ℝ) ≤ y := Nat.floor_le hy_pos.le
    have hx_ge_half : y / 2 ≤ (x : ℝ) := by linarith [Nat.lt_floor_add_one y]
    have hx_pos : (0 : ℝ) < x := by linarith
    have hlogx_hi : Real.log x ≤ V := by
      calc Real.log x ≤ Real.log y := Real.log_le_log hx_pos hx_le_y
        _ = v := Real.log_exp v
        _ ≤ V := hv.2
    have hlogx_lo : U ≤ Real.log x := by
      have hlog2_lt1 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
      calc U = (U + 1) - 1 := by ring
        _ ≤ v - Real.log 2 := by linarith [hv.1]
        _ = Real.log (y / 2) := by rw [Real.log_div hy_pos.ne' two_ne_zero, Real.log_exp]
        _ ≤ Real.log x := Real.log_le_log (by linarith) hx_ge_half
    have hx_ge_X0 : X₀ ≤ x := by
      have hU_X0 : Real.log ((max (X₀ + 2) 2 : ℕ) : ℝ) + 2 ≤ U :=
        (le_max_right _ _).trans ((le_max_left _ _).trans hMU)
      have h_exp_le : ((max (X₀ + 2) 2 : ℕ) : ℝ) ≤ (x : ℝ) := by
        have hpos : (0 : ℝ) < ((max (X₀ + 2) 2 : ℕ) : ℝ) := by positivity
        rw [← Real.exp_log hpos, ← Real.exp_log hx_pos]
        exact Real.exp_le_exp.2 (by linarith)
      have h_nat : max (X₀ + 2) 2 ≤ x := by exact_mod_cast h_exp_le
      omega
    obtain ⟨hx1, h_sq, ⟨D, hD_natX, hD_x, h_logB_lo, h_logB_hi, hm, h_logX₁, hD_src⟩, h_pnt⟩ :=
      hX₀ x hx_ge_X0
    -- Use the joint costs on this scale and host to select the regular family.
    have h_win : ((P.q₁ D.towerExp * P.d + D.t + 3 : ℕ) : ℝ) ≤ (x : ℝ) ^ 13 := by
      rw [← hD_x]; push_cast; exact D.le_of_hasLogBound
    obtain ⟨cost, hcost, h_odd⟩ := h_good x D.towerExp D.t hlogx_lo hlogx_hi h_win
    obtain ⟨θ, hθ⟩ := New.exists_isRegularFamily_of_jointOddCosts D (hD_src ▸ h_int)
      (fun T hT ↦ (hcost T hT).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (h_sq.trans h_logB_lo)) (Nat.cast_nonneg _)))
      h_odd
    have hC₀_le : C₀ ≤ D.logX := by
      have h1 := congrArg Real.log hD_x
      rw [Real.log_exp] at h1
      rw [h1]
      exact hC₀U.trans hlogx_lo
    have h_star := h_star_of_reg D hD_src hC₀_le ⟨θ, hθ⟩
    -- Bound `primeRemainder` at the integer `x = ⌊y⌋₊`.
    have hx_ge1 : (1 : ℝ) ≤ x := mod_cast hx1
    have h_logX_eq : D.logX = Real.log x := by
      have h1 := congrArg Real.log hD_x
      rwa [Real.log_exp] at h1
    have h_logX_nn : 0 ≤ D.logX := by rw [h_logX_eq]; exact Real.log_nonneg hx_ge1
    obtain ⟨h_rem_q₀, h_rem_one⟩ := h_pnt D.logX₁ (by linarith [D.logX_le_logX₁, h_logX_eq])
    have h_inv : (x : ℝ) ^ (-2 : ℝ) ≤ (x : ℝ) ^ t_exp :=
      Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)
    have h_mul : (x : ℝ) ^ δ * (x : ℝ) ^ (-2 : ℝ) ≤ (x : ℝ) ^ t_exp := by
      rw [← Real.rpow_add hx_pos]
      exact Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)
    have h_main : ((x : ℝ) ^ δ) ^ 6 / (x : ℝ) ^ (1 / 2 : ℝ) = (x : ℝ) ^ t_exp := by
      rw [← Real.rpow_mul_natCast hx_pos.le, ← Real.rpow_sub hx_pos]
      dsimp only [t_exp]; ring_nf
    have h_at_x : New.primeRemainderRay k P.quadChar P.q₀ x ≤ C_rem * (x : ℝ) ^ t_exp := by
      have h_logB_pos : 0 < D.logB := New.Data.HasLogBound.pos D
      calc New.primeRemainderRay k P.quadChar P.q₀ x =
              New.primeRemainderRay k P.quadChar P.q₀ D.x := by rw [hD_x]
        _ ≤ Module.finrank ℚ k * Module.finrank (New.abelianSubfield k) k * P.q₀.totient *
              D.logB ^ 6 / D.m +
            |New.primeRemainderRay k P.quadChar P.q₀ D.x₁| +
            Module.finrank ℚ k * D.logB * |New.primeRemainderMixed k P.quadChar D.x₁| :=
            D.primeRemainderRay_le h_star
        _ ≤ Module.finrank ℚ k * Module.finrank (New.abelianSubfield k) k * P.q₀.totient *
              (2 * (x : ℝ) ^ δ) ^ 6 / (x : ℝ) ^ (1 / 2 : ℝ) + (x : ℝ) ^ (-2 : ℝ) +
            Module.finrank ℚ k * (2 * (x : ℝ) ^ δ) * (x : ℝ) ^ (-2 : ℝ) := by
            grw [h_rem_q₀, h_rem_one, h_logB_hi, ← hm]
        _ ≤ C_rem * (x : ℝ) ^ t_exp := by
            have h_term3 : Module.finrank ℚ k * (2 * (x : ℝ) ^ δ) * (x : ℝ) ^ (-2 : ℝ) ≤
                2 * Module.finrank ℚ k * (x : ℝ) ^ t_exp := by
              calc Module.finrank ℚ k * (2 * (x : ℝ) ^ δ) * (x : ℝ) ^ (-2 : ℝ)
                  = 2 * Module.finrank ℚ k * ((x : ℝ) ^ δ * (x : ℝ) ^ (-2 : ℝ)) := by ring
                _ ≤ 2 * Module.finrank ℚ k * (x : ℝ) ^ t_exp :=
                    mul_le_mul_of_nonneg_left h_mul (by positivity)
            rw [mul_pow, mul_div_assoc, mul_div_assoc, h_main]
            dsimp only [C_rem]
            linarith
    -- Transport from `x = ⌊y⌋₊` to `y = exp v`.
    have hy_ge_Y0 : Y₀ ≤ y := by
      have hU_Y0 : Real.log (max Y₀ 2) + 2 ≤ U :=
        (le_max_left _ _).trans ((le_max_right _ _).trans hMU)
      have hpos : (0 : ℝ) < max Y₀ 2 := by positivity
      calc Y₀ ≤ max Y₀ 2 := le_max_left _ _
        _ = Real.exp (Real.log (max Y₀ 2)) := (Real.exp_log hpos).symm
        _ ≤ Real.exp v := Real.exp_le_exp.2 (by linarith [hv.1])
    have hy_large : 2 * C_rem + D_lip ≤ y ^ δ := hY₀ y hy_ge_Y0
    have h_final : New.primeRemainderRay k P.quadChar P.q₀ y ≤ y ^ (-1 / 2 + ε) := by
      calc New.primeRemainderRay k P.quadChar P.q₀ y
          ≤ New.primeRemainderRay k P.quadChar P.q₀ x + D_lip / y :=
            sub_le_iff_le_add'.1 (New.primeRemainderRay_sub_primeRemainderRay_floor_le hη_le hy_one)
        _ ≤ C_rem * (x : ℝ) ^ t_exp + D_lip * y ^ (-1 : ℝ) := by
            grw [h_at_x, Real.rpow_neg_one, div_eq_mul_inv]
        _ ≤ C_rem * (2 * y ^ t_exp) + D_lip * y ^ t_exp := by
            gcongr
            exact New.natFloor_rpow_le_two_mul_rpow hy_ge2 ht_ge ht_le
        _ = (2 * C_rem + D_lip) * y ^ t_exp := by ring
        _ ≤ y ^ δ * y ^ t_exp := by gcongr
        _ = y ^ (δ + t_exp) := (Real.rpow_add hy_pos δ t_exp).symm
        _ ≤ y ^ (-1 / 2 + ε) := Real.rpow_le_rpow_of_exponent_le hy_one (by linarith)
    simpa only [y, ← Real.exp_mul, mul_comm v] using h_final

/-- **One-sided block bound on `primeRemainderRay` directly from `ERH.Target2_oddClasses_block k`
(`GoldbachResearch` PR `#1401`, `global-dyadic-consumer-investigation.md` §5a eqs. (10)–(13),
Roadmap §10.10):** consumes `ERH.Target2_oddClasses_block k` and `P.HasStandardDataIntegrality`
through `New.blocks_primeRemainderRay_le_rpow_of_jointOddCosts` (plus any per-datum determinant
inequality `h_star_of_reg` from a regular family, with **ZERO dependence on all-scale
`ERH.Target2_oddClasses k`, `HasJetConjugateTranslates`, or `chiK P.d`**),
transporting integer scales to every real `y = e^v` in trimmed blocks `[U', V']` via
`New.primeRemainderRay_sub_primeRemainderRay_floor_le`. -/
theorem New.blocks_primeRemainderRay_le_rpow {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : New.Parameters k) (S : P.SourceProfile)
    (h_int : P.HasStandardDataIntegrality S)
    (h_odd_block : ERH.Target2_oddClasses_block k)
    (C₀ : ℝ)
    (h_star_of_reg : ∀ D : New.Data P, D.src = S → C₀ ≤ D.logX →
      (∃ θ : New.PrimePadicIso → D.MFoldTwist, D.IsRegularFamily θ) →
      D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ M : ℝ, ∃ U V : ℝ, M ≤ U ∧ M * U ≤ V ∧
      ∀ v ∈ Set.Icc U V,
        New.primeRemainderRay k P.quadChar P.q₀ (Real.exp v) ≤ Real.exp ((-1 / 2 + ε) * v) :=
  blocks_primeRemainderRay_le_rpow_of_jointOddCosts P S h_int h_odd_block.jointOddCosts
    C₀ h_star_of_reg hε

/-- **Intrinsic block one-sided criterion (`GoldbachResearch` PR `#1401`,
`global-dyadic-consumer-investigation.md` §§4–5a, Roadmap §10.10):**
exact block counterpart of `New.LFunction_ne_zero_of_primeRemainder_le` (`Criterion.lean`),
using the unconditional intrinsic `ERH.target1_choice_of_d k` (`HeckeThetaFold.lean`) and the
Gaussian block-Landau endpoint `New.IsPolar.order_eq_of_le_real_of_blocks` — with **ZERO
dependence on `ERH.Target2_oddClasses k`, `HasJetConjugateTranslates`, or `chiK P.d`**. -/
theorem New.LFunction_ne_zero_of_primeRemainder_blocks
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {q₀ : ℕ} [NeZero q₀] (hq₀ : 8 * New.discrRad k * New.abelianConductor k ∣ q₀)
    {δ₀ : NumberField.RingOfIntegers k} (hδ₀_pos : ∀ ψ : k →+* ℂ, 0 < (ψ (δ₀ : k)).re)
    (hδ₀_8 : (8 : NumberField.RingOfIntegers k) ∣ δ₀ + 1)
    (hδ₀_cop : IsCoprime δ₀ (q₀ : NumberField.RingOfIntegers k))
    {β : ℝ} (hβ : 1 / 2 < β)
    (h_polar_family : ∀ (δ : NumberField.RingOfIntegers k)
      (hδ_pos : ∀ ψ : k →+* ℂ, 0 < (ψ (δ : k)).re)
      (_hδ_prime : (Ideal.span {δ}).absNorm.Prime)
      (_hδ_discr : ¬((Ideal.span {δ}).absNorm : ℤ) ∣ NumberField.discr k)
      (hδ_cong : (q₀ : NumberField.RingOfIntegers k) ∣ δ - δ₀),
      let h8q : 8 ∣ q₀ :=
        ((dvd_mul_right 8 (New.discrRad k)).trans
          (dvd_mul_right _ (New.abelianConductor k))).trans hq₀
      let η := New.quadRayClassChar k hδ_pos (New.four_dvd_one_add_of_cong h8q hδ₀_8 hδ_cong)
      ∃ (u : ℝ → ℝ) (r : ℂ → ℂ),
        New.IsPolar u r ∧
        r 1 = 0 ∧
        (∀ s : ℂ, s ≠ 1 → r s =
          (((∑ ξ : DirichletCharacter ℂ q₀,
                analyticOrderNatAt (New.entireRayHeckeL k (New.normRayClassChar k ξ)) s : ℕ) : ℂ) -
            ((∑ ξ : DirichletCharacter ℂ q₀,
                analyticOrderNatAt
                  (New.entireRayHeckeL k
                    (DedekindZetaZeroFree.LargeSieve.RayOperations.mul
                      (New.normRayClassChar k ξ) η)) s : ℕ) : ℂ)) /
          (Nat.totient q₀ : ℝ) / (s * (1 - s))) ∧
        ∀ M : ℝ, ∃ U V : ℝ, M ≤ U ∧ M * U ≤ V ∧
          ∀ v ∈ Set.Icc U V, u v ≤ Real.exp ((β - 1) * v))
    (ψ : DirichletCharacter ℂ q₀) {ρ : ℂ} (hρ_ne : ρ ≠ 1) (hρ_re : β < ρ.re) :
    New.entireRayHeckeL k (New.normRayClassChar k ψ) ρ ≠ 0 := by
  by_cases hρ_ge : 1 ≤ ρ.re
  · exact New.entireNormHeckeL_ne_zero_of_re_gt k ψ (by linarith)
  have hρ_lt : ρ.re < 1 := not_le.1 hρ_ge
  obtain ⟨δ, hδ_pos, hδ_cong, hδ_prime, hδ_discr, hA, hB⟩ :=
    ERH.target1_choice_of_d k q₀ hq₀ hδ₀_pos hδ₀_8 hδ₀_cop (hβ.trans hρ_re) hρ_lt
  obtain ⟨u, r, h_polar, hr_one, hr, h_blocks₀⟩ :=
    h_polar_family δ hδ_pos hδ_prime hδ_discr hδ_cong
  have h8q : 8 ∣ q₀ :=
    ((dvd_mul_right 8 (New.discrRad k)).trans
      (dvd_mul_right _ (New.abelianConductor k))).trans hq₀
  let η := New.quadRayClassChar k hδ_pos (New.four_dvd_one_add_of_cong h8q hδ₀_8 hδ_cong)
  have hm_q₀ : Ideal.span {(q₀ : NumberField.RingOfIntegers k)} ≠ ⊥ :=
    mt Ideal.span_singleton_eq_bot.1 (Nat.cast_ne_zero.2 (NeZero.ne q₀))
  have hm_ne : Ideal.span {(q₀ : NumberField.RingOfIntegers k)} * Ideal.span {δ} ≠ ⊥ := by
    have hδ_ne : δ ≠ 0 := by
      intro h0
      have hpos := hδ_pos (NumberField.InfinitePlace.embedding (Classical.choice inferInstance))
      simp [h0] at hpos
    exact mul_ne_zero hm_q₀ (mt Ideal.span_singleton_eq_bot.1 hδ_ne)
  have h_untwist_ne (ξ : DirichletCharacter ℂ q₀) {s : ℂ} (hs : 1 ≤ s.re) :
      New.entireRayHeckeL k (New.normRayClassChar k ξ) s ≠ 0 :=
    New.entireNormHeckeL_ne_zero_of_re_gt k ξ (by linarith)
  have h_twist_ne (ξ : DirichletCharacter ℂ q₀) {s : ℂ} (hs : 1 ≤ s.re) :
      New.entireRayHeckeL k
        (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (New.normRayClassChar k ξ) η) s ≠ 0 :=
    New.entireRayHeckeL_ne_zero_of_re_gt k hm_ne
      (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (New.normRayClassChar k ξ) η)
      (by linarith)
  have h_ord_untwist (ξ : DirichletCharacter ℂ q₀) (s : ℂ) :
      analyticOrderNatAt (New.entireRayHeckeL k (New.normRayClassChar k ξ)) s = 0 ↔
        New.entireRayHeckeL k (New.normRayClassChar k ξ) s ≠ 0 :=
    New.analyticOrderNatAt_entireRayHeckeL_eq_zero_iff hm_q₀ (New.normRayClassChar k ξ) s
  have h_ord_twist (ξ : DirichletCharacter ℂ q₀) (s : ℂ) :
      analyticOrderNatAt
        (New.entireRayHeckeL k
          (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (New.normRayClassChar k ξ) η)) s = 0 ↔
        New.entireRayHeckeL k
          (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (New.normRayClassChar k ξ) η) s ≠ 0 := by
    let χ_tw := DedekindZetaZeroFree.LargeSieve.RayOperations.mul (New.normRayClassChar k ξ) η
    have h_ne_top : analyticOrderAt (New.entireRayHeckeL k χ_tw) s ≠ ⊤ := fun h_top ↦
      h_twist_ne ξ (s := 1) (by simp)
        (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (fun z _ ↦ New.analyticAt_entireRayHeckeL k χ_tw z)
          isPreconnected_univ (Set.mem_univ s) (analyticOrderAt_eq_top.1 h_top) (Set.mem_univ 1))
    rw [← (New.analyticAt_entireRayHeckeL k χ_tw s).analyticOrderAt_eq_zero,
      ← Nat.cast_analyticOrderNatAt h_ne_top, Nat.cast_eq_zero]
  have h_punct (ξ : DirichletCharacter ℂ q₀) :
      ∀ᶠ z : ℂ in 𝓝[≠] (ρ.re : ℂ),
        New.entireRayHeckeL k
          (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (New.normRayClassChar k ξ) η) z ≠ 0 := by
    let χ_tw := DedekindZetaZeroFree.LargeSieve.RayOperations.mul (New.normRayClassChar k ξ) η
    rcases (New.analyticAt_entireRayHeckeL k χ_tw (ρ.re : ℂ)).eventually_eq_zero_or_eventually_ne_zero
      with h_zero | h_ne
    · exfalso
      have h_all : Set.EqOn (New.entireRayHeckeL k χ_tw) 0 Set.univ :=
        AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (fun z _ ↦ New.analyticAt_entireRayHeckeL k χ_tw z)
          isPreconnected_univ (Set.mem_univ (ρ.re : ℂ)) h_zero
      exact h_twist_ne ξ le_rfl (h_all (Set.mem_univ (1 : ℂ)))
    · exact h_ne
  obtain ⟨ε_r, hε_pos, hε_sub⟩ := Metric.mem_nhdsWithin_iff.1 (eventually_all.2 h_punct)
  let β' : ℝ := max β (ρ.re - ε_r / 2)
  have hβ_le : β ≤ β' := le_max_left _ _
  have hβ'_lt : β' < ρ.re := max_lt hρ_re (by linarith)
  have hβ'_pos : 0 < β' := by linarith
  let n (s : ℂ) : ℕ :=
    ∑ ξ : DirichletCharacter ℂ q₀,
      analyticOrderNatAt (New.entireRayHeckeL k (New.normRayClassChar k ξ)) s
  let t (s : ℂ) : ℕ :=
    ∑ ξ : DirichletCharacter ℂ q₀,
      analyticOrderNatAt
        (New.entireRayHeckeL k
          (DedekindZetaZeroFree.LargeSieve.RayOperations.mul (New.normRayClassChar k ξ) η)) s
  have h_real (x : ℝ) (hx_gt : β' < x) (hx_lt : x < 1) : t x ≤ n x := by
    by_cases hx_ge : ρ.re ≤ x
    · exact hA x hx_ge hx_lt
    · have hx_lt_re : x < ρ.re := not_le.1 hx_ge
      have h_dist : dist (x : ℂ) (ρ.re : ℂ) < ε_r := by
        rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_neg (sub_neg.2 hx_lt_re)]
        have : ρ.re - ε_r / 2 < x := lt_of_le_of_lt (le_max_right _ _) hx_gt
        linarith
      have h_ne : (x : ℂ) ≠ (ρ.re : ℂ) := by exact_mod_cast hx_lt_re.ne
      have h_all_ne := hε_sub ⟨Metric.mem_ball.2 h_dist, h_ne⟩
      have ht_zero : t x = 0 := Finset.sum_eq_zero fun ξ _ ↦
        (h_ord_twist ξ (x : ℂ)).2 (h_all_ne ξ)
      omega
  have h_blocks' : ∀ M : ℝ, ∃ U V : ℝ, M ≤ U ∧ M * U ≤ V ∧
      ∀ v ∈ Set.Icc U V, u v ≤ Real.exp ((β' - 1) * v) := by
    intro M
    obtain ⟨U, V, hMU, hMUV, h_good⟩ := h_blocks₀ (max M 0)
    have hU_nn : 0 ≤ U := (le_max_right M 0).trans hMU
    refine ⟨U, V, (le_max_left M 0).trans hMU,
      (mul_le_mul_of_nonneg_right (le_max_left M 0) hU_nn).trans hMUV, fun v hv ↦ ?_⟩
    have hv_nn : 0 ≤ v := hU_nn.trans hv.1
    exact (h_good v hv).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hv_nn))
  have h_eq : t ρ = n ρ := by
    refine h_polar.order_eq_of_le_real_of_blocks
      (h := (Nat.totient q₀ : ℝ)) (Nat.cast_pos.2 (Nat.totient_pos.2 (NeZero.pos q₀))) hβ'_pos
      (n := n) (t := t) hr_one (fun s _ hs1 ↦ hr s hs1) (fun x hx ↦ ?_) h_real h_blocks' hρ_ne hβ'_lt
    exact ⟨Finset.sum_eq_zero fun ξ _ ↦ (h_ord_untwist ξ x).2 (h_untwist_ne ξ (by simpa using hx)),
      Finset.sum_eq_zero fun ξ _ ↦ (h_ord_twist ξ x).2 (h_twist_ne ξ (by simpa using hx))⟩
  have ht_ρ : t ρ = 0 := Finset.sum_eq_zero fun ξ _ ↦ (h_ord_twist ξ ρ).2 (hB ξ)
  exact (h_ord_untwist ψ ρ).1
    (Finset.sum_eq_zero_iff.1 (h_eq.symm.trans ht_ρ) ψ (Finset.mem_univ ψ))

/-- **Intrinsic block polar-family assembly (`ERH.main_of_polar_family_blocks`, Roadmap §10.10):**
exact block counterpart of `ERH.main_of_polar_family_uncond` (`HeckeThetaFold.lean`), consuming the
unconditional intrinsic `ERH.target1_choice_of_d k` and the Gaussian block-Landau endpoint
`New.LFunction_ne_zero_of_primeRemainder_blocks` to prove non-vanishing of every norm-composed
Hecke `L`-function `New.entireRayHeckeL k (New.normRayClassChar k χ)` on `Re ρ > 1 / 2` from
one-sided remainder bounds on logarithmic blocks `[U, V]` (`U → ∞`, `V / U → ∞`). -/
theorem _root_.ERH.main_of_polar_family_blocks
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (h_polar_all : ∀ (q₀ : ℕ) [NeZero q₀]
      (hq₀ : 18480 * New.discrRad k * New.abelianConductor k ∣ q₀),
      ∀ {β : ℝ}, 1 / 2 < β →
      ∀ (δ : NumberField.RingOfIntegers k)
        (hδ_pos : ∀ ψ : k →+* ℂ, 0 < (ψ (δ : k)).re)
        (_hδ_prime : (Ideal.span {δ}).absNorm.Prime)
        (_hδ_discr : ¬((Ideal.span {δ}).absNorm : ℤ) ∣ NumberField.discr k)
        (hδ_cong : (q₀ : NumberField.RingOfIntegers k) ∣
          δ - ((q₀ / 2 - 1 : ℕ) : NumberField.RingOfIntegers k)),
        let h16 : 16 ∣ q₀ :=
          ((by decide : 16 ∣ 18480).trans (dvd_mul_right _ _)).trans
            ((dvd_mul_right _ _).trans hq₀)
        let h8q : 8 ∣ q₀ := (by decide : 8 ∣ 16).trans h16
        let hδ₀_8 : (8 : NumberField.RingOfIntegers k) ∣
            ((q₀ / 2 - 1 : ℕ) : NumberField.RingOfIntegers k) + 1 := by
          obtain ⟨m, hm⟩ := h16
          have hpos : 0 < m := by
            rcases Nat.eq_zero_or_pos m with rfl | hpos
            · exact absurd (by simpa using hm) (NeZero.ne q₀)
            · exact hpos
          exact ⟨(m : NumberField.RingOfIntegers k),
            by exact_mod_cast (show q₀ / 2 - 1 + 1 = 8 * m by omega)⟩
        let η := New.quadRayClassChar k hδ_pos (New.four_dvd_one_add_of_cong h8q hδ₀_8 hδ_cong)
        ∃ (u : ℝ → ℝ) (r : ℂ → ℂ),
          New.IsPolar u r ∧
          r 1 = 0 ∧
          (∀ s : ℂ, s ≠ 1 → r s =
            (((∑ ξ : DirichletCharacter ℂ q₀,
                  analyticOrderNatAt (New.entireRayHeckeL k (New.normRayClassChar k ξ)) s : ℕ) : ℂ) -
              ((∑ ξ : DirichletCharacter ℂ q₀,
                  analyticOrderNatAt
                    (New.entireRayHeckeL k
                      (DedekindZetaZeroFree.LargeSieve.RayOperations.mul
                        (New.normRayClassChar k ξ) η)) s : ℕ) : ℂ)) /
            (Nat.totient q₀ : ℝ) / (s * (1 - s))) ∧
          ∀ M : ℝ, ∃ U V : ℝ, M ≤ U ∧ M * U ≤ V ∧
            ∀ v ∈ Set.Icc U V, u v ≤ Real.exp ((β - 1) * v))
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    New.entireRayHeckeL k (New.normRayClassChar k χ) ρ ≠ 0 := by
  by_cases hρ_ge : 1 ≤ ρ.re
  · exact New.entireNormHeckeL_ne_zero_of_re_gt k χ (by linarith)
  have hρ_ne : ρ ≠ 1 := fun h1 ↦ hρ_ge (by simp [h1])
  obtain ⟨β, hβ, hβρ⟩ : ∃ β : ℝ, 1 / 2 < β ∧ β < ρ.re := exists_between hρ
  let q₀ : ℕ := 18480 * New.discrRad k * New.abelianConductor k * q
  have hq₀_pos : 0 < q₀ := by
    have h1 : 0 < New.discrRad k := NeZero.pos _
    have h2 : 0 < New.abelianConductor k := NeZero.pos _
    have h3 : 0 < q := NeZero.pos q
    positivity
  have : NeZero q₀ := ⟨hq₀_pos.ne'⟩
  have h16_dvd : 16 ∣ q₀ := by
    refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ?_ _) _) _
    decide
  have hq₀_18480 : 18480 * New.discrRad k * New.abelianConductor k ∣ q₀ := dvd_mul_right _ q
  have hq₀_8 : 8 * New.discrRad k * New.abelianConductor k ∣ q₀ := by
    refine dvd_trans ?_ hq₀_18480
    exact mul_dvd_mul_right (mul_dvd_mul_right (by decide : 8 ∣ 18480) _) _
  have hq_dvd : q ∣ q₀ := dvd_mul_left q _
  let d₀ : ℕ := q₀ / 2 - 1
  have hd₀_pos : 0 < d₀ := by
    obtain ⟨m, hm⟩ := h16_dvd
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · simp [hm] at hq₀_pos
      · exact hpos
    omega
  have hδ₀_pos : ∀ ψ : k →+* ℂ, 0 < (ψ (((d₀ : ℕ) : NumberField.RingOfIntegers k) : k)).re :=
    fun ψ ↦ by
      have hval : ((((d₀ : ℕ) : NumberField.RingOfIntegers k) : k)) = (d₀ : k) := by simp
      rw [hval, map_natCast]
      simpa using Nat.cast_pos (α := ℝ).2 hd₀_pos
  have hδ₀_8 : (8 : NumberField.RingOfIntegers k) ∣
      ((d₀ : ℕ) : NumberField.RingOfIntegers k) + 1 := by
    obtain ⟨m, hm⟩ := h16_dvd
    refine ⟨(m : NumberField.RingOfIntegers k), ?_⟩
    have hnat : d₀ + 1 = 8 * m := by omega
    exact_mod_cast hnat
  have hδ₀_cop : IsCoprime ((d₀ : ℕ) : NumberField.RingOfIntegers k)
      (q₀ : NumberField.RingOfIntegers k) := by
    obtain ⟨m, hm⟩ := h16_dvd
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · simp [hm] at hq₀_pos
      · exact hpos
    have hcop_nat : d₀.Coprime q₀ := by
      have h_two : d₀.Coprime 2 := (Nat.odd_iff.2 (by omega)).coprime_two_right
      have h_eq : q₀ = 2 * (d₀ + 1) := by omega
      rw [h_eq]
      exact h_two.mul_right (by simp)
    have h_ic : IsCoprime (d₀ : ℤ) (q₀ : ℤ) := by exact_mod_cast hcop_nat
    obtain ⟨a, b, hab⟩ := h_ic
    refine ⟨(a : NumberField.RingOfIntegers k), (b : NumberField.RingOfIntegers k), ?_⟩
    exact_mod_cast hab
  have h_induced :
      New.entireRayHeckeL k (New.normRayClassChar k (χ.changeLevel hq_dvd)) ρ ≠ 0 :=
    New.LFunction_ne_zero_of_primeRemainder_blocks k hq₀_8 hδ₀_pos hδ₀_8 hδ₀_cop hβ
      (h_polar_all q₀ hq₀_18480 hβ) (χ.changeLevel hq_dvd) hρ_ne hβρ
  obtain ⟨-, h_change⟩ := ERH.entireNormHeckeL_changeLevel_eq_mul_prod k hq_dvd χ
  rw [h_change ρ] at h_induced
  exact left_ne_zero_of_mul h_induced

/-- Norm-induced Hecke nonvanishing to the right of the critical line from the
joint odd-column block input on the source profile family `S`. Divisibility, the integral vacuum,
the one-sided conjugate datum, and the lower witness are separate hypotheses. -/
theorem _root_.ERH.main_of_jointOddCosts_block
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (S : ∀ P : New.Parameters k, P.SourceProfile)
    (h_div : ∀ P : New.Parameters k, P.HasStandardDataDivisibility (S P))
    (h_vac : ∀ P : New.Parameters k, P.HasIntegralVacuum)
    (h_conj : ∀ P : New.Parameters k, ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s →
      ERH.HasOneSidedConjugateDatum P s ((S P).val s))
    (h_odd_block : ERH.Target2_jointOddCosts_block k)
    (h_lw : ERH.LowerWitness S)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    New.entireRayHeckeL k (New.normRayClassChar k χ) ρ ≠ 0 := by
  refine ERH.main_of_polar_family_blocks k (fun q₀ _ hq₀ β hβ δ hδ_pos hδ_prime _ hδ_cong ↦ ?_)
    q χ hρ
  have h16 : 16 ∣ q₀ :=
    ((by decide : 16 ∣ 18480).trans (dvd_mul_right _ _)).trans ((dvd_mul_right _ _).trans hq₀)
  let P : New.Parameters k :=
    { q₀ := q₀
      δ := δ
      dvd_q₀ := hq₀
      δ_totPos := hδ_pos
      norm_δ_prime := hδ_prime
      q₀_dvd_and_not_dvd := New.q₀_dvd_and_not_dvd_of_cong (NeZero.pos q₀) h16 hδ_pos hδ_cong }
  have hm : Ideal.span {P.δ} ≠ ⊥ := fun h ↦ by
    have hp := P.norm_δ_prime
    rw [h, Ideal.absNorm_bot] at hp
    exact hp.ne_zero rfl
  have hη_le (I : Ideal (NumberField.RingOfIntegers k)) : ‖P.quadChar I‖ ≤ 1 :=
    (New.quadRayClassChar_im_eq_zero_and_norm_le_one P.δ_totPos P.four_dvd_one_add_δ I).2
  have hη_im (v : New.FinPlace k) : (P.quadChar v.asIdeal).im = 0 :=
    (New.quadRayClassChar_im_eq_zero_and_norm_le_one P.δ_totPos P.four_dvd_one_add_δ v.asIdeal).1
  have h_polar := New.isPolar_primeRemainderRay (k := k) (η := P.quadChar) (q := q₀)
    hm hη_le hη_im P.not_isPrincipal_mul_quadChar
  obtain ⟨s₀, hs₀⟩ := h_conj P
  have h_blocks := New.blocks_primeRemainderRay_le_rpow_of_jointOddCosts P (S P)
    (h_div P).toHasStandardDataIntegrality
    h_odd_block (s₀ : ℝ)
    (fun D hsrc hD ⟨θ, hθ⟩ ↦ New.star_inequality_of_regularFamily D (hsrc ▸ h_div P) (h_vac P)
      (by
        simpa only [New.Data.sourceProfile, hsrc] using
          hs₀ D.towerExp (by exact_mod_cast hD.trans D.logX_le_towerExp))
      hθ h_lw hsrc)
    (sub_pos.2 hβ)
  refine ⟨fun v ↦ New.primeRemainderRay k P.quadChar q₀ (Real.exp v), _, h_polar, by simp,
    fun s _ ↦ ?_, fun M ↦ ?_⟩
  · simp only [New.Parameters.quadChar, Finset.sum_sub_distrib, Nat.cast_sum,
      Complex.ofReal_natCast]
  · obtain ⟨U, V, hMU, hMUV, h_good⟩ := h_blocks M
    refine ⟨U, V, hMU, hMUV, fun v hv ↦ ?_⟩
    have h_exp : (-1 / 2 + (β - 1 / 2)) * v = (β - 1) * v := by ring
    simpa only [h_exp] using h_good v hv

/-- **Block Closing Theorem (`ERH.main_of_block k`, `GoldbachResearch` PR `#1401`, Roadmap
§10.10):** exact block counterpart of `ERH.main k` (`OneSidedBound.lean`), replacing the all-scale
odd-class hypothesis `ERH.Target2_oddClasses k` by the strictly weaker block input
`h_odd_block : ERH.Target2_oddClasses_block k` (with **ZERO** dependence on `ERH.Target2_oddClasses k`
and with Target 1 `ERH.target1_choice_of_d k` discharged unconditionally).

**Honesty note (matching `ERH.main`):** every one of the five inputs (`h_div`, `h_vac`, `h_conj`,
`h_odd_block`, `h_lw`) is proved for `ℚ` only (at `S P = P.ratSourceProfile`), so this is a
conditional theorem beyond `ℚ`. -/
theorem _root_.ERH.main_of_block
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (S : ∀ P : New.Parameters k, P.SourceProfile)
    (h_div : ∀ P : New.Parameters k, P.HasStandardDataDivisibility (S P))
    (h_vac : ∀ P : New.Parameters k, P.HasIntegralVacuum)
    (h_conj : ∀ P : New.Parameters k, ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s →
      ERH.HasOneSidedConjugateDatum P s ((S P).val s))
    (h_odd_block : ERH.Target2_oddClasses_block k)
    (h_lw : ERH.LowerWitness S)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    New.entireRayHeckeL k (New.normRayClassChar k χ) ρ ≠ 0 :=
  ERH.main_of_jointOddCosts_block k S h_div h_vac h_conj h_odd_block.jointOddCosts h_lw q χ hρ

/-- The trivial ray character in the joint-column block theorem gives the Dedekind case. -/
theorem _root_.ERH.dedekindZeta_ne_zero_of_jointOddCosts_block
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (S : ∀ P : New.Parameters k, P.SourceProfile)
    (h_div : ∀ P : New.Parameters k, P.HasStandardDataDivisibility (S P))
    (h_vac : ∀ P : New.Parameters k, P.HasIntegralVacuum)
    (h_conj : ∀ P : New.Parameters k, ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s →
      ERH.HasOneSidedConjugateDatum P s ((S P).val s))
    (h_odd_block : ERH.Target2_jointOddCosts_block k)
    (h_lw : ERH.LowerWitness S)
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    New.entireRayHeckeL k (New.normRayClassChar k (1 : DirichletCharacter ℂ 1)) ρ ≠ 0 :=
  ERH.main_of_jointOddCosts_block k S h_div h_vac h_conj h_odd_block h_lw 1 1 hρ

/-- **Block Dedekind zeta non-vanishing (`ERH.dedekindZeta_ne_zero_of_block k`, Roadmap §10.10):**
specialisation of `ERH.main_of_block k` at `q = 1, χ = 1`, replacing `ERH.Target2_oddClasses k` by
the strictly weaker `ERH.Target2_oddClasses_block k` (same five-input honesty caveat as
`ERH.main_of_block`). -/
theorem _root_.ERH.dedekindZeta_ne_zero_of_block
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (S : ∀ P : New.Parameters k, P.SourceProfile)
    (h_div : ∀ P : New.Parameters k, P.HasStandardDataDivisibility (S P))
    (h_vac : ∀ P : New.Parameters k, P.HasIntegralVacuum)
    (h_conj : ∀ P : New.Parameters k, ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s →
      ERH.HasOneSidedConjugateDatum P s ((S P).val s))
    (h_odd_block : ERH.Target2_oddClasses_block k)
    (h_lw : ERH.LowerWitness S)
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    New.entireRayHeckeL k (New.normRayClassChar k (1 : DirichletCharacter ℂ 1)) ρ ≠ 0 :=
  ERH.main_of_block k S h_div h_vac h_conj h_odd_block h_lw 1 1 hρ

/-- The joint-column block theorem at the trivial character and the quadratic character modulo four supplies
uniform-sign Hecke nonvanishing over totally real fields. -/
theorem _root_.ERH.uniformSign_of_jointOddCosts_block
    (S : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : New.Parameters F), P.SourceProfile)
    (h_div : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : New.Parameters F), P.HasStandardDataDivisibility (S F P))
    (h_vac : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : New.Parameters F), P.HasIntegralVacuum)
    (h_conj : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : New.Parameters F), ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s →
        ERH.HasOneSidedConjugateDatum P s ((S F P).val s))
    (h_odd_block : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
      ERH.Target2_jointOddCosts_block F)
    (h_lw : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
      ERH.LowerWitness (S F))
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {m : Ideal (NumberField.RingOfIntegers k)} (hm : m ≠ ⊥)
    (χ : DedekindZetaZeroFree.RayClassCharacter k m) (hχ : ERH.IsUniformSign χ)
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    New.entireRayHeckeL k χ ρ ≠ 0 :=
  ERH.uniformSign
    (fun F _ _ _ _ hz ↦
      ERH.main_of_jointOddCosts_block F (S F) (h_div F) (h_vac F) (h_conj F) (h_odd_block F)
        (h_lw F) 1 1 hz)
    (fun F _ _ _ _ hz ↦
      ERH.main_of_jointOddCosts_block F (S F) (h_div F) (h_vac F) (h_conj F) (h_odd_block F)
        (h_lw F) 4 ERH.chiFour hz)
    k hm χ hχ hρ

/-- **Block Uniform-Sign Hecke `L`-function ERH (`ERH.uniformSign_of_block`, Roadmap §10.10 +
`scope-reduction.md`):** composes `ERH.uniformSign` with `ERH.main_of_block`, replacing all-scale
`ERH.Target2_oddClasses` by the strictly weaker `ERH.Target2_oddClasses_block` (same five-input
honesty caveat as `ERH.main_of_block` / `ERH.uniformSign_of_targets`). -/
theorem _root_.ERH.uniformSign_of_block
    (S : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : New.Parameters F), P.SourceProfile)
    (h_div : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : New.Parameters F), P.HasStandardDataDivisibility (S F P))
    (h_vac : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : New.Parameters F), P.HasIntegralVacuum)
    (h_conj : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : New.Parameters F), ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s →
        ERH.HasOneSidedConjugateDatum P s ((S F P).val s))
    (h_odd_block : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
      ERH.Target2_oddClasses_block F)
    (h_lw : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
      ERH.LowerWitness (S F))
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {m : Ideal (NumberField.RingOfIntegers k)} (hm : m ≠ ⊥)
    (χ : DedekindZetaZeroFree.RayClassCharacter k m) (hχ : ERH.IsUniformSign χ)
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    New.entireRayHeckeL k χ ρ ≠ 0 :=
  ERH.uniformSign_of_jointOddCosts_block S h_div h_vac h_conj
    (fun F _ _ _ ↦ (h_odd_block F).jointOddCosts) h_lw k hm χ hχ hρ

/-- **Primary Odd-Classes Closing Theorem (`ERH.main_of_brumerStark`, Roadmap §10.11,
`GoldbachResearch` PR `#1412` & PR `#1501`):** wires `ERH.target2_oddClasses_of_brumerStark`
(`OddClasses.lean`) directly into `ERH.main`, discharging `ERH.Target2_oddClasses k` from strictly
`ERH.IntegralBrumerStarkInput k` (`ERH.DKSWAtTwoInput k ∧ ERH.DasguptaKakdeOddInput k`), with
`ERH.DeligneRibetInput k` discharged unconditionally in Lean by `ERH.deligneRibetInput k`. -/
theorem _root_.ERH.main_of_brumerStark
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (S : ∀ P : New.Parameters k, P.SourceProfile)
    (h_div : ∀ P : New.Parameters k, P.HasStandardDataDivisibility (S P))
    (h_vac : ∀ P : New.Parameters k, P.HasIntegralVacuum)
    (h_conj : ∀ P : New.Parameters k, ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s →
      ERH.HasOneSidedConjugateDatum P s ((S P).val s))
    (hBS : ERH.IntegralBrumerStarkInput k)
    (h_lw : ERH.LowerWitness S)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    New.entireRayHeckeL k (New.normRayClassChar k χ) ρ ≠ 0 :=
  ERH.main k S h_div h_vac h_conj
    (ERH.target2_oddClasses_of_brumerStark k hBS) h_lw q χ hρ

/-- **Primary Odd-Classes Dedekind zeta non-vanishing (`ERH.dedekindZeta_ne_zero_of_brumerStark`,
Roadmap §10.11):** specialisation of `ERH.main_of_brumerStark` at `q = 1, χ = 1` (ZERO `hDR`). -/
theorem _root_.ERH.dedekindZeta_ne_zero_of_brumerStark
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (S : ∀ P : New.Parameters k, P.SourceProfile)
    (h_div : ∀ P : New.Parameters k, P.HasStandardDataDivisibility (S P))
    (h_vac : ∀ P : New.Parameters k, P.HasIntegralVacuum)
    (h_conj : ∀ P : New.Parameters k, ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s →
      ERH.HasOneSidedConjugateDatum P s ((S P).val s))
    (hBS : ERH.IntegralBrumerStarkInput k)
    (h_lw : ERH.LowerWitness S)
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    New.entireRayHeckeL k (New.normRayClassChar k (1 : DirichletCharacter ℂ 1)) ρ ≠ 0 :=
  ERH.main_of_brumerStark k S h_div h_vac h_conj hBS h_lw 1 1 hρ

/-- **Primary Odd-Classes Uniform-Sign Hecke `L`-function ERH (`ERH.uniformSign_of_brumerStark`,
Roadmap §10.11 + `scope-reduction.md`):** composes `ERH.uniformSign` with
`ERH.main_of_brumerStark` (ZERO `hDR`). -/
theorem _root_.ERH.uniformSign_of_brumerStark
    (S : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : New.Parameters F), P.SourceProfile)
    (h_div : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : New.Parameters F), P.HasStandardDataDivisibility (S F P))
    (h_vac : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : New.Parameters F), P.HasIntegralVacuum)
    (h_conj : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : New.Parameters F), ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s →
        ERH.HasOneSidedConjugateDatum P s ((S F P).val s))
    (hBS : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
      ERH.IntegralBrumerStarkInput F)
    (h_lw : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
      ERH.LowerWitness (S F))
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {m : Ideal (NumberField.RingOfIntegers k)} (hm : m ≠ ⊥)
    (χ : DedekindZetaZeroFree.RayClassCharacter k m) (hχ : ERH.IsUniformSign χ)
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) :
    New.entireRayHeckeL k χ ρ ≠ 0 :=
  ERH.uniformSign
    (fun F _ _ _ _ hz ↦
      ERH.main_of_brumerStark F (S F) (h_div F) (h_vac F) (h_conj F) (hBS F) (h_lw F) 1 1 hz)
    (fun F _ _ _ _ hz ↦
      ERH.main_of_brumerStark F (S F) (h_div F) (h_vac F) (h_conj F) (hBS F) (h_lw F)
        4 ERH.chiFour hz)
    k hm χ hχ hρ

end BlockConsumer

end
