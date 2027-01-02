import Mathlib
import Conjectures.EdgePublic.FerroWholePartitionDensityL2.FreeHeatLimit
import Conjectures.EdgePublic.FerroWholePartitionDensityL2.SpectralTail

/-
Main theorem assembling:
- `spectral_tail_L2` (`SpectralTail`)
- `tendsto_ewensE_projK_sub_charlierTrunc_sq` (`ClassBasis`) + `tendsto_bg_charlierK` (`FreeHeatLimit`)
- `ewensE_G1_sub_charlierTrunc_unif` (`CharlierLimits`)
- `tendsto_ewensE_G1` (`CharlierLimits`)
to prove `Conjectures.EdgePublic.FerroWholePartitionDensityL2` with exact frozen statement.
-/

noncomputable section
open scoped Classical

private lemma ewensE_le_two_mul {X : Type*} [Fintype X] [DecidableEq X] {q : ℕ} (hq : 1 ≤ q)
    (a b : ℝ) (f g h : Equiv.Perm X → ℝ)
    (hpt : ∀ σ : Equiv.Perm X, f σ ≤ a * g σ + b * h σ) :
    FerroWPD.ewensE q f ≤ a * FerroWPD.ewensE q g + b * FerroWPD.ewensE q h := by
  have hwt_nn : ∀ σ : Equiv.Perm X, 0 ≤ FerroWPD.ewensWt q σ :=
    fun σ => by rw [FerroWPD.ewensWt_eq_pow hq]; positivity
  have hden_pos : 0 < ∑ σ : Equiv.Perm X, FerroWPD.ewensWt q σ := by
    rw [FerroWPD.sum_ewensWt_eq hq]; exact mul_pos (by positivity) (by exact_mod_cast FerroWPD.ewensM_pos hq _)
  unfold FerroWPD.ewensE
  calc (∑ σ : Equiv.Perm X, FerroWPD.ewensWt q σ * f σ) / ∑ σ : Equiv.Perm X, FerroWPD.ewensWt q σ
      ≤ (∑ σ : Equiv.Perm X, FerroWPD.ewensWt q σ * (a * g σ + b * h σ)) / ∑ σ : Equiv.Perm X, FerroWPD.ewensWt q σ :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hpt σ) (hwt_nn σ)) hden_pos.le
    _ = ((∑ σ : Equiv.Perm X, a * (FerroWPD.ewensWt q σ * g σ)) +
          ∑ σ : Equiv.Perm X, b * (FerroWPD.ewensWt q σ * h σ)) / ∑ σ : Equiv.Perm X, FerroWPD.ewensWt q σ := by
        congr 1; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun σ _ => by ring
    _ = a * ((∑ σ : Equiv.Perm X, FerroWPD.ewensWt q σ * g σ) / ∑ σ : Equiv.Perm X, FerroWPD.ewensWt q σ) +
        b * ((∑ σ : Equiv.Perm X, FerroWPD.ewensWt q σ * h σ) / ∑ σ : Equiv.Perm X, FerroWPD.ewensWt q σ) := by
        rw [add_div, ← Finset.mul_sum, ← Finset.mul_sum, mul_div_assoc, mul_div_assoc]

private lemma wpdl2_G1_sq_bd {q : ℕ} (hq : 1 ≤ q) {t : ℝ} (ht : 0 < t) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ l : ℕ, FerroWPD.ewensE q (fun σ : Equiv.Perm (FerroWPD.Torus l) => (FerroWPD.G1 t σ) ^ 2) ≤ B := by
  let A : ℝ := ∑' j : ℕ, (FerroWPD.htTheta t (j + 1) - 1) / ((j : ℝ) + 1)
  let w : ℕ → ℝ := fun j => FerroWPD.htTheta t (j + 1) - 1
  let u2 : ℕ → ℝ := fun j => (1 + w j) ^ 2 - 1
  obtain ⟨Cw, _, hCw⟩ := FerroWPD.htTheta_sub_one_exp_bound ht
  have hs0 := FerroWPD.htTheta_summable_bound ht (η := 0) (by positivity)
  have hbd : ∀ j, w j ≤ Cw := fun j =>
    (hCw (j + 1) (Nat.succ_pos _)).2.trans (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by
        have hp : 0 ≤ 2 * Real.pi ^ 2 * t * ((j + 1 : ℕ) : ℝ) := by positivity
        linarith)))
  have hu2_nn : ∀ j, 0 ≤ u2 j := fun j => by
    dsimp [u2]; have := (hCw (j + 1) (Nat.succ_pos _)).1.le; nlinarith
  have hu2_sum : Summable (fun j : ℕ => (q : ℝ) * u2 j / ((j : ℝ) + 1)) :=
    (hs0.mul_left ((q : ℝ) * (2 + Cw))).of_nonneg_of_le
      (fun j => div_nonneg (mul_nonneg (Nat.cast_nonneg q) (hu2_nn j)) (by positivity)) fun j => by
        have h0 := (hCw (j + 1) (Nat.succ_pos _)).1.le; have h1 := hbd j
        have hp : u2 j ≤ (2 + Cw) * w j := by dsimp [u2]; rw [show (1 + w j) ^ 2 - 1 = w j * (2 + w j) by ring]; nlinarith
        calc (q : ℝ) * u2 j / ((j : ℝ) + 1) ≤ (q : ℝ) * u2 j := div_le_self (by have := hu2_nn j; positivity) (by linarith [Nat.cast_nonneg (α := ℝ) j])
          _ ≤ (q : ℝ) * ((2 + Cw) * w j) := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg q)
          _ = _ := by dsimp [w]; simp; ring
  refine ⟨Real.exp (∑' j : ℕ, (q : ℝ) * u2 j / ((j : ℝ) + 1)), (Real.exp_pos _).le, fun l => ?_⟩
  have hwt_nn : ∀ σ : Equiv.Perm (FerroWPD.Torus l), 0 ≤ FerroWPD.ewensWt q σ :=
    fun σ => by rw [FerroWPD.ewensWt_eq_pow hq]; positivity
  have hden_pos : 0 < ∑ σ : Equiv.Perm (FerroWPD.Torus l), FerroWPD.ewensWt q σ := by
    rw [FerroWPD.sum_ewensWt_eq hq]; exact mul_pos (by positivity) (by exact_mod_cast FerroWPD.ewensM_pos hq _)
  have hpt : ∀ σ : Equiv.Perm (FerroWPD.Torus l),
      (FerroWPD.G1 t σ) ^ 2 ≤ ∏ i : Fin (FerroWPD.vol l), (1 + u2 i.1) ^ (FerroWPD.cycNum σ (i.1 + 1)) := fun σ => by
    unfold FerroWPD.G1; rw [mul_pow, ← Real.exp_nat_mul]
    have he1 : Real.exp ((2 : ℕ) * -A) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : 0 ≤ A := tsum_nonneg fun j => div_nonneg (hCw (j + 1) (Nat.succ_pos _)).1.le (by positivity)
      push_cast; linarith)
    refine (mul_le_of_le_one_left (sq_nonneg _) he1).trans_eq ?_
    rw [FerroWPD.card_torus, ← Finset.prod_pow, ← Fin.prod_univ_eq_prod_range
      (fun j => ((FerroWPD.htTheta t (j + 1)) ^ (FerroWPD.cycNum σ (j + 1))) ^ 2) (FerroWPD.vol l)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, mul_comm _ 2, pow_mul]; congr 1; dsimp [u2, w]; ring
  have hmono : FerroWPD.ewensE q (fun σ : Equiv.Perm (FerroWPD.Torus l) => (FerroWPD.G1 t σ) ^ 2) ≤
      FerroWPD.ewensE q (fun σ : Equiv.Perm (FerroWPD.Torus l) =>
        ∏ i : Fin (FerroWPD.vol l), (1 + u2 i.1) ^ (FerroWPD.cycNum σ (i.1 + 1))) :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hpt σ) (hwt_nn σ)) hden_pos.le
  refine hmono.trans ((FerroWPD.ewens_prod_pow_le_exp hq (fun i => hu2_nn i.1)).trans (Real.exp_le_exp.mpr ?_))
  simp_rw [Nat.cast_add, Nat.cast_one]
  rw [Fin.sum_univ_eq_sum_range (fun j => (q : ℝ) * u2 j / ((j : ℝ) + 1)) (FerroWPD.vol l)]
  exact hu2_sum.sum_le_tsum _ fun j _ => div_nonneg (mul_nonneg (Nat.cast_nonneg q) (hu2_nn j)) (by positivity)

private lemma wpdl2_L1_converges {q : ℕ} (hq : 1 ≤ q) {β : ℕ → ℝ} {t : ℝ}
    (hβ : ∀ l, 0 < β l) (ht : 0 < t)
    (hlim : Filter.Tendsto (fun l : ℕ => β l / ((l : ℝ) + 3) ^ 2) Filter.atTop (nhds t)) :
    let raw := fun (l : ℕ) (σ : Equiv.Perm (FerroWPD.Torus l)) =>
      ((FerroWPD.vol l).factorial : ℝ) * Real.exp (-3 * (FerroWPD.vol l : ℝ) * β l / 2) *
        ∑' n : ℕ, (β l / 2) ^ n / (n.factorial : ℝ) *
          ∑ e : Fin n → FerroWPD.Torus l × Fin 3, if FerroBridge.net e = σ then (1 : ℝ) else 0
    Filter.Tendsto (fun l : ℕ =>
      FerroWPD.ewensE q (fun σ : Equiv.Perm (FerroWPD.Torus l) =>
        (FerroWPD.symmAvg (raw l) σ - FerroWPD.G1 t σ) ^ 2))
      Filter.atTop (nhds 0) := by
  intro raw
  rw [Metric.tendsto_atTop]; intro ε hε
  have hε9 : 0 < ε / 10 := by linarith
  obtain ⟨K1, hK1⟩ := FerroWPD.spectral_tail_L2 hq hβ ht hlim (ε / 10) hε9
  obtain ⟨K2, hK2⟩ := FerroWPD.ewensE_G1_sub_charlierTrunc_unif hq ht (ε / 10) hε9
  let K := max K1 K2
  have hK1' := hK1 K (le_max_left K1 K2)
  have hproj_lim := FerroWPD.tendsto_ewensE_projK_sub_charlierTrunc_sq (q := q) (K := K) hq ht
    (fun l => FerroWPD.symmAvg (raw l)) (fun a => by
      have hcf : ∀ l : ℕ, FerroWPD.isClassFun (fun σ : Equiv.Perm (FerroWPD.Torus l) =>
          FerroWPD.charlierK (fun i => (a.1 i).1) σ) := fun l τ σ => by
        unfold FerroWPD.charlierK
        refine Finset.prod_congr rfl fun i _ => ?_
        congr 1; unfold FerroWPD.cycNum
        by_cases hj : i.1 + 1 = 0
        · simp [hj]
        · simp only [hj, ↓reduceIte]; congr 1
          refine Finset.card_bij (fun x _ => τ⁻¹ x) ?_ (fun _ _ _ _ h => τ⁻¹.injective h) ?_
          · intro x hx
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hmp : Function.minimalPeriod (τ * σ * τ⁻¹) x = Function.minimalPeriod σ (τ⁻¹ x) := by
              have := FerroWPD.minPer_conj τ σ x
              simpa [Equiv.permCongr_apply] using this
            rw [← hmp, (Finset.mem_filter.mp hx).2]
          · intro y hy
            refine ⟨τ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
            have hmp : Function.minimalPeriod (τ * σ * τ⁻¹) (τ y) = Function.minimalPeriod σ y := by
              have := FerroWPD.minPer_conj τ σ (τ y)
              simpa [Equiv.permCongr_apply] using this
            rw [hmp, (Finset.mem_filter.mp hy).2]
      have heq : ∀ l : ℕ, FerroWPD.ewensE 1 (fun π : Equiv.Perm (FerroWPD.Torus l) =>
          FerroWPD.symmAvg (raw l) π * FerroWPD.charlierK (fun i => (a.1 i).1) π) =
          Real.exp (-3 * (FerroWPD.vol l : ℝ) * β l / 2) *
            ∑' n : ℕ, (β l / 2) ^ n / (n.factorial : ℝ) *
              ∑ e : Fin n → FerroWPD.Torus l × Fin 3, FerroWPD.charlierK (fun i => (a.1 i).1) (FerroPermCmp.netEdge e) :=
        fun l => FerroWPD.ewensE_one_symmAvg_mul (β l) (hcf l)
      simp_rw [heq]
      exact FerroWPD.tendsto_bg_charlierK (fun i => (a.1 i).1) hβ ht hlim)
  have hK3 := (hproj_lim.eventually (gt_mem_nhds hε9)).mono fun _ h => h.le
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp (hK1'.and (hK3.and (Filter.eventually_ge_atTop K)))
  refine ⟨L, fun l hl => ?_⟩
  have ⟨h1, h3, hlK⟩ := hL l hl
  have hvol : K ≤ FerroWPD.vol l := hlK.trans (by
    unfold FerroWPD.vol; exact (Nat.le_add_right l 3).trans (Nat.le_self_pow (by omega) _))
  have h2 : FerroWPD.ewensE q (fun σ : Equiv.Perm (FerroWPD.Torus l) =>
      (FerroWPD.G1 t σ - FerroWPD.charlierTrunc t K σ) ^ 2) ≤ ε / 10 := hK2 K (le_max_right K1 K2) l hvol
  have hwt_nn : ∀ σ : Equiv.Perm (FerroWPD.Torus l), 0 ≤ FerroWPD.ewensWt q σ :=
    fun σ => by rw [FerroWPD.ewensWt_eq_pow hq]; positivity
  have hden_pos : 0 < ∑ σ : Equiv.Perm (FerroWPD.Torus l), FerroWPD.ewensWt q σ := by
    rw [FerroWPD.sum_ewensWt_eq hq]; exact mul_pos (by positivity) (by exact_mod_cast FerroWPD.ewensM_pos hq _)
  have htri : FerroWPD.ewensE q (fun σ : Equiv.Perm (FerroWPD.Torus l) =>
      (FerroWPD.symmAvg (raw l) σ - FerroWPD.G1 t σ) ^ 2) ≤
      3 * FerroWPD.ewensE q (fun σ : Equiv.Perm (FerroWPD.Torus l) =>
        (FerroWPD.symmAvg (raw l) σ - FerroWPD.projK l K (FerroWPD.symmAvg (raw l)) σ) ^ 2) +
      3 * FerroWPD.ewensE q (fun σ : Equiv.Perm (FerroWPD.Torus l) =>
        (FerroWPD.projK l K (FerroWPD.symmAvg (raw l)) σ - FerroWPD.charlierTrunc t K σ) ^ 2) +
      3 * FerroWPD.ewensE q (fun σ : Equiv.Perm (FerroWPD.Torus l) =>
        (FerroWPD.G1 t σ - FerroWPD.charlierTrunc t K σ) ^ 2) := by
    unfold FerroWPD.ewensE
    have hpt : ∀ σ : Equiv.Perm (FerroWPD.Torus l),
        (FerroWPD.symmAvg (raw l) σ - FerroWPD.G1 t σ) ^ 2 ≤
        3 * (FerroWPD.symmAvg (raw l) σ - FerroWPD.projK l K (FerroWPD.symmAvg (raw l)) σ) ^ 2 +
        3 * (FerroWPD.projK l K (FerroWPD.symmAvg (raw l)) σ - FerroWPD.charlierTrunc t K σ) ^ 2 +
        3 * (FerroWPD.G1 t σ - FerroWPD.charlierTrunc t K σ) ^ 2 := fun σ => by
      nlinarith [sq_nonneg ((FerroWPD.symmAvg (raw l) σ - FerroWPD.projK l K (FerroWPD.symmAvg (raw l)) σ) -
          (FerroWPD.projK l K (FerroWPD.symmAvg (raw l)) σ - FerroWPD.charlierTrunc t K σ)),
        sq_nonneg ((FerroWPD.symmAvg (raw l) σ - FerroWPD.projK l K (FerroWPD.symmAvg (raw l)) σ) +
          (FerroWPD.G1 t σ - FerroWPD.charlierTrunc t K σ)),
        sq_nonneg ((FerroWPD.projK l K (FerroWPD.symmAvg (raw l)) σ - FerroWPD.charlierTrunc t K σ) +
          (FerroWPD.G1 t σ - FerroWPD.charlierTrunc t K σ))]
    calc (∑ σ, FerroWPD.ewensWt q σ * _) / ∑ σ, FerroWPD.ewensWt q σ
        ≤ (∑ σ, FerroWPD.ewensWt q σ * (3 * _ + 3 * _ + 3 * _)) / ∑ σ, FerroWPD.ewensWt q σ :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hpt σ) (hwt_nn σ)) hden_pos.le
      _ = _ := by
          simp_rw [mul_add, Finset.sum_add_distrib, add_div, mul_left_comm (FerroWPD.ewensWt q _), ← Finset.mul_sum, mul_div_assoc]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by unfold FerroWPD.ewensE; exact div_nonneg (Finset.sum_nonneg fun σ _ => mul_nonneg (hwt_nn σ) (sq_nonneg _)) hden_pos.le)]
  linarith

private lemma wpdl2_L_mean {q : ℕ} (hq : 1 ≤ q) {t : ℝ} (ht : 0 < t)
    (L : (l : ℕ) → Equiv.Perm (FerroWPD.Torus l) → ℝ)
    (hL1 : Filter.Tendsto (fun l : ℕ => FerroWPD.ewensE q (fun σ => (L l σ - FerroWPD.G1 t σ) ^ 2))
      Filter.atTop (nhds 0)) :
    let A : ℝ := ∑' j : ℕ, (FerroWPD.htTheta t (j + 1) - 1) / ((j : ℝ) + 1)
    Filter.Tendsto (fun l : ℕ => FerroWPD.ewensE q (L l)) Filter.atTop
      (nhds (Real.exp (((q : ℝ) - 1) * A))) := by
  intro A
  have hG1_mean : Filter.Tendsto (fun l : ℕ => FerroWPD.ewensE q (fun σ : Equiv.Perm (FerroWPD.Torus l) => FerroWPD.G1 t σ))
      Filter.atTop (nhds (Real.exp (((q : ℝ) - 1) * A))) := FerroWPD.tendsto_ewensE_G1 hq ht
  have hdiff0 : Filter.Tendsto (fun l : ℕ => FerroWPD.ewensE q (L l) - FerroWPD.ewensE q (fun σ : Equiv.Perm (FerroWPD.Torus l) => FerroWPD.G1 t σ))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' (Filter.Eventually.of_forall fun l => ?_)
      (by simpa using (Real.continuous_sqrt.tendsto 0).comp hL1)
    rw [Real.norm_eq_abs]
    have hwt_nn : ∀ σ : Equiv.Perm (FerroWPD.Torus l), 0 ≤ FerroWPD.ewensWt q σ :=
      fun σ => by rw [FerroWPD.ewensWt_eq_pow hq]; positivity
    have hden_pos : 0 < ∑ σ : Equiv.Perm (FerroWPD.Torus l), FerroWPD.ewensWt q σ := by
      rw [FerroWPD.sum_ewensWt_eq hq]; exact mul_pos (by positivity) (by exact_mod_cast FerroWPD.ewensM_pos hq _)
    have hsub : FerroWPD.ewensE q (L l) - FerroWPD.ewensE q (fun σ : Equiv.Perm (FerroWPD.Torus l) => FerroWPD.G1 t σ) =
        FerroWPD.ewensE q (fun σ : Equiv.Perm (FerroWPD.Torus l) => L l σ - FerroWPD.G1 t σ) := by
      unfold FerroWPD.ewensE; simp_rw [mul_sub, Finset.sum_sub_distrib, sub_div]
    rw [hsub]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun σ : Equiv.Perm (FerroWPD.Torus l) => Real.sqrt (FerroWPD.ewensWt q σ))
      (fun σ : Equiv.Perm (FerroWPD.Torus l) => Real.sqrt (FerroWPD.ewensWt q σ) * (L l σ - FerroWPD.G1 t σ))
    have hl : ∑ σ : Equiv.Perm (FerroWPD.Torus l),
        Real.sqrt (FerroWPD.ewensWt q σ) * (Real.sqrt (FerroWPD.ewensWt q σ) * (L l σ - FerroWPD.G1 t σ)) =
        ∑ σ, FerroWPD.ewensWt q σ * (L l σ - FerroWPD.G1 t σ) :=
      Finset.sum_congr rfl fun σ _ => by
        rw [← mul_assoc, Real.mul_self_sqrt (hwt_nn σ)]
    have hr1 : ∑ σ : Equiv.Perm (FerroWPD.Torus l), Real.sqrt (FerroWPD.ewensWt q σ) ^ 2 = ∑ σ, FerroWPD.ewensWt q σ :=
      Finset.sum_congr rfl fun σ _ => Real.sq_sqrt (hwt_nn σ)
    have hr2 : ∑ σ : Equiv.Perm (FerroWPD.Torus l), (Real.sqrt (FerroWPD.ewensWt q σ) * (L l σ - FerroWPD.G1 t σ)) ^ 2 =
        ∑ σ, FerroWPD.ewensWt q σ * (L l σ - FerroWPD.G1 t σ) ^ 2 :=
      Finset.sum_congr rfl fun σ _ => by rw [mul_pow, Real.sq_sqrt (hwt_nn σ)]
    rw [hl, hr1, hr2] at hcs
    refine abs_le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    dsimp only [Function.comp_apply]
    rw [Real.sq_sqrt (by unfold FerroWPD.ewensE; exact div_nonneg (Finset.sum_nonneg fun σ _ => mul_nonneg (hwt_nn σ) (sq_nonneg _)) hden_pos.le)]
    unfold FerroWPD.ewensE; rw [div_pow]
    calc (∑ σ, FerroWPD.ewensWt q σ * (L l σ - FerroWPD.G1 t σ)) ^ 2 / (∑ σ, FerroWPD.ewensWt q σ) ^ 2
        ≤ ((∑ σ, FerroWPD.ewensWt q σ) * ∑ σ, FerroWPD.ewensWt q σ * (L l σ - FerroWPD.G1 t σ) ^ 2) / (∑ σ, FerroWPD.ewensWt q σ) ^ 2 :=
          div_le_div_of_nonneg_right hcs (sq_nonneg _)
      _ = _ := by field_simp [hden_pos.ne']
  simpa using hdiff0.add hG1_mean

private lemma wpdl2_final {q : ℕ} (hq : 1 ≤ q) {t : ℝ} (ht : 0 < t)
    (L : (l : ℕ) → Equiv.Perm (FerroWPD.Torus l) → ℝ)
    (hL1 : Filter.Tendsto (fun l : ℕ => FerroWPD.ewensE q (fun σ => (L l σ - FerroWPD.G1 t σ) ^ 2))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun l : ℕ =>
      FerroWPD.ewensE q (fun σ : Equiv.Perm (FerroWPD.Torus l) => (L l σ / FerroWPD.ewensE q (L l) - FerroWPD.Gq q t σ) ^ 2))
      Filter.atTop (nhds 0) := by
  let A : ℝ := ∑' j : ℕ, (FerroWPD.htTheta t (j + 1) - 1) / ((j : ℝ) + 1)
  let mStar : ℝ := Real.exp (((q : ℝ) - 1) * A)
  have hmStar_pos : 0 < mStar := Real.exp_pos _
  have hL_mean : Filter.Tendsto (fun l : ℕ => FerroWPD.ewensE q (L l)) Filter.atTop (nhds mStar) :=
    wpdl2_L_mean hq ht L hL1
  obtain ⟨B, _, hB⟩ := wpdl2_G1_sq_bd hq ht
  have hbd : ∀ l : ℕ, FerroWPD.ewensE q (fun σ : Equiv.Perm (FerroWPD.Torus l) =>
      (L l σ / FerroWPD.ewensE q (L l) - FerroWPD.Gq q t σ) ^ 2) ≤
      2 * (FerroWPD.ewensE q (L l))⁻¹ ^ 2 * FerroWPD.ewensE q (fun σ => (L l σ - FerroWPD.G1 t σ) ^ 2) +
      2 * ((FerroWPD.ewensE q (L l))⁻¹ - mStar⁻¹) ^ 2 * B := fun l => by
    have hpt : ∀ σ : Equiv.Perm (FerroWPD.Torus l),
        (L l σ / FerroWPD.ewensE q (L l) - FerroWPD.Gq q t σ) ^ 2 ≤
        2 * (FerroWPD.ewensE q (L l))⁻¹ ^ 2 * (L l σ - FerroWPD.G1 t σ) ^ 2 +
        2 * ((FerroWPD.ewensE q (L l))⁻¹ - mStar⁻¹) ^ 2 * (FerroWPD.G1 t σ) ^ 2 := fun σ => by
      rw [FerroWPD.Gq_eq_mul_G1, show Real.exp (-((q : ℝ) - 1) * A) = mStar⁻¹ by
        dsimp [mStar]; rw [← Real.exp_neg]; congr 1; ring]
      rw [div_eq_inv_mul, show (FerroWPD.ewensE q (L l))⁻¹ * L l σ - mStar⁻¹ * FerroWPD.G1 t σ =
        (FerroWPD.ewensE q (L l))⁻¹ * (L l σ - FerroWPD.G1 t σ) +
          ((FerroWPD.ewensE q (L l))⁻¹ - mStar⁻¹) * FerroWPD.G1 t σ by ring]
      nlinarith [sq_nonneg ((FerroWPD.ewensE q (L l))⁻¹ * (L l σ - FerroWPD.G1 t σ) -
        ((FerroWPD.ewensE q (L l))⁻¹ - mStar⁻¹) * FerroWPD.G1 t σ)]
    have h1 := ewensE_le_two_mul hq (2 * (FerroWPD.ewensE q (L l))⁻¹ ^ 2) (2 * ((FerroWPD.ewensE q (L l))⁻¹ - mStar⁻¹) ^ 2)
      _ _ _ hpt
    exact h1.trans (by nlinarith [hB l, sq_nonneg ((FerroWPD.ewensE q (L l))⁻¹ - mStar⁻¹)])
  have hinv := hL_mean.inv₀ hmStar_pos.ne'
  have hrhs : Filter.Tendsto (fun l : ℕ =>
      2 * (FerroWPD.ewensE q (L l))⁻¹ ^ 2 * FerroWPD.ewensE q (fun σ : Equiv.Perm (FerroWPD.Torus l) => (L l σ - FerroWPD.G1 t σ) ^ 2) +
      2 * ((FerroWPD.ewensE q (L l))⁻¹ - mStar⁻¹) ^ 2 * B) Filter.atTop (nhds 0) := by
    have ht1 := ((tendsto_const_nhds (x := (2 : ℝ))).mul (hinv.pow 2)).mul hL1
    have ht2 := ((tendsto_const_nhds (x := (2 : ℝ))).mul ((hinv.sub (tendsto_const_nhds (x := mStar⁻¹))).pow 2)).mul (tendsto_const_nhds (x := B))
    simpa using ht1.add ht2
  refine squeeze_zero (fun l => by
    have hwt_nn : ∀ σ : Equiv.Perm (FerroWPD.Torus l), 0 ≤ FerroWPD.ewensWt q σ :=
      fun σ => by rw [FerroWPD.ewensWt_eq_pow hq]; positivity
    have hden_pos : 0 < ∑ σ : Equiv.Perm (FerroWPD.Torus l), FerroWPD.ewensWt q σ := by
      rw [FerroWPD.sum_ewensWt_eq hq]; exact mul_pos (by positivity) (by exact_mod_cast FerroWPD.ewensM_pos hq _)
    exact div_nonneg (Finset.sum_nonneg fun σ _ => mul_nonneg (hwt_nn σ) (sq_nonneg _)) hden_pos.le) hbd hrhs

theorem Conjectures.EdgePublic.FerroWholePartitionDensityL2 : (by
  classical
  exact (let X := fun l : ℕ => Fin 3 → ZMod (l+3)
let E := fun l : ℕ => X l × Fin 3
let V := fun l : ℕ => (l+3)^3
let tip := fun {l : ℕ} (e : E l) => fun i : Fin 3 => e.1 i + if i=e.2 then 1 else 0
let net := fun {l n : ℕ} (e : Fin n → E l) =>
 (List.finRange n).foldl (fun (a : Equiv.Perm (X l)) i => a.trans (Equiv.swap (e i).1 (tip (e i)))) 1
let len := fun {l : ℕ} (σ : Equiv.Perm (X l)) (x : X l) =>
 ((List.range (V l+1)).filter (fun j => decide (0<j ∧ (σ^j) x = x))).headD 0
let wt := fun {l : ℕ} (h : ℝ) (σ : Equiv.Perm (X l)) =>
 ∏ x, (2*Real.cosh (h*(len σ x:ℝ)/2))^((1:ℝ)/len σ x)
let tot := fun (l : ℕ) (β : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 ∑' n : ℕ, (β/2)^n/(n.factorial:ℝ)*(∑ e : Fin n → E l, f (net e))
let av := fun (l : ℕ) (β h : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 tot l β (fun σ => wt h σ*f σ)/tot l β (wt h)

let R := fun l : ℕ => (l:ℝ)+3
let gap := fun l => 1-Real.cos (2*Real.pi/R l)
let bg := fun (l : ℕ) (t : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 Real.exp (-3*(V l:ℝ)*t/2)*tot l t f
let Z := fun l t => bg l t (wt 0)

let weight := fun {l : ℕ} (q : ℕ) (σ : Equiv.Perm (X l)) =>
 ∏ x, (q:ℝ)^((1:ℝ)/len σ x)

let modes := Fin 3 → ℤ
let energy := fun x : modes => 2*Real.pi^2*(∑ i, (x i:ℝ)^2)
let ht := fun (t : ℝ) (j : ℕ) => ∑' k : modes, Real.exp (-t*j*energy k)
∀ (β : ℕ → ℝ) (t : ℝ), (∀ l, 0 < β l) → 0 < t →
 Filter.Tendsto (fun l => β l/R l^2) Filter.atTop (nhds t) →
∀ q : ℕ, 1 ≤ q →
let cyc := fun {l : ℕ} (σ : Equiv.Perm (X l)) (j : ℕ) =>
 ((Finset.univ.filter (fun x => len σ x = j)).card:ℝ)/j
let Q := fun l (f : Equiv.Perm (X l) → ℝ) =>
 (∑ σ, weight q σ*f σ)/(∑ σ : Equiv.Perm (X l), weight q σ)
let raw := fun l (σ : Equiv.Perm (X l)) =>
 ((V l).factorial:ℝ)*bg l (β l) (fun τ => if τ=σ then 1 else 0)
let L := fun l (σ : Equiv.Perm (X l)) =>
 (∑ τ : Equiv.Perm (X l), raw l (τ*σ*τ⁻¹))/((V l).factorial:ℝ)
let A := ∑' j : ℕ, (ht t (j+1)-1)/((j:ℝ)+1)
let G := fun l (σ : Equiv.Perm (X l)) =>
 Real.exp (-(q:ℝ)*A)*∏ j ∈ Finset.range (V l), (ht t (j+1))^(cyc σ (j+1))
Filter.Tendsto (fun l => Q l (fun σ =>
 (L l σ/Q l (L l)-G l σ)^2)) Filter.atTop (nhds 0))) := by
  classical
  intro X E V tip net len wt tot av R gap bg Z weight modes energy ht_f
  intro β t hβ ht hlim q hq cyc Q raw' L' A' G'
  dsimp only [X, E, V, tip, net, len, wt, tot, av, R, gap, bg, Z, weight, modes, energy, ht_f,
    cyc, Q, raw', L', A', G']
  let raw := fun (l : ℕ) (σ : Equiv.Perm (FerroWPD.Torus l)) =>
    ((FerroWPD.vol l).factorial : ℝ) * Real.exp (-3 * (FerroWPD.vol l : ℝ) * β l / 2) *
      ∑' n : ℕ, (β l / 2) ^ n / (n.factorial : ℝ) *
        ∑ e : Fin n → FerroWPD.Torus l × Fin 3, if FerroBridge.net e = σ then (1 : ℝ) else 0
  let L := fun (l : ℕ) => FerroWPD.symmAvg (raw l)
  let A : ℝ := ∑' j : ℕ, (FerroWPD.htTheta t (j + 1) - 1) / ((j : ℝ) + 1)
  -- Match every template definition with `FerroWPD.*`!
  have hQ_eq : ∀ l (f : Equiv.Perm (FerroWPD.Torus l) → ℝ),
      (∑ σ, (∏ x, (q : ℝ) ^ ((1 : ℝ) / ((List.range ((l + 3) ^ 3 + 1)).filter (fun j => decide (0 < j ∧ (σ ^ j) x = x))).headD 0)) * f σ) /
      (∑ σ : Equiv.Perm (FerroWPD.Torus l), ∏ x, (q : ℝ) ^ ((1 : ℝ) / ((List.range ((l + 3) ^ 3 + 1)).filter (fun j => decide (0 < j ∧ (σ ^ j) x = x))).headD 0)) =
      FerroWPD.ewensE q f := fun l f => by
    unfold FerroWPD.ewensE FerroWPD.ewensWt FerroWPD.cycLen
    simp_rw [FerroWPD.card_torus, FerroWPD.vol]
  have hG_eq : ∀ l (σ : Equiv.Perm (FerroWPD.Torus l)),
      Real.exp (-(q : ℝ) * A) * ∏ j ∈ Finset.range ((l + 3) ^ 3),
        (FerroWPD.htTheta t (j + 1)) ^ ((((Finset.univ.filter (fun x =>
          ((List.range ((l + 3) ^ 3 + 1)).filter (fun k => decide (0 < k ∧ (σ ^ k) x = x))).headD 0 = j + 1)).card : ℝ)) / ((j + 1 : ℕ) : ℝ)) =
      FerroWPD.Gq q t σ := fun l σ => by
    unfold FerroWPD.Gq
    rw [FerroWPD.card_torus, FerroWPD.vol]
    congr 1; refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Real.rpow_natCast, ← FerroWPD.cycNumR_eq_cycNum σ (Nat.succ_pos j)]
    unfold FerroWPD.cycNumR FerroWPD.cycLen
    rw [FerroWPD.card_torus, FerroWPD.vol]
  have hL1 : Filter.Tendsto (fun l : ℕ => FerroWPD.ewensE q (fun σ => (L l σ - FerroWPD.G1 t σ) ^ 2))
      Filter.atTop (nhds 0) := wpdl2_L1_converges hq hβ ht hlim
  have hfinal := wpdl2_final hq ht L hL1
  refine hfinal.congr fun l => ?_
  have hQeq := hQ_eq l (L l)
  have hht_eq : ∀ j : ℕ, FerroWPD.htTheta t (j + 1) =
      ∑' k : Fin 3 → ℤ, Real.exp (-t * ((j + 1 : ℕ) : ℝ) * (2 * Real.pi ^ 2 * ∑ i : Fin 3, (k i : ℝ) ^ 2)) :=
    fun _ => rfl
  have hraw_eq : ∀ σ : Equiv.Perm (FerroWPD.Torus l),
      L l σ = (∑ τ : Equiv.Perm (FerroWPD.Torus l),
        (((l + 3) ^ 3).factorial : ℝ) * (Real.exp (-3 * (((l + 3) ^ 3 : ℕ) : ℝ) * β l / 2) *
          ∑' n : ℕ, (β l / 2) ^ n / (n.factorial : ℝ) *
            ∑ e : Fin n → (Fin 3 → ZMod (l + 3)) × Fin 3,
              if List.foldl (fun (a : Equiv.Perm (Fin 3 → ZMod (l + 3))) i => Equiv.trans a (Equiv.swap (e i).1 fun i_1 => (e i).1 i_1 + if i_1 = (e i).2 then 1 else 0)) 1 (List.finRange n) = τ * σ * τ⁻¹ then 1 else 0)) /
        (((l + 3) ^ 3).factorial : ℝ) := fun σ => by
    unfold L raw FerroWPD.symmAvg
    rw [FerroWPD.card_torus]
    simp only [FerroWPD.vol]
    refine congrArg (fun x : ℝ => x / (((l + 3) ^ 3).factorial : ℝ)) ?_
    refine Fintype.sum_congr _ _ fun τ => ?_
    rw [mul_assoc]
    refine congrArg (fun x : ℝ => (((l + 3) ^ 3).factorial : ℝ) * x) ?_
    refine congrArg (fun x : ℝ => Real.exp (-3 * (((l + 3) ^ 3 : ℕ) : ℝ) * β l / 2) * x) ?_
    refine tsum_congr fun n => ?_
    refine congrArg (fun x : ℝ => (β l / 2) ^ n / (n.factorial : ℝ) * x) ?_
    refine Fintype.sum_congr _ _ fun e => ?_
    have hnet : FerroBridge.net e =
        List.foldl (fun (a : Equiv.Perm (Fin 3 → ZMod (l + 3))) i =>
          Equiv.trans a (Equiv.swap (e i).1 fun i_1 => (e i).1 i_1 + if i_1 = (e i).2 then 1 else 0)) 1 (List.finRange n) := rfl
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd (hnet ▸ h1) h2
    · exact absurd (hnet.symm ▸ h3) h1
    · rfl
  have hL_fun : L l = fun σ => (∑ τ : Equiv.Perm (FerroWPD.Torus l),
      (((l + 3) ^ 3).factorial : ℝ) * (Real.exp (-3 * (((l + 3) ^ 3 : ℕ) : ℝ) * β l / 2) *
        ∑' n : ℕ, (β l / 2) ^ n / (n.factorial : ℝ) *
          ∑ e : Fin n → (Fin 3 → ZMod (l + 3)) × Fin 3,
            if List.foldl (fun (a : Equiv.Perm (Fin 3 → ZMod (l + 3))) i => Equiv.trans a (Equiv.swap (e i).1 fun i_1 => (e i).1 i_1 + if i_1 = (e i).2 then 1 else 0)) 1 (List.finRange n) = τ * σ * τ⁻¹ then 1 else 0)) /
      (((l + 3) ^ 3).factorial : ℝ) := funext hraw_eq
  rw [hQ_eq l, ← hQeq]
  apply congrArg (FerroWPD.ewensE q)
  funext σ
  rw [← hG_eq l σ, hL_fun]
  dsimp only [A]
  simp_rw [hht_eq]
