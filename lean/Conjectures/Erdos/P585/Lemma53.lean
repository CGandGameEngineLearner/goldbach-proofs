import Mathlib
import Conjectures.Erdos.P585.K44
import Conjectures.Erdos.P585.Spec
import Conjectures.Erdos.P585.ProbFoundations
import Conjectures.Erdos.P585.HoffmanRounding
import Conjectures.Erdos.P585.Conc43
import Conjectures.Erdos.P585.SpectralBridge
import Conjectures.Erdos.P585.Lemma51
import Conjectures.Erdos.P585.Lemma52
import Conjectures.Erdos.P585.Lemma53Helpers

/-!
# Section 5 Lemma 5.3 (Balancing) for Erdos Problem 585 (`2612.05410v1`)

This module proves **Section 5, Lemma 5.3 (`lemma53_main : Spec.Prop_Lemma53`, fully unconditional)**:
given a nearly `D`-regular bipartite graph `H` satisfying `ConditionP H C_P T`, `SatisfiesCycleCond`,
and extra row constraints `extraRows`, there exists a nonempty induced vertex subset `W ⊆ V`
preserving `ConditionP` (with `C_P' = 2 * C_P`), satisfying `ConditionB` with
`γ = C_53 * ρ * Real.log D`, losing at most `4ρ` of every neighborhood and extra row, and satisfying
`∑_{x ∉ W} localDirichlet H x g ≤ 8 * ρ * dirichletEnergy H g` for all `g ∈ Spec.spectralSubspace H ν`.
-/

namespace Conjectures.Erdos.P585

open scoped BigOperators

/-! ## Section 3: Unconditional Section 5 Lemma 5.3 (`lemma53_main`) -/

/-- Chebyshev bound for the signed imbalance `∑ x, partSign L x * X x ω` of a locally dependent
`[0, 1]`-valued random vector `X` with exact balanced marginals `E[X x] = p x` and
`∑ x, partSign L x * p x = 0`. -/
private lemma lemma53_chebyshev_imbalance {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {L : Set V} [DecidablePred (· ∈ L)]
    {Ω₀ : V → Type} [∀ u, Fintype (Ω₀ u)] [∀ u, DecidableEq (Ω₀ u)]
    (Q : ∀ u, FinProbSpace (Ω₀ u))
    (rowSupp : V → Finset V) (X : V → (∀ u, Ω₀ u) → ℝ) (p : V → ℝ) {D : ℝ} (_hD_nn : 0 ≤ D)
    (hdep : ∀ x : V, ((Finset.univ.filter (fun y : V =>
      y ≠ x ∧ (rowSupp x ∩ rowSupp y).Nonempty)).card : ℝ) ≤ D ^ (30 : ℕ))
    (hX_supp : ∀ x ω₁ ω₂, (∀ u ∈ rowSupp x, ω₁ u = ω₂ u) → X x ω₁ = X x ω₂)
    (hX_mean : ∀ x : V, (FinProbSpace.pi Q).expect (X x) = p x)
    (hX01 : ∀ x ω, 0 ≤ X x ω ∧ X x ω ≤ 1)
    (hp01 : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    (hp_bal : ∑ x : V, partSign L x * p x = 0) :
    let P := FinProbSpace.pi Q
    let M_imb : ℝ := Real.sqrt (8 * (D ^ (30 : ℕ) + 1) * (Fintype.card V : ℝ))
    P.prob (Finset.univ.filter (fun ω => M_imb ≤ |∑ x : V, partSign L x * X x ω|)) < 1 / 4 := by
  intro P M_imb
  have hM_imb_pos : 0 < M_imb := Real.sqrt_pos.mpr
    (mul_pos (by positivity) (Nat.cast_pos.mpr Fintype.card_pos))
  have hshift : ∀ ω : ∀ u, Ω₀ u,
      ∑ x : V, partSign L x * X x ω = ∑ x : V, partSign L x * (X x ω - p x) := fun ω => by
    have h1 : ∑ x : V, partSign L x * (X x ω - p x) =
        (∑ x : V, partSign L x * X x ω) - ∑ x : V, partSign L x * p x := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [h1, hp_bal, sub_zero]
  have hvar : P.expect (fun ω => (∑ x : V, partSign L x * (X x ω - p x)) ^ 2) ≤
      (D ^ (30 : ℕ) + 1) * (Fintype.card V : ℝ) := by
    have hexp : ∀ ω, (∑ x : V, partSign L x * (X x ω - p x)) ^ 2 =
        ∑ x : V, ∑ y : V, (partSign L x * partSign L y) * ((X x ω - p x) * (X y ω - p y)) := fun ω => by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
    simp_rw [hexp, P.expect_sum, P.expect_smul]
    have hrow_sum : ∀ x : V,
        ∑ y : V, (partSign L x * partSign L y) *
          P.expect (fun ω => (X x ω - p x) * (X y ω - p y)) ≤ D ^ (30 : ℕ) + 1 := by
      intro x
      let near : Finset V := insert x (Finset.univ.filter (fun y : V =>
        y ≠ x ∧ (rowSupp x ∩ rowSupp y).Nonempty))
      have hsum_near :
          ∑ y : V, (partSign L x * partSign L y) *
            P.expect (fun ω => (X x ω - p x) * (X y ω - p y)) =
          ∑ y ∈ near, (partSign L x * partSign L y) *
            P.expect (fun ω => (X x ω - p x) * (X y ω - p y)) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ near) fun y _ hy_not => ?_
        have hne : y ≠ x := fun h => hy_not (by subst h; exact Finset.mem_insert_self _ _)
        have hdisj : Disjoint (rowSupp x) (rowSupp y) := by
          rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
          intro hne_i
          exact hy_not (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hne, hne_i⟩))
        rw [FinProbSpace.pi_expect_mul_of_disjoint_support Q hdisj
          (fun ω₁ ω₂ heq => by rw [hX_supp x ω₁ ω₂ heq])
          (fun ω₁ ω₂ heq => by rw [hX_supp y ω₁ ω₂ heq]),
          P.expect_sub, hX_mean x, P.expect_const, sub_self, zero_mul, mul_zero]
      rw [hsum_near]
      have hpt1 : ∀ y ∈ near, (partSign L x * partSign L y) *
          P.expect (fun ω => (X x ω - p x) * (X y ω - p y)) ≤ 1 := by
        intro y _
        have hsign_le : |partSign L x * partSign L y| = 1 := by
          rw [abs_mul]; unfold partSign; split_ifs <;> norm_num
        have hE_le : |P.expect (fun ω => (X x ω - p x) * (X y ω - p y))| ≤ 1 := by
          unfold FinProbSpace.expect
          calc |∑ ω, P.w ω * ((X x ω - p x) * (X y ω - p y))|
              ≤ ∑ ω, |P.w ω * ((X x ω - p x) * (X y ω - p y))| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ ω, P.w ω := by
                refine Finset.sum_le_sum fun ω _ => ?_
                rw [abs_mul, abs_of_nonneg (P.w_nonneg ω), abs_mul]
                have hbnd : ∀ v : V, |X v ω - p v| ≤ 1 := fun v => by
                  rw [abs_le]
                  constructor <;> linarith only [(hX01 v ω).1, (hX01 v ω).2, (hp01 v).1, (hp01 v).2]
                have hmul1 : |X x ω - p x| * |X y ω - p y| ≤ 1 := by
                  have ha := hbnd x
                  have hb := hbnd y
                  have ha0 := abs_nonneg (X x ω - p x)
                  have hb0 := abs_nonneg (X y ω - p y)
                  nlinarith only [ha, hb, ha0, hb0]
                have hw0 := P.w_nonneg ω
                nlinarith only [hw0, hmul1]
            _ = 1 := P.sum_w
        have hprod : |(partSign L x * partSign L y) *
            P.expect (fun ω => (X x ω - p x) * (X y ω - p y))| ≤ 1 := by
          rw [abs_mul, hsign_le, one_mul]; exact hE_le
        exact (abs_le.mp hprod).2
      have hnear_card : (near.card : ℝ) ≤ D ^ (30 : ℕ) + 1 := by
        have h1 : near.card ≤ 1 + (Finset.univ.filter (fun y : V =>
            y ≠ x ∧ (rowSupp x ∩ rowSupp y).Nonempty)).card :=
          le_trans (Finset.card_insert_le _ _) (by omega)
        have h1r : (near.card : ℝ) ≤ 1 + ((Finset.univ.filter (fun y : V =>
            y ≠ x ∧ (rowSupp x ∩ rowSupp y).Nonempty)).card : ℝ) := by exact_mod_cast h1
        linarith only [h1r, hdep x]
      calc ∑ y ∈ near, (partSign L x * partSign L y) *
            P.expect (fun ω => (X x ω - p x) * (X y ω - p y))
          ≤ ∑ _y ∈ near, (1 : ℝ) := Finset.sum_le_sum hpt1
        _ = (near.card : ℝ) := by simp
        _ ≤ D ^ (30 : ℕ) + 1 := hnear_card
    calc ∑ x : V, ∑ y : V, (partSign L x * partSign L y) *
          P.expect (fun ω => (X x ω - p x) * (X y ω - p y))
        ≤ ∑ _x : V, (D ^ (30 : ℕ) + 1) := Finset.sum_le_sum fun x _ => hrow_sum x
      _ = (D ^ (30 : ℕ) + 1) * (Fintype.card V : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hsub_markov : Finset.univ.filter (fun ω => M_imb ≤ |∑ x : V, partSign L x * X x ω|) ⊆
      Finset.univ.filter (fun ω => M_imb ^ 2 ≤ (∑ x : V, partSign L x * (X x ω - p x)) ^ 2) := by
    intro ω hω
    have hge := (Finset.mem_filter.mp hω).2
    rw [hshift ω] at hge
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hsq := pow_le_pow_left₀ hM_imb_pos.le hge 2
    rwa [sq_abs] at hsq
  have hmark := P.markov_ineq (X := fun ω => (∑ x : V, partSign L x * (X x ω - p x)) ^ 2)
    (t := M_imb ^ 2) (fun _ => sq_nonneg _) (sq_pos_of_pos hM_imb_pos)
  have hM2_eq : M_imb ^ 2 = 8 * (D ^ (30 : ℕ) + 1) * (Fintype.card V : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hdiv_le : ((D ^ (30 : ℕ) + 1) * (Fintype.card V : ℝ)) / M_imb ^ 2 = 1 / 8 := by
    rw [hM2_eq]
    have hV_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hD_ne : D ^ (30 : ℕ) + 1 ≠ 0 := by positivity
    field_simp [hV_ne, hD_ne]
  calc P.prob (Finset.univ.filter (fun ω => M_imb ≤ |∑ x : V, partSign L x * X x ω|))
      ≤ P.prob (Finset.univ.filter (fun ω => M_imb ^ 2 ≤ (∑ x : V, partSign L x * (X x ω - p x)) ^ 2)) :=
        P.prob_mono hsub_markov
    _ ≤ P.expect (fun ω => (∑ x : V, partSign L x * (X x ω - p x)) ^ 2) / M_imb ^ 2 := hmark
    _ ≤ ((D ^ (30 : ℕ) + 1) * (Fintype.card V : ℝ)) / M_imb ^ 2 :=
        div_le_div_of_nonneg_right hvar (sq_nonneg M_imb)
    _ = 1 / 8 := hdiv_le
    _ < 1 / 4 := by norm_num

/-- Greedy separation cardinality budget for `Lemma53`: combines `ball_growth_five_halves`
with the Chebyshev imbalance bound `k_exc < M_imb` and `|V| ≤ 16 * |Side|`. -/
private lemma lemma53_sep_budget {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    {L R : Set V} {r : ℕ} (bp : BlockPartition H L R r) (hr1 : 1 ≤ r)
    {D M_g T : ℝ} (_hD_nn : 0 ≤ D) (hT2 : 2 ≤ T) (hlogT_ge1 : 1 ≤ Real.log T)
    (hcyc : bp.SatisfiesCycleCond (Nat.ceil (M_g * Real.log T)))
    (hmin_5r : ∀ x : V, 5 * r ≤ H.degree x)
    (Δ_H K_ext k_exc sideCard : ℕ)
    (hMg3 : 3 ≤ M_g)
    (hMg_sep : 3 * (((Nat.ceil (400 * Real.log ((Δ_H + 1 : ℕ) : ℝ)) + 4 : ℕ) : ℝ) + 4) /
        Real.log (5 / 2 : ℝ) + 6 ≤ M_g)
    (hC_sep : 8192 * (D ^ (30 : ℕ) + 1) *
        (2 * Real.exp (4 * Real.log ((Δ_H + 1 : ℕ) : ℝ)) + (K_ext : ℝ)) ^ 2 + 2 ≤ T)
    (hSide_large : (Fintype.card V : ℝ) ≤ 16 * (sideCard : ℝ))
    (hk_lt_Mimb : (k_exc : ℝ) < Real.sqrt (8 * (D ^ (30 : ℕ) + 1) * (Fintype.card V : ℝ))) :
    k_exc * ((Δ_H + 1) ^ (2 * Nat.ceil (100 * Real.log T) + 2) + K_ext) < sideCard := by
  let L_sep : ℝ := Real.log ((Δ_H + 1 : ℕ) : ℝ)
  let A_sep : ℕ := Nat.ceil (400 * L_sep) + 4
  let C_sep : ℝ := 8192 * (D ^ (30 : ℕ) + 1) * (2 * Real.exp (4 * L_sep) + (K_ext : ℝ)) ^ 2
  let j : ℕ := Nat.ceil (100 * Real.log T)
  let M_imb : ℝ := Real.sqrt (8 * (D ^ (30 : ℕ) + 1) * (Fintype.card V : ℝ))
  have hT_pos : 0 < T := by linarith only [hT2]
  have hT1 : 1 ≤ T := by linarith only [hT2]
  have hlogT_pos : 0 < Real.log T := by linarith only [hlogT_ge1]
  have hlog52_pos : 0 < Real.log (5 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hLsep_nn : 0 ≤ L_sep := Real.log_nonneg (by exact_mod_cast Nat.succ_pos Δ_H)
  have hj_le : (j : ℝ) ≤ 100 * Real.log T + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  let k_ball : ℕ := Nat.floor (M_g * Real.log T / 3)
  have h2k1 : 2 * k_ball + 1 ≤ Nat.ceil (M_g * Real.log T) := by
    have hfl : (k_ball : ℝ) ≤ M_g * Real.log T / 3 := Nat.floor_le (by nlinarith only [hMg3, hlogT_pos])
    have h1 : ((2 * k_ball + 1 : ℕ) : ℝ) ≤ M_g * Real.log T := by
      push_cast; nlinarith only [hfl, hMg3, hlogT_ge1]
    exact_mod_cast le_trans h1 (Nat.le_ceil _)
  have hV_lb : T ^ (A_sep + 2) ≤ (Fintype.card V : ℝ) := by
    have hgrow := ball_growth_five_halves bp hr1 hcyc hmin_5r k_ball h2k1
    have h52_eq : (5 / 2 : ℝ) ^ k_ball = Real.exp ((k_ball : ℝ) * Real.log (5 / 2 : ℝ)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 5 / 2)]
    have hk_ge : M_g * Real.log T / 3 - 1 ≤ (k_ball : ℝ) := (Nat.sub_one_lt_floor _).le
    have harg : (((A_sep + 2 : ℕ) : ℝ)) * Real.log T ≤ (k_ball : ℝ) * Real.log (5 / 2 : ℝ) := by
      have h1 : ((A_sep : ℝ) + 4) * Real.log T + 2 * Real.log (5 / 2 : ℝ) * Real.log T ≤
          (M_g * Real.log T / 3) * Real.log (5 / 2 : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hMg_sep hlog52_pos.le
        have hsimp : (3 * ((A_sep : ℝ) + 4) / Real.log (5 / 2 : ℝ) + 6) * Real.log (5 / 2 : ℝ) =
            3 * ((A_sep : ℝ) + 4) + 6 * Real.log (5 / 2 : ℝ) := by
          field_simp [ne_of_gt hlog52_pos]
        rw [hsimp] at hmul
        have hmulT := mul_le_mul_of_nonneg_right hmul hlogT_pos.le
        nlinarith only [hmulT]
      push_cast
      nlinarith only [hk_ge, h1, hlog52_pos, hlogT_ge1]
    have hTpow_eq : T ^ (A_sep + 2) = Real.exp (((A_sep + 2 : ℕ) : ℝ) * Real.log T) := by
      rw [Real.exp_nat_mul, Real.exp_log hT_pos]
    rw [hTpow_eq]
    exact le_trans (Real.exp_le_exp.mpr harg) (by rwa [← h52_eq])
  have hpow_sep : (((Δ_H + 1 : ℕ) : ℝ) ^ (2 * j + 2)) ≤
      Real.exp (4 * L_sep) * T ^ (Nat.ceil (200 * L_sep)) := by
    have hbase_pos : (0 : ℝ) < ((Δ_H + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos Δ_H)
    have heq1 : (((Δ_H + 1 : ℕ) : ℝ) ^ (2 * j + 2)) = Real.exp (((2 * j + 2 : ℕ) : ℝ) * L_sep) := by
      rw [Real.exp_nat_mul, Real.exp_log hbase_pos]
    have harg : ((2 * j + 2 : ℕ) : ℝ) * L_sep ≤
        4 * L_sep + ((Nat.ceil (200 * L_sep) : ℕ) : ℝ) * Real.log T := by
      have h2j : ((2 * j + 2 : ℕ) : ℝ) ≤ 200 * Real.log T + 4 := by
        push_cast; linarith only [hj_le]
      have h1 := mul_le_mul_of_nonneg_right h2j hLsep_nn
      have h2 := mul_le_mul_of_nonneg_right (Nat.le_ceil (200 * L_sep)) hlogT_pos.le
      linarith only [h1, h2]
    rw [heq1]
    calc Real.exp (((2 * j + 2 : ℕ) : ℝ) * L_sep)
        ≤ Real.exp (4 * L_sep + ((Nat.ceil (200 * L_sep) : ℕ) : ℝ) * Real.log T) :=
          Real.exp_le_exp.mpr harg
      _ = Real.exp (4 * L_sep) * T ^ (Nat.ceil (200 * L_sep)) := by
          rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hT_pos]
  have hsum_sep : (((Δ_H + 1 : ℕ) : ℝ) ^ (2 * j + 2) + (K_ext : ℝ)) ≤
      (2 * Real.exp (4 * L_sep) + (K_ext : ℝ)) * T ^ (Nat.ceil (200 * L_sep)) := by
    have hTpow_ge1 : (1 : ℝ) ≤ T ^ (Nat.ceil (200 * L_sep)) := one_le_pow₀ hT1
    have hK_nn : (0 : ℝ) ≤ (K_ext : ℝ) := Nat.cast_nonneg _
    have hexp_pos : 0 < Real.exp (4 * L_sep) := Real.exp_pos _
    nlinarith only [hpow_sep, hTpow_ge1, hK_nn, hexp_pos]
  have hsq_budget :
      8192 * (D ^ (30 : ℕ) + 1) * (((Δ_H + 1 : ℕ) : ℝ) ^ (2 * j + 2) + (K_ext : ℝ)) ^ 2 <
        (Fintype.card V : ℝ) := by
    have hC_sep_lt : C_sep < T := by linarith only [hC_sep]
    have h2ceil : 2 * Nat.ceil (200 * L_sep) ≤ A_sep := by
      have h1 : (Nat.ceil (200 * L_sep) : ℝ) ≤ 200 * L_sep + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have h2 : (2 * Nat.ceil (200 * L_sep) : ℝ) ≤ (A_sep : ℝ) := by
        have h3 := Nat.le_ceil (400 * L_sep)
        simp only [A_sep]; push_cast; linarith only [h1, h3]
      exact_mod_cast h2
    have hTpow_le : (T ^ (Nat.ceil (200 * L_sep))) ^ 2 ≤ T ^ A_sep := by
      rw [← pow_mul, mul_comm]
      exact pow_le_pow_right₀ hT1 h2ceil
    have hsq1 := pow_le_pow_left₀ (by positivity) hsum_sep 2
    have hstep :
        8192 * (D ^ (30 : ℕ) + 1) * (((Δ_H + 1 : ℕ) : ℝ) ^ (2 * j + 2) + (K_ext : ℝ)) ^ 2 ≤
          C_sep * T ^ A_sep := by
      calc 8192 * (D ^ (30 : ℕ) + 1) * (((Δ_H + 1 : ℕ) : ℝ) ^ (2 * j + 2) + (K_ext : ℝ)) ^ 2
          ≤ 8192 * (D ^ (30 : ℕ) + 1) *
              ((2 * Real.exp (4 * L_sep) + (K_ext : ℝ)) * T ^ (Nat.ceil (200 * L_sep))) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq1 (by positivity)
        _ = C_sep * (T ^ (Nat.ceil (200 * L_sep))) ^ 2 := by simp only [C_sep]; ring
        _ ≤ C_sep * T ^ A_sep := mul_le_mul_of_nonneg_left hTpow_le (by positivity)
    have hstrict : C_sep * T ^ A_sep < T ^ (A_sep + 2) := by
      have h1 : C_sep * T ^ A_sep < T * T ^ A_sep :=
        mul_lt_mul_of_pos_right hC_sep_lt (pow_pos hT_pos _)
      have h2 : T * T ^ A_sep ≤ T ^ 2 * T ^ A_sep :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hT2]) (pow_nonneg hT_pos.le _)
      have h3 : T ^ 2 * T ^ A_sep = T ^ (A_sep + 2) := by rw [← pow_add, add_comm]
      linarith only [h1, h2, h3]
    exact lt_of_le_of_lt hstep (lt_of_lt_of_le hstrict hV_lb)
  have hreal : ((k_exc * ((Δ_H + 1) ^ (2 * j + 2) + K_ext) : ℕ) : ℝ) < (sideCard : ℝ) := by
    push_cast
    have hfactor_pos : (0 : ℝ) < (((Δ_H + 1 : ℕ) : ℝ) ^ (2 * j + 2) + (K_ext : ℝ)) := by
      have : (0 : ℝ) < ((Δ_H + 1 : ℕ) : ℝ) ^ (2 * j + 2) := pow_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) _
      positivity
    have h1 : (k_exc : ℝ) * (((Δ_H + 1 : ℕ) : ℝ) ^ (2 * j + 2) + (K_ext : ℝ)) <
        M_imb * (((Δ_H + 1 : ℕ) : ℝ) ^ (2 * j + 2) + (K_ext : ℝ)) :=
      mul_lt_mul_of_pos_right hk_lt_Mimb hfactor_pos
    have h2 : (M_imb * (((Δ_H + 1 : ℕ) : ℝ) ^ (2 * j + 2) + (K_ext : ℝ))) ^ 2 <
        ((Fintype.card V : ℝ) / 16) ^ 2 := by
      have hM2 : M_imb ^ 2 = 8 * (D ^ (30 : ℕ) + 1) * (Fintype.card V : ℝ) :=
        Real.sq_sqrt (by positivity)
      rw [mul_pow, hM2]
      have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hmul := mul_lt_mul_of_pos_left hsq_budget hVpos
      nlinarith only [hmul]
    have h3 : M_imb * (((Δ_H + 1 : ℕ) : ℝ) ^ (2 * j + 2) + (K_ext : ℝ)) <
        (Fintype.card V : ℝ) / 16 := by
      by_contra hge
      push Not at hge
      have hsq := pow_le_pow_left₀ (by positivity) hge 2
      linarith only [h2, hsq]
    push_cast at h1 h3
    linarith only [h1, h3, hSide_large]
  exact_mod_cast hreal

/-- Removing `k_exc = |UL.card - UR.card|` vertices from the larger side of `U` leaves a
balanced vertex set `W = U \ B` (`partImbalance (induceLeft L W) univ = 0`). -/
private lemma lemma53_balanced_W {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {L R : Set V} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts H L R) (U B : Finset V)
    (hB_sub : B ⊆ if (U.filter (· ∈ R)).card ≤ (U.filter (· ∈ L)).card
      then U.filter (· ∈ L) else U.filter (· ∈ R))
    (hB_card : B.card = if (U.filter (· ∈ R)).card ≤ (U.filter (· ∈ L)).card
      then (U.filter (· ∈ L)).card - (U.filter (· ∈ R)).card
      else (U.filter (· ∈ R)).card - (U.filter (· ∈ L)).card) :
    partImbalance (Spec.induceLeft L (U \ B)) Finset.univ = 0 := by
  let W : Finset V := U \ B
  let UL : Finset V := U.filter (· ∈ L)
  let UR : Finset V := U.filter (· ∈ R)
  have hWL_card : (W.filter (· ∈ L)).card = (W.filter (· ∈ R)).card := by
    change B ⊆ if UR.card ≤ UL.card then UL else UR at hB_sub
    change B.card = if UR.card ≤ UL.card then UL.card - UR.card else UR.card - UL.card at hB_card
    split_ifs at hB_sub hB_card with hle
    · have hB_L : ∀ b ∈ B, b ∈ L := fun b hb => (Finset.mem_filter.mp (hB_sub hb)).2
      have hWL : W.filter (· ∈ L) = UL \ B := by
        ext x; simp [W, UL, Finset.mem_filter, Finset.mem_sdiff]; tauto
      have hWR : W.filter (· ∈ R) = UR := by
        ext x; simp only [W, UR, Finset.mem_filter, Finset.mem_sdiff]
        constructor
        · rintro ⟨⟨hxU, _⟩, hxR⟩; exact ⟨hxU, hxR⟩
        · rintro ⟨hxU, hxR⟩
          exact ⟨⟨hxU, fun hxB => hbip.not_mem_right_of_mem_left (hB_L x hxB) hxR⟩, hxR⟩
      rw [hWL, hWR]
      have hsub : (UL \ B).card + B.card = UL.card := Finset.card_sdiff_add_card_eq_card hB_sub
      omega
    · have hB_R : ∀ b ∈ B, b ∈ R := fun b hb => (Finset.mem_filter.mp (hB_sub hb)).2
      have hWL : W.filter (· ∈ L) = UL := by
        ext x; simp only [W, UL, Finset.mem_filter, Finset.mem_sdiff]
        constructor
        · rintro ⟨⟨hxU, _⟩, hxL⟩; exact ⟨hxU, hxL⟩
        · rintro ⟨hxU, hxL⟩
          exact ⟨⟨hxU, fun hxB => hbip.not_mem_right_of_mem_left hxL (hB_R x hxB)⟩, hxL⟩
      have hWR : W.filter (· ∈ R) = UR \ B := by
        ext x; simp [W, UR, Finset.mem_filter, Finset.mem_sdiff]; tauto
      rw [hWL, hWR]
      have hsub : (UR \ B).card + B.card = UR.card := Finset.card_sdiff_add_card_eq_card hB_sub
      omega
  change partImbalance (Spec.induceLeft L W) Finset.univ = 0
  unfold partImbalance
  have hpart_eq : ∀ x : W, partSign (Spec.induceLeft L W) x = partSign L x.1 := fun _ => rfl
  rw [Finset.sum_congr rfl fun x _ => hpart_eq x]
  rw [Finset.sum_coe_sort W (fun x => partSign L x)]
  have hdisj_LR : Disjoint (W.filter (· ∈ L)) (W.filter (· ∈ R)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact hbip.not_mem_right_of_mem_left (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hunion_LR : W.filter (· ∈ L) ∪ W.filter (· ∈ R) = W := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hx
      rcases hbip.mem_left_or_right x with hL | hR
      · exact Or.inl ⟨hx, hL⟩
      · exact Or.inr ⟨hx, hR⟩
  rw [← hunion_LR, Finset.sum_union hdisj_LR]
  have hL : ∑ x ∈ W.filter (· ∈ L), partSign L x = ((W.filter (· ∈ L)).card : ℝ) := by
    have : ∀ x ∈ W.filter (· ∈ L), partSign L x = 1 := fun x hx => by
      simp [partSign, (Finset.mem_filter.mp hx).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hR : ∑ x ∈ W.filter (· ∈ R), partSign L x = -((W.filter (· ∈ R)).card : ℝ) := by
    have : ∀ x ∈ W.filter (· ∈ R), partSign L x = -1 := fun x hx => by
      simp [partSign, hbip.not_mem_left_of_mem_right (Finset.mem_filter.mp hx).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hL, hR, hWL_card]
  ring

/-- Deterministic assembly of Lemma 5.3 from a single good realization `Z_rand`:
greedy separated equalizing set `B`, `W = univ \ (Z_rand ∪ B)`, row losses `≤ 4ρ`,
walk mass into `B`, Lemma 5.1 extension, and Condition `(B)`. -/
private lemma lemma53_from_Z_rand {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    {L R : Set V} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    {r : ℕ} (bp : BlockPartition H L R r) (hr1 : 1 ≤ r)
    {ν C_P C_P' C_ext C_52 c_row C_row K_row D T ρ M_g : ℝ}
    (hν0 : 0 < ν) (hCP : 0 < C_P) (hCext_pos : 0 < C_ext) (hC52_pos : 0 < C_52)
    (hc_row : 0 < c_row) (hrow_le : c_row ≤ C_row)
    (hD64 : 64 ≤ D) (hlogD_ge1 : 1 ≤ Real.log D)
    (hT2 : 2 ≤ T) (hTD : D ≤ T) (hlogT_ge1 : 1 ≤ Real.log T)
    (hρ_pos : 0 < ρ) (hρ_lo : D ^ (-(1 / 20 : ℝ)) ≤ ρ) (hρ_le10 : ρ ≤ 1 / 10)
    (hDinv_le_ρ : D⁻¹ ≤ ρ)
    (h8Cext_ρ : 8 * C_ext * ρ ≤ 1 / 2) (h8ρ_half : 8 * ρ ≤ 1 / 2)
    (hD_c2 : (1 / min (1 / 2) c_row + 1) ^ 2 ≤ D)
    (hΛ_le : 2 * Real.sqrt ((r : ℝ) * 2 * D) / ((1 / 2 : ℝ) * D) ≤ ν ^ 2 * Real.exp (-1))
    (hMg_300 : 300 ≤ M_g)
    (hMg_sep : 3 * (((Nat.ceil (400 * Real.log ((Nat.floor (2 * D) + 1 : ℕ) : ℝ)) + 4 : ℕ) : ℝ) + 4) /
        Real.log (5 / 2 : ℝ) + 6 ≤ M_g)
    (hC_sep : 8192 * (D ^ (30 : ℕ) + 1) *
        (2 * Real.exp (4 * Real.log ((Nat.floor (2 * D) + 1 : ℕ) : ℝ)) +
          (Nat.floor (K_row * C_row * D ^ 2) : ℝ)) ^ 2 + 2 ≤ T)
    (hT_16CP : 16 * C_P * D + 2 ≤ T)
    (extraRows : Finset (Finset V)) (Z_rand : Finset V)
    (hcyc : bp.SatisfiesCycleCond (Nat.ceil (M_g * Real.log T)))
    (hP : ConditionP H C_P T)
    (hdeg_rho : ∀ x : V, |(H.degree x : ℝ) / D - 1| ≤ ρ / 2)
    (hdeg_bounds : ∀ x : V, (1 / 2 : ℝ) * D ≤ (H.degree x : ℝ) ∧ (H.degree x : ℝ) ≤ 2 * D)
    (hmin_5r : ∀ x : V, 5 * r ≤ H.degree x)
    (hrow_card : ∀ A ∈ extraRows, c_row * D ≤ (A.card : ℝ) ∧ (A.card : ℝ) ≤ C_row * D)
    (hrow_deg : ∀ x : V, ((extraRows.filter (fun A => x ∈ A)).card : ℝ) ≤ K_row * D)
    (hZ_nb : ∀ x : V, ((H.neighborFinset x ∩ Z_rand).card : ℝ) ≤ 3 * ρ * (H.degree x : ℝ))
    (hZ_row : ∀ A ∈ extraRows, ((A ∩ Z_rand).card : ℝ) ≤ 3 * ρ * (A.card : ℝ))
    (hZ_imb : |∑ x : V, partSign L x * (if x ∈ Z_rand then (0 : ℝ) else 1)| <
      Real.sqrt (8 * (D ^ (30 : ℕ) + 1) * (Fintype.card V : ℝ)))
    (hZ_loc : ∀ g ∈ Spec.spectralSubspace H ν,
      ∑ x ∈ Z_rand, localDirichlet H x g ≤ 7 * ρ * dirichletEnergy H g)
    (hZ_52 : ∀ Sstar : Finset V,
      let f : V → ℝ := fun v => if v ∈ Sstar then 1 else 0
      let z : V → ℝ := fun x =>
        partSign L x * D * ((if x ∈ Z_rand then (0 : ℝ) else 1) - (1 - ρ) * (H.degree x : ℝ) / D) /
          (H.degree x : ℝ)
      |degInner H f (rwOp H z)| ≤
        C_52 * (6 * ρ) * Real.log D * dirichletEnergy H f + T ^ (-10 : ℤ) * degNormSq H f)
    (h51_Z : ∀ Z : Finset V,
      (∀ x : V, Spec.rwMass H 1 x Z ≤ 8 * ρ) →
      (∀ g ∈ Spec.spectralSubspace H ν,
        (∑ x ∈ Z, localDirichlet H x g) ≤ 8 * ρ * dirichletEnergy H g) →
      let W : Finset V := Finset.univ \ Z
      W.Nonempty ∧
      ConditionP (Spec.induceFinset H W) C_P' T ∧
      (∀ (S : Finset W), 2 * S.card ≤ W.card →
        ∃ Sstar : Finset V,
          (∀ w : W, w.1 ∈ Sstar ↔ w ∈ S) ∧
          let f : V → ℝ := fun v => if v ∈ Sstar then 1 else 0
          (∑ x ∈ Z, localDirichlet H x f) ≤ C_ext * (8 * ρ) * dirichletEnergy H f ∧
          (∀ (B : Finset V) (i : ℕ),
            B ⊆ Z → Spec.rwMassLe H i B (ν ^ (2 * i) * T ^ (-4 : ℤ)) →
            D * ((B ∩ Sstar).card : ℝ) ≤ C_ext * (8 * ρ + T ^ (-2 : ℤ)) * dirichletEnergy H f))) :
    ∃ W : Finset V,
      W.Nonempty ∧
      ConditionP (Spec.induceFinset H W) C_P' T ∧
      ConditionB (Spec.induceFinset H W) (Spec.induceLeft L W) (Spec.induceRight R W)
        D (2 * (81 * C_ext + 6 * C_52 + 10) * ρ * Real.log D) ∧
      (∀ x : V, ((H.neighborFinset x \ W).card : ℝ) ≤ 4 * ρ * (H.degree x : ℝ)) ∧
      (∀ A ∈ extraRows, ((A \ W).card : ℝ) ≤ 4 * ρ * (A.card : ℝ)) ∧
      (∀ g ∈ Spec.spectralSubspace H ν,
        (∑ x ∈ Finset.univ \ W, localDirichlet H x g) ≤ 8 * ρ * dirichletEnergy H g) := by
  have hD_pos : 0 < D := by linarith only [hD64]
  have hT_pos : 0 < T := by linarith only [hT2]
  have hlogT_pos : 0 < Real.log T := by linarith only [hlogT_ge1]
  have hdeg_pos : ∀ x : V, 0 < H.degree x := fun x =>
    Nat.cast_pos.mp (lt_of_lt_of_le (by linarith only [hD_pos] : (0 : ℝ) < (1 / 2 : ℝ) * D) (hdeg_bounds x).1)
  let c_all : ℝ := min (1 / 2) c_row
  have hc_all_pos : 0 < c_all := lt_min (by norm_num) hc_row
  let Δ_H : ℕ := Nat.floor (2 * D)
  let K_ext : ℕ := Nat.floor (K_row * C_row * D ^ 2)
  have hdeg_le_ΔH : ∀ x : V, H.degree x ≤ Δ_H := fun x => Nat.le_floor (hdeg_bounds x).2
  let U : Finset V := Finset.univ \ Z_rand
  -- Deterministic lower bound `|V| ≤ 8 * |U|` via edge double counting.
  have hU_large : (Fintype.card V : ℝ) ≤ 8 * (U.card : ℝ) := by
    have hdouble :
        ∑ x : V, ((H.neighborFinset x ∩ U).card : ℝ) = ∑ y ∈ U, (H.degree y : ℝ) := by
      have h1 : ∀ x : V, ((H.neighborFinset x ∩ U).card : ℝ) =
          ∑ y ∈ U, if H.Adj x y then (1 : ℝ) else 0 := fun x => by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 1
        exact_mod_cast congrArg Finset.card (by ext y; simp [SimpleGraph.mem_neighborFinset, and_comm])
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      rw [← H.card_neighborFinset_eq_degree y]
      exact_mod_cast congrArg Finset.card (by ext x; simp [SimpleGraph.mem_neighborFinset, H.adj_comm])
    have hLHS : (1 / 4 : ℝ) * D * (Fintype.card V : ℝ) ≤ ∑ x : V, ((H.neighborFinset x ∩ U).card : ℝ) := by
      calc (1 / 4 : ℝ) * D * (Fintype.card V : ℝ)
          = ∑ _x : V, ((1 / 4 : ℝ) * D) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ x : V, ((H.neighborFinset x ∩ U).card : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            have hZ := hZ_nb x
            have hsplit : (H.neighborFinset x ∩ U).card + (H.neighborFinset x ∩ Z_rand).card = H.degree x := by
              have hU_eq : H.neighborFinset x ∩ U = H.neighborFinset x \ Z_rand := by
                ext y; simp [U]
              rw [hU_eq, Finset.card_sdiff_add_card_inter, H.card_neighborFinset_eq_degree]
            have hsplit_r : ((H.neighborFinset x ∩ U).card : ℝ) + ((H.neighborFinset x ∩ Z_rand).card : ℝ) =
                (H.degree x : ℝ) := by exact_mod_cast hsplit
            nlinarith only [hsplit_r, hZ, hρ_le10, (hdeg_bounds x).1]
    have hRHS : ∑ y ∈ U, (H.degree y : ℝ) ≤ 2 * D * (U.card : ℝ) := by
      calc ∑ y ∈ U, (H.degree y : ℝ)
          ≤ ∑ _y ∈ U, (2 * D) := Finset.sum_le_sum fun y _ => (hdeg_bounds y).2
        _ = 2 * D * (U.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hcomb : (1 / 4 : ℝ) * D * (Fintype.card V : ℝ) ≤ 2 * D * (U.card : ℝ) := by
      linarith only [hLHS, hdouble, hRHS]
    nlinarith only [hcomb, hD_pos]
  let UL : Finset V := U.filter (· ∈ L)
  let UR : Finset V := U.filter (· ∈ R)
  have hU_split : UL.card + UR.card = U.card := by
    have hdisj : Disjoint UL UR := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      exact bp.bipartite.not_mem_right_of_mem_left (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : UL ∪ UR = U := by
      ext x
      simp only [UL, UR, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hx
        rcases bp.bipartite.mem_left_or_right x with hL | hR
        · exact Or.inl ⟨hx, hL⟩
        · exact Or.inr ⟨hx, hR⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have himb_eq : ∑ x : V, partSign L x * (if x ∈ Z_rand then (0 : ℝ) else 1) =
      (UL.card : ℝ) - (UR.card : ℝ) := by
    have h1 : ∑ x : V, partSign L x * (if x ∈ Z_rand then (0 : ℝ) else 1) = ∑ x ∈ U, partSign L x := by
      have hpt : ∀ x : V, partSign L x * (if x ∈ Z_rand then (0 : ℝ) else 1) =
          if x ∈ U then partSign L x else 0 := fun x => by
        by_cases hx : x ∈ Z_rand <;> simp [U, hx]
      simp_rw [hpt, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x; simp
    rw [h1]
    have hdisj : Disjoint UL UR := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      exact bp.bipartite.not_mem_right_of_mem_left (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : UL ∪ UR = U := by
      ext x; simp only [UL, UR, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hx
        rcases bp.bipartite.mem_left_or_right x with hL | hR
        · exact Or.inl ⟨hx, hL⟩
        · exact Or.inr ⟨hx, hR⟩
    rw [← hunion, Finset.sum_union hdisj]
    have hL : ∑ x ∈ UL, partSign L x = (UL.card : ℝ) := by
      have : ∀ x ∈ UL, partSign L x = 1 := fun x hx => by simp [partSign, (Finset.mem_filter.mp hx).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hR : ∑ x ∈ UR, partSign L x = -(UR.card : ℝ) := by
      have : ∀ x ∈ UR, partSign L x = -1 := fun x hx => by
        simp [partSign, bp.bipartite.not_mem_left_of_mem_right (Finset.mem_filter.mp hx).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hL, hR]; ring
  let Side : Finset V := if UR.card ≤ UL.card then UL else UR
  let k_exc : ℕ := if UR.card ≤ UL.card then UL.card - UR.card else UR.card - UL.card
  have hSide_sub_U : Side ⊆ U := by
    dsimp only [Side]; split_ifs <;> exact Finset.filter_subset _ U
  have hSide_large : (Fintype.card V : ℝ) ≤ 16 * (Side.card : ℝ) := by
    have h1 : U.card ≤ 2 * Side.card := by
      dsimp only [Side]; split_ifs <;> omega
    have h1r : (U.card : ℝ) ≤ 2 * (Side.card : ℝ) := by exact_mod_cast h1
    linarith only [hU_large, h1r]
  have hk_lt_Mimb : (k_exc : ℝ) < Real.sqrt (8 * (D ^ (30 : ℕ) + 1) * (Fintype.card V : ℝ)) := by
    rw [himb_eq] at hZ_imb
    have hk_eq : (k_exc : ℝ) = |(UL.card : ℝ) - (UR.card : ℝ)| := by
      dsimp only [k_exc]
      split_ifs with hle
      · rw [Nat.cast_sub hle, abs_of_nonneg (by
          have : (UR.card : ℝ) ≤ (UL.card : ℝ) := by exact_mod_cast hle
          linarith only [this])]
      · have hlt : UL.card ≤ UR.card := by omega
        rw [Nat.cast_sub hlt, abs_of_nonpos (by
          have : (UL.card : ℝ) ≤ (UR.card : ℝ) := by exact_mod_cast hlt
          linarith only [this])]
        ring
    rwa [hk_eq]
  let j : ℕ := Nat.ceil (100 * Real.log T)
  have hj_le : (j : ℝ) ≤ 100 * Real.log T + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg (by norm_num) hlogT_pos.le)).le
  have h2j1_le_g0 : 2 * j + 1 ≤ Nat.ceil (M_g * Real.log T) := by
    have h1 : ((2 * j + 1 : ℕ) : ℝ) ≤ 300 * Real.log T := by
      push_cast; linarith only [hj_le, hlogT_ge1]
    have h2 : 300 * Real.log T ≤ M_g * Real.log T :=
      mul_le_mul_of_nonneg_right hMg_300 hlogT_pos.le
    exact_mod_cast le_trans (le_trans h1 h2) (Nat.le_ceil _)
  have hsep_budget : k_exc * ((Δ_H + 1) ^ (2 * j + 2) + K_ext) < Side.card :=
    lemma53_sep_budget bp hr1 hD_pos.le hT2 hlogT_ge1 hcyc hmin_5r Δ_H K_ext k_exc Side.card
      (by linarith only [hMg_300]) hMg_sep hC_sep hSide_large hk_lt_Mimb
  have hK_ext_bound : ∀ x : V, ((extraRows.filter (fun A => x ∈ A)).biUnion id).card ≤ K_ext := by
    intro x
    have hbi : ((extraRows.filter (fun A => x ∈ A)).biUnion id).card ≤
        ∑ A ∈ extraRows.filter (fun A => x ∈ A), A.card := Finset.card_biUnion_le
    have h1 : (((extraRows.filter (fun A => x ∈ A)).biUnion id).card : ℝ) ≤
        K_row * C_row * D ^ 2 := by
      have hbi_r : (((extraRows.filter (fun A => x ∈ A)).biUnion id).card : ℝ) ≤
          ∑ A ∈ extraRows.filter (fun A => x ∈ A), (A.card : ℝ) := by exact_mod_cast hbi
      calc (((extraRows.filter (fun A => x ∈ A)).biUnion id).card : ℝ)
          ≤ ∑ A ∈ extraRows.filter (fun A => x ∈ A), (A.card : ℝ) := hbi_r
        _ ≤ ∑ _A ∈ extraRows.filter (fun A => x ∈ A), (C_row * D) :=
            Finset.sum_le_sum fun A hA => (hrow_card A (Finset.mem_filter.mp hA).1).2
        _ = ((extraRows.filter (fun A => x ∈ A)).card : ℝ) * (C_row * D) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (K_row * D) * (C_row * D) :=
            mul_le_mul_of_nonneg_right (hrow_deg x)
              (mul_nonneg (lt_of_lt_of_le hc_row hrow_le).le hD_pos.le)
        _ = K_row * C_row * D ^ 2 := by ring
    exact Nat.le_floor h1
  obtain ⟨B, hB_sub_Side, hB_card, hB_sep, hB_row⟩ :=
    exists_separated_subset H extraRows Side k_exc (2 * j + 2) Δ_H K_ext hdeg_le_ΔH hK_ext_bound hsep_budget
  have hdisj_ZB : Disjoint Z_rand B := by
    rw [Finset.disjoint_left]
    intro x hxZ hxB
    exact (Finset.mem_sdiff.mp (hSide_sub_U (hB_sub_Side hxB))).2 hxZ
  let Z_tot : Finset V := Z_rand ∪ B
  let W : Finset V := Finset.univ \ Z_tot
  have hbal_W : partImbalance (Spec.induceLeft L W) Finset.univ = 0 := by
    have hW_eq : W = U \ B := by
      ext x
      simp only [W, Z_tot, U, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or]
    rw [hW_eq]
    exact lemma53_balanced_W bp.bipartite U B hB_sub_Side hB_card
  have h1_le_ρcD : 1 ≤ ρ * (c_all * D) := by
    have h1 : 1 / c_all + 1 ≤ D ^ (19 / 20 : ℝ) := by
      have hbase : 0 ≤ 1 / c_all + 1 := by
        linarith only [one_div_nonneg.mpr hc_all_pos.le]
      have ha : ((1 / c_all + 1) ^ 2) ^ (19 / 20 : ℝ) ≤ D ^ (19 / 20 : ℝ) :=
        Real.rpow_le_rpow (pow_nonneg hbase 2) hD_c2 (by norm_num)
      have hb : 1 / c_all + 1 ≤ ((1 / c_all + 1) ^ 2) ^ (19 / 20 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hbase]
        have hge1 : 1 ≤ 1 / c_all + 1 := by linarith only [one_div_pos.mpr hc_all_pos]
        simpa using Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num : (1 : ℝ) ≤ (2 : ℕ) * (19 / 20 : ℝ))
      exact le_trans hb ha
    have h2 : D ^ (19 / 20 : ℝ) ≤ ρ * D := by
      have hmul := mul_le_mul_of_nonneg_right hρ_lo hD_pos.le
      have heq : D ^ (-(1 / 20 : ℝ)) * D = D ^ (19 / 20 : ℝ) := by
        calc D ^ (-(1 / 20 : ℝ)) * D = D ^ (-(1 / 20 : ℝ)) * D ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = D ^ (-(1 / 20 : ℝ) + 1) := (Real.rpow_add hD_pos _ _).symm
          _ = D ^ (19 / 20 : ℝ) := by congr 1; norm_num
      rwa [heq] at hmul
    have h3 := mul_le_mul_of_nonneg_left (le_trans h1 h2) hc_all_pos.le
    have h4 : c_all * (1 / c_all + 1) = 1 + c_all := by field_simp [ne_of_gt hc_all_pos]
    nlinarith only [h3, h4, hc_all_pos]
  have hloss_nb : ∀ x : V, ((H.neighborFinset x \ W).card : ℝ) ≤ 4 * ρ * (H.degree x : ℝ) := by
    intro x
    have hZ := hZ_nb x
    have hB_nb : (H.neighborFinset x ∩ B).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro b₁ hb₁ b₂ hb₂
      by_contra hne
      have h1 := Finset.mem_inter.mp hb₁
      have h2 := Finset.mem_inter.mp hb₂
      have hadj1 : H.Adj x b₁ := (SimpleGraph.mem_neighborFinset H x b₁).mp h1.1
      have hadj2 : H.Adj x b₂ := (SimpleGraph.mem_neighborFinset H x b₂).mp h2.1
      apply hB_sep b₁ h1.2 b₂ h2.2 hne
      simp only [Spec.ballFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hadj1.symm.reachable.trans hadj2.reachable, ?_⟩
      let hwalk : H.Walk b₁ b₂ := SimpleGraph.Walk.cons hadj1.symm (SimpleGraph.Walk.cons hadj2 SimpleGraph.Walk.nil)
      have hle : H.dist b₁ b₂ ≤ hwalk.length := H.dist_le hwalk
      simp only [hwalk, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hle
      omega
    have hsub : H.neighborFinset x \ W ⊆ (H.neighborFinset x ∩ Z_rand) ∪ (H.neighborFinset x ∩ B) := by
      intro y hy
      simp only [W, Z_tot, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, Finset.mem_union,
        Finset.mem_inter] at hy ⊢
      rcases hy.2 with h | h
      · exact Or.inl ⟨hy.1, h⟩
      · exact Or.inr ⟨hy.1, h⟩
    have hcard : (H.neighborFinset x \ W).card ≤ (H.neighborFinset x ∩ Z_rand).card + 1 :=
      le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left hB_nb _))
    have hcard_r : ((H.neighborFinset x \ W).card : ℝ) ≤
        ((H.neighborFinset x ∩ Z_rand).card : ℝ) + 1 := by exact_mod_cast hcard
    have h1_le_ρd : 1 ≤ ρ * (H.degree x : ℝ) := by
      have hlo : c_all * D ≤ (H.degree x : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hD_pos.le) (hdeg_bounds x).1
      nlinarith only [h1_le_ρcD, hlo, hρ_pos]
    linarith only [hcard_r, hZ, h1_le_ρd]
  have hloss_row : ∀ A ∈ extraRows, ((A \ W).card : ℝ) ≤ 4 * ρ * (A.card : ℝ) := by
    intro A hA
    have hZ := hZ_row A hA
    have hsub : A \ W ⊆ (A ∩ Z_rand) ∪ (A ∩ B) := by
      intro y hy
      simp only [W, Z_tot, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, Finset.mem_union,
        Finset.mem_inter] at hy ⊢
      rcases hy.2 with h | h
      · exact Or.inl ⟨hy.1, h⟩
      · exact Or.inr ⟨hy.1, h⟩
    have hcard : (A \ W).card ≤ (A ∩ Z_rand).card + 1 :=
      le_trans (Finset.card_le_card hsub)
        (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left (hB_row A hA) _))
    have hcard_r : ((A \ W).card : ℝ) ≤ ((A ∩ Z_rand).card : ℝ) + 1 := by exact_mod_cast hcard
    have h1_le_ρA : 1 ≤ ρ * (A.card : ℝ) := by
      have hlo : c_all * D ≤ (A.card : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hD_pos.le) (hrow_card A hA).1
      nlinarith only [h1_le_ρcD, hlo, hρ_pos]
    linarith only [hcard_r, hZ, h1_le_ρA]
  have hB_rwMass : Spec.rwMassLe H j B (ν ^ (2 * j) * T ^ (-4 : ℤ)) := by
    refine rwMass_le_of_separated H B j
      (mul_nonneg (pow_nonneg hν0.le _) (zpow_nonneg hT_pos.le _)) ?_ ?_
    · intro b₁ hb₁ b₂ hb₂ hne hmem
      apply hB_sep b₁ hb₁ b₂ hb₂ hne
      simp only [Spec.ballFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
      exact ⟨hmem.1, by omega⟩
    · intro x y
      have h41 := eq41_rwPow_le_of_cycleCond bp hr1 hcyc (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 2) hD_pos
        (fun v => (hdeg_bounds v).1) (fun v => (hdeg_bounds v).2) j h2j1_le_g0 x y
      have hratio : (2 : ℝ) / (1 / 2 : ℝ) = 4 := by norm_num
      rw [hratio] at h41
      have hΛ_nn : 0 ≤ 2 * Real.sqrt ((r : ℝ) * 2 * D) / ((1 / 2 : ℝ) * D) :=
        div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (mul_nonneg (by norm_num) hD_pos.le)
      have hpow : (2 * Real.sqrt ((r : ℝ) * 2 * D) / ((1 / 2 : ℝ) * D)) ^ j ≤
          ν ^ (2 * j) * Real.exp (-(j : ℝ)) := by
        have h1 := pow_le_pow_left₀ hΛ_nn hΛ_le j
        rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul] at h1
        simpa [mul_neg, mul_one] using h1
      have hexp_j : 4 * Real.exp (-(j : ℝ)) ≤ T ^ (-4 : ℤ) := by
        have hj_ge : 100 * Real.log T ≤ (j : ℝ) := Nat.le_ceil _
        have h1 : Real.exp (-(j : ℝ)) ≤ (T ^ (100 : ℕ))⁻¹ := by
          have heq : Real.exp (-((100 : ℕ) : ℝ) * Real.log T) = (T ^ (100 : ℕ))⁻¹ := by
            rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hT_pos]
          rw [← heq]
          exact Real.exp_le_exp.mpr (by push_cast; linarith only [hj_ge])
        have h2 : (4 : ℝ) * (T ^ (100 : ℕ))⁻¹ ≤ (T ^ (4 : ℕ))⁻¹ := by
          have hT96 : (4 : ℝ) ≤ T ^ (96 : ℕ) := by
            have h2_96 : (4 : ℝ) ≤ (2 : ℝ) ^ (96 : ℕ) := by norm_num
            exact le_trans h2_96 (pow_le_pow_left₀ (by norm_num) hT2 96)
          have h100 : T ^ (100 : ℕ) = T ^ (96 : ℕ) * T ^ (4 : ℕ) := by rw [← pow_add]
          rw [h100, mul_inv, ← mul_assoc]
          have h4div : (4 : ℝ) * (T ^ (96 : ℕ))⁻¹ ≤ 1 := by
            rw [← div_eq_mul_inv, div_le_one (pow_pos hT_pos _)]
            exact hT96
          exact le_trans (mul_le_mul_of_nonneg_right h4div (inv_nonneg.mpr (pow_nonneg hT_pos.le _)))
            (one_mul _).le
        have hTz : T ^ (-4 : ℤ) = (T ^ (4 : ℕ))⁻¹ := by rw [zpow_neg]; norm_cast
        rw [hTz]
        linarith only [mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4), h2]
      calc Spec.rwPow H j x y
          ≤ 4 * (2 * Real.sqrt ((r : ℝ) * 2 * D) / ((1 / 2 : ℝ) * D)) ^ j := h41
        _ ≤ 4 * (ν ^ (2 * j) * Real.exp (-(j : ℝ))) := mul_le_mul_of_nonneg_left hpow (by norm_num)
        _ = ν ^ (2 * j) * (4 * Real.exp (-(j : ℝ))) := by ring
        _ ≤ ν ^ (2 * j) * T ^ (-4 : ℤ) := mul_le_mul_of_nonneg_left hexp_j (pow_nonneg hν0.le _)
  have hZtot_loc : ∀ g ∈ Spec.spectralSubspace H ν,
      ∑ x ∈ Z_tot, localDirichlet H x g ≤ 8 * ρ * dirichletEnergy H g := by
    intro g hgL
    have hB_loc : ∑ x ∈ B, localDirichlet H x g ≤ ρ * dirichletEnergy H g := by
      have h42 := eq42_localDirichlet_on_subset H hdeg_pos hν0 hCP.le hP hgL hB_rwMass
      have hcancel : ν ^ (2 * j) * ν ^ (-(2 * (j : ℤ))) = 1 := by
        have hpow : ν ^ (2 * j) = ν ^ (2 * (j : ℤ)) := by rw [← zpow_natCast]; norm_cast
        rw [hpow, ← zpow_add₀ (ne_of_gt hν0), add_neg_cancel, zpow_zero]
      have hrew : 4 * C_P * T ^ 2 * (ν ^ (2 * j) * T ^ (-4 : ℤ)) * ν ^ (-(2 * (j : ℤ))) *
          dirichletEnergy H g = (4 * C_P * T ^ (-2 : ℤ)) * dirichletEnergy H g := by
        have hTpow : T ^ 2 * T ^ (-4 : ℤ) = T ^ (-2 : ℤ) := by
          rw [← zpow_natCast T 2, ← zpow_add₀ (ne_of_gt hT_pos)]; norm_num
        calc 4 * C_P * T ^ 2 * (ν ^ (2 * j) * T ^ (-4 : ℤ)) * ν ^ (-(2 * (j : ℤ))) *
              dirichletEnergy H g
            = 4 * C_P * (T ^ 2 * T ^ (-4 : ℤ)) * (ν ^ (2 * j) * ν ^ (-(2 * (j : ℤ)))) *
                dirichletEnergy H g := by ring
          _ = (4 * C_P * T ^ (-2 : ℤ)) * dirichletEnergy H g := by rw [hTpow, hcancel, mul_one]
      rw [hrew] at h42
      have h4CP_le : 4 * C_P * T ^ (-2 : ℤ) ≤ ρ := by
        have hTz : T ^ (-2 : ℤ) = (T ^ 2)⁻¹ := by rw [zpow_neg]; norm_cast
        rw [hTz]
        have h2 : 4 * C_P * (T ^ 2)⁻¹ ≤ D⁻¹ := by
          rw [← div_eq_mul_inv, div_le_iff₀ (sq_pos_of_pos hT_pos)]
          have h3 : 4 * C_P * D ≤ T ^ 2 := by nlinarith only [hT_16CP, hD64, hCP, hT2]
          have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hD_pos.le)
          have h5 : D⁻¹ * (4 * C_P * D) = 4 * C_P := by field_simp [ne_of_gt hD_pos]
          linarith only [h4, h5]
        exact le_trans h2 hDinv_le_ρ
      exact le_trans h42 (mul_le_mul_of_nonneg_right h4CP_le (dirichletEnergy_nonneg H g))
    rw [Finset.sum_union hdisj_ZB]
    linarith only [hZ_loc g hgL, hB_loc]
  have hZtot_rw1 : ∀ x : V, Spec.rwMass H 1 x Z_tot ≤ 8 * ρ := by
    intro x
    rw [rwMass_one_eq_card_div_deg, div_le_iff₀ (Nat.cast_pos.mpr (hdeg_pos x))]
    have heq : H.neighborFinset x ∩ Z_tot = H.neighborFinset x \ W := by
      ext y
      simp only [W, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
    rw [heq]
    have h4 := hloss_nb x
    have hnn : 0 ≤ ρ * (H.degree x : ℝ) := mul_nonneg hρ_pos.le (Nat.cast_nonneg _)
    linarith only [h4, hnn]
  obtain ⟨hW_ne, hPW, h51_S⟩ := h51_Z Z_tot hZtot_rw1 hZtot_loc
  have hT8_small : 16 * C_P * T ^ (-8 : ℤ) ≤ ρ := by
    have hTz : T ^ (-8 : ℤ) = (T ^ (8 : ℕ))⁻¹ := by rw [zpow_neg]; norm_cast
    rw [hTz]
    have h2 : 16 * C_P * (T ^ (8 : ℕ))⁻¹ ≤ D⁻¹ := by
      rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos hT_pos _)]
      have hT8 : T ≤ T ^ (8 : ℕ) := by
        have := pow_le_pow_right₀ (by linarith only [hT2] : (1 : ℝ) ≤ T) (by norm_num : 1 ≤ 8)
        simpa using this
      have h3 : 16 * C_P * D ≤ T ^ (8 : ℕ) := by linarith only [hT_16CP, hT8]
      have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hD_pos.le)
      have h5 : D⁻¹ * (16 * C_P * D) = 16 * C_P := by field_simp [ne_of_gt hD_pos]
      linarith only [h4, h5]
    exact le_trans h2 hDinv_le_ρ
  have hT2_small : T ^ (-2 : ℤ) ≤ ρ := by
    have hTz : T ^ (-2 : ℤ) = (T ^ 2)⁻¹ := by rw [zpow_neg]; norm_cast
    rw [hTz]
    have h1 : (T ^ 2)⁻¹ ≤ T⁻¹ := inv_anti₀ hT_pos (by nlinarith only [hT2])
    exact le_trans h1 (le_trans (inv_anti₀ hD_pos hTD) hDinv_le_ρ)
  have hBW : ConditionB (Spec.induceFinset H W) (Spec.induceLeft L W) (Spec.induceRight R W)
      D (2 * (81 * C_ext + 6 * C_52 + 10) * ρ * Real.log D) := by
    refine lemma53_conditionB_assemble H bp.bipartite hD_pos hlogD_ge1 hρ_pos hρ_le10 hT_pos hCP
      hCext_pos hC52_pos (fun x => (hdeg_bounds x).1) (fun x => (hdeg_bounds x).2) hdeg_rho hP
      Z_rand B hdisj_ZB
      (fun x => by
        have heq : H.neighborFinset x ∩ (Z_rand ∪ B) = H.neighborFinset x \ W := by
          ext y
          simp only [W, Z_tot, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
        rw [heq]
        have h4 := hloss_nb x
        have hnn : 0 ≤ ρ * (H.degree x : ℝ) := mul_nonneg hρ_pos.le (Nat.cast_nonneg _)
        linarith only [h4, hnn])
      hbal_W h8Cext_ρ h8ρ_half hT8_small hT2_small
      (fun S hS => by
        obtain ⟨Sstar, hagree, hZ_en, hB_sub⟩ := h51_S S hS
        exact ⟨Sstar, hagree, hZ_en, hB_sub B j Finset.subset_union_right hB_rwMass⟩)
      hZ_52
  have hcompl_W : Finset.univ \ W = Z_tot := by
    ext x
    simp only [W, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
  exact ⟨W, hW_ne, hPW, hBW, hloss_nb, hloss_row, fun g hg => by rw [hcompl_W]; exact hZtot_loc g hg⟩

/-- **Section 5, Lemma 5.3 (`Spec.Prop_Lemma53`)** — fully unconditional! -/
theorem lemma53_main : Spec.Prop_Lemma53 := by
  classical
  intro ν C_P r hν0 hν1 hCP hr1
  obtain ⟨η₀, C_P', C_ext, hη₀_pos, _, hCP'_pos, hCext_pos, h51⟩ :=
    lemma51_main (1 / 2) 2 ν C_P (by norm_num) (by norm_num) hν0 hν1 hCP
  obtain ⟨C_52, hC52_pos, h52_all⟩ := lemma52_main
  obtain ⟨D₀_52, hD₀_52_ge, h52_D⟩ :=
    h52_all (1 / 2) 2 ν C_P r (by norm_num) (by norm_num) hν0 hν1 hCP hr1
  let C_53 : ℝ := 2 * (81 * C_ext + 6 * C_52 + 10)
  have hC53_pos : 0 < C_53 := by positivity
  refine ⟨C_P', C_53, hCP'_pos, hC53_pos, ?_⟩
  intro c_row C_row K_row hc_row hrow_le hK_row
  let c_all : ℝ := min (1 / 2) c_row
  let C_all : ℝ := max 2 C_row
  have hc_all_pos : 0 < c_all := lt_min (by norm_num) hc_row
  have hC_all_pos : 0 < C_all := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_left _ _)
  -- Threshold `D₀ ≥ max 64 D₀_52` depending only on `ν, C_P, r, c_row, C_row, K_row`.
  let ρ_cap : ℝ := min (1 / 10) (min (η₀ / 8) (1 / (16 * max 1 C_ext)))
  have hρ_cap_pos : 0 < ρ_cap := by
    refine lt_min (by norm_num) (lt_min (by positivity) ?_)
    have : 0 < max 1 C_ext := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  let m_Λ : ℝ := ν ^ 2 * Real.exp (-1)
  have hm_Λ_pos : 0 < m_Λ := mul_pos (sq_pos_of_pos hν0) (Real.exp_pos _)
  let D_rho : ℝ := Real.exp (Real.sqrt (1 / ρ_cap) + 1)
  let D_tail : ℝ := max ((1 / c_all + 1) ^ 5) ((4 * max (2 + K_row) 4) ^ 3)
  let D_supp : ℝ := max ((1 + (2 + K_row) * C_all) ^ 2) ((1 / c_all + 1) ^ 2)
  let D_spec : ℝ := max (10 * (r : ℝ)) (32 * (r : ℝ) / m_Λ ^ 2 + 1)
  let D₀ : ℝ := max (max 64 D₀_52) (max (max D_rho D_tail) (max D_supp D_spec))
  refine ⟨D₀, le_trans (le_max_left 64 D₀_52) (le_max_left _ _), ?_⟩
  intro D ρ hD_ge hρ_lo hρ_hi
  have hD64 : 64 ≤ D := le_trans (le_trans (le_max_left 64 D₀_52) (le_max_left _ _)) hD_ge
  have hD_52 : D₀_52 ≤ D := le_trans (le_trans (le_max_right 64 D₀_52) (le_max_left _ _)) hD_ge
  have hD_pos : 0 < D := by linarith
  have hD1 : 1 ≤ D := by linarith
  have hlogD_ge1 : 1 ≤ Real.log D := by
    have hexp1 : Real.exp 1 ≤ D := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) hexp1
    rwa [Real.log_exp] at this
  have hlogD_pos : 0 < Real.log D := by linarith
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (Real.rpow_pos_of_pos hD_pos _) hρ_lo
  have hρ_le_cap : ρ ≤ ρ_cap := by
    have hDrho : D_rho ≤ D :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
        (le_trans (le_max_right _ _) hD_ge)
    have hlog_ge : Real.sqrt (1 / ρ_cap) + 1 ≤ Real.log D := by
      have h := Real.log_le_log (Real.exp_pos _) hDrho
      rwa [Real.log_exp] at h
    have hsq_ge : 1 / ρ_cap ≤ (Real.log D) ^ 2 := by
      have h1 : Real.sqrt (1 / ρ_cap) ≤ Real.log D := by linarith
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at h2
    have hinv : ((Real.log D) ^ 2)⁻¹ ≤ ρ_cap := by
      have h := inv_anti₀ (by positivity) hsq_ge
      rwa [one_div, inv_inv] at h
    have hzpow : (Real.log D) ^ (-2 : ℤ) = ((Real.log D) ^ 2)⁻¹ := by
      rw [zpow_neg]; norm_cast
    rw [hzpow] at hρ_hi
    exact le_trans hρ_hi hinv
  have hρ_le10 : ρ ≤ 1 / 10 := le_trans hρ_le_cap (min_le_left _ _)
  have h8ρ_le_η₀ : 8 * ρ ≤ η₀ := by
    have h1 : ρ ≤ η₀ / 8 := le_trans hρ_le_cap (le_trans (min_le_right _ _) (min_le_left _ _))
    linarith
  have h8Cext_ρ : 8 * C_ext * ρ ≤ 1 / 2 := by
    have h1 : ρ ≤ 1 / (16 * max 1 C_ext) :=
      le_trans hρ_le_cap (le_trans (min_le_right _ _) (min_le_right _ _))
    have h2 : 1 / (16 * max 1 C_ext) ≤ 1 / (16 * C_ext) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
    have h3 : ρ ≤ 1 / (16 * C_ext) := le_trans h1 h2
    have h4 := (le_div_iff₀ (by positivity : 0 < 16 * C_ext)).mp h3
    linarith only [h4]
  have h8ρ_half : 8 * ρ ≤ 1 / 2 := by
    have h1 : ρ ≤ 1 / (16 * max 1 C_ext) :=
      le_trans hρ_le_cap (le_trans (min_le_right _ _) (min_le_right _ _))
    have h2 : 1 / (16 * max 1 C_ext) ≤ 1 / 16 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [le_max_left (1 : ℝ) C_ext])
    linarith only [h1, h2]
  have hDinv_le_ρ : D⁻¹ ≤ ρ := by
    have h1 : D⁻¹ ≤ D ^ (-(1 / 20 : ℝ)) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
    exact le_trans h1 hρ_lo
  -- Contraction factor `Λ = 2 √(2 r D) / ((1/2) D) ≤ ν² exp(-1)`.
  let Λ : ℝ := 2 * Real.sqrt ((r : ℝ) * 2 * D) / ((1 / 2 : ℝ) * D)
  have hΛ_nn : 0 ≤ Λ := by positivity
  have hΛ_le : Λ ≤ m_Λ := by
    have hD_spec1 : D_spec ≤ D :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hD_ge))
    have hD_spec : 32 * (r : ℝ) / m_Λ ^ 2 + 1 ≤ D := le_trans (le_max_right _ _) hD_spec1
    have h1 : 32 * (r : ℝ) ≤ D * m_Λ ^ 2 := by
      have h := (div_le_iff₀ (sq_pos_of_pos hm_Λ_pos)).mp (by linarith : 32 * (r : ℝ) / m_Λ ^ 2 ≤ D)
      linarith
    have hsq : Λ ^ 2 ≤ m_Λ ^ 2 := by
      have hrD_nn : 0 ≤ (r : ℝ) * 2 * D := by positivity
      have hΛ2 : Λ ^ 2 = 32 * (r : ℝ) * D / D ^ 2 := by
        simp only [Λ]
        rw [div_pow, mul_pow, Real.sq_sqrt hrD_nn]
        ring
      rw [hΛ2, div_le_iff₀ (sq_pos_of_pos hD_pos)]
      nlinarith only [h1, hD_pos]
    exact le_of_sq_le_sq hsq hm_Λ_pos.le
  -- Instantiate Lemma 5.2 at `(D, δ = 1/4)`.
  obtain ⟨M_g_52, T₀_52, hMg52_pos, hT052_ge2, h52⟩ :=
    h52_D D (1 / 4) hD_52 (by norm_num) (by norm_num)
  -- Separation and concentration parameters depending ONLY on `D, ρ, ν, C_P, r, c_row, C_row, K_row`.
  let Δ_H : ℕ := Nat.floor (2 * D)
  let K_ext : ℕ := Nat.floor (K_row * C_row * D ^ 2)
  let L_sep : ℝ := Real.log ((Δ_H + 1 : ℕ) : ℝ)
  have hLsep_nn : 0 ≤ L_sep := Real.log_nonneg (by exact_mod_cast Nat.succ_pos Δ_H)
  let A_sep : ℕ := Nat.ceil (400 * L_sep) + 4
  have hlog52_pos : 0 < Real.log (5 / 2 : ℝ) := Real.log_pos (by norm_num)
  let M_g : ℝ := max (max M_g_52 300) (max 52 (3 * ((A_sep : ℝ) + 4) / Real.log (5 / 2 : ℝ) + 6))
  have hMg_pos : 0 < M_g := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 300)
    (le_trans (le_max_right _ _) (le_max_left _ _))
  let C_sep : ℝ := 8192 * (D ^ (30 : ℕ) + 1) * (2 * Real.exp (4 * L_sep) + (K_ext : ℝ)) ^ 2
  let T_sep : ℝ := max (C_sep + 2) (Real.exp (3 * Real.log (5 / 2 : ℝ) + 2))
  let T_conc : ℝ := max (D ^ (30 : ℕ) + 2) (max (16 * C_P * D + 2) (4 * (4 + Real.log 4) + 2))
  let T₀ : ℝ := max (max T₀_52 3) (max T_sep T_conc)
  refine ⟨M_g, T₀, hMg_pos, le_trans hT052_ge2 (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro T hT_ge V _ _ _ H _ L R _ _ bp extraRows hV_exp hcyc hP hdeg_rho hrow_card hrow_deg
  have hT_52 : T₀_52 ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT_ge
  have hT3 : 3 ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT_ge
  have hT2 : 2 ≤ T := by linarith
  have hT_pos : 0 < T := by linarith
  have hTD30 : D ^ (30 : ℕ) + 2 ≤ T :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hT_ge))
  have hTD : D ≤ T := by
    have hD_le_D30 : D ≤ D ^ (30 : ℕ) := by
      have := pow_le_pow_right₀ hD1 (by norm_num : 1 ≤ 30)
      simpa using this
    linarith only [hD_le_D30, hTD30]
  have hlogT_ge1 : 1 ≤ Real.log T := by
    have hexp1 : Real.exp 1 ≤ T := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) hexp1
    rwa [Real.log_exp] at this
  have hlogT_pos : 0 < Real.log T := by linarith
  -- Degree bounds `(1/2) D ≤ d_x ≤ 2 D` and `5 r ≤ d_x`.
  have hdeg_bounds : ∀ x : V, (1 / 2 : ℝ) * D ≤ (H.degree x : ℝ) ∧ (H.degree x : ℝ) ≤ 2 * D := by
    intro x
    have h1 := abs_le.mp (hdeg_rho x)
    have hlo : (1 / 2 : ℝ) ≤ (H.degree x : ℝ) / D := by linarith only [h1.1, hρ_le10]
    have hhi : (H.degree x : ℝ) / D ≤ 2 := by linarith only [h1.2, hρ_le10]
    exact ⟨(le_div_iff₀ hD_pos).mp hlo, (div_le_iff₀ hD_pos).mp hhi⟩
  have hdeg_pos : ∀ x : V, 0 < H.degree x := fun x =>
    Nat.cast_pos.mp (lt_of_lt_of_le (by linarith : (0 : ℝ) < (1 / 2 : ℝ) * D) (hdeg_bounds x).1)
  have hdeg_le_ΔH : ∀ x : V, H.degree x ≤ Δ_H := fun x => Nat.le_floor (hdeg_bounds x).2
  have hmin_5r : ∀ x : V, 5 * r ≤ H.degree x := by
    intro x
    have hD_spec1 : D_spec ≤ D :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hD_ge))
    have h10r : 10 * (r : ℝ) ≤ D := le_trans (le_max_left _ _) hD_spec1
    have h1 : ((5 * r : ℕ) : ℝ) ≤ (H.degree x : ℝ) := by
      push_cast
      linarith only [h10r, (hdeg_bounds x).1]
    exact_mod_cast h1
  -- =========================================================================
  -- STEP 1: Build `allRows`, target marginals `p`, and restoration fixed point
  -- =========================================================================
  let allRows : Finset (Finset V) := (Finset.univ.image (fun x : V => H.neighborFinset x)) ∪ extraRows
  have hrow_all_bounds : ∀ A ∈ allRows, c_all * D ≤ (A.card : ℝ) ∧ (A.card : ℝ) ≤ C_all * D := by
    intro A hA
    rcases Finset.mem_union.mp hA with hN | hE
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hN
      rw [H.card_neighborFinset_eq_degree]
      exact ⟨le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hD_pos.le) (hdeg_bounds x).1,
        le_trans (hdeg_bounds x).2 (mul_le_mul_of_nonneg_right (le_max_left _ _) hD_pos.le)⟩
    · exact ⟨le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hD_pos.le) (hrow_card A hE).1,
        le_trans (hrow_card A hE).2 (mul_le_mul_of_nonneg_right (le_max_right _ _) hD_pos.le)⟩
  have hrow_all_deg : ∀ x : V, ((allRows.filter (fun A => x ∈ A)).card : ℝ) ≤ (2 + K_row) * D := by
    intro x
    have hsub : allRows.filter (fun A => x ∈ A) ⊆
        (H.neighborFinset x).image (fun y => H.neighborFinset y) ∪ extraRows.filter (fun A => x ∈ A) := by
      intro A hA
      obtain ⟨hA_all, hxA⟩ := Finset.mem_filter.mp hA
      rcases Finset.mem_union.mp hA_all with hN | hE
      · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hN
        have hxy : y ∈ H.neighborFinset x :=
          (SimpleGraph.mem_neighborFinset H x y).mpr ((SimpleGraph.mem_neighborFinset H y x).mp hxA).symm
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y, hxy, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hE, hxA⟩)
    have hcard : (allRows.filter (fun A => x ∈ A)).card ≤
        H.degree x + (extraRows.filter (fun A => x ∈ A)).card := by
      calc (allRows.filter (fun A => x ∈ A)).card
          ≤ ((H.neighborFinset x).image (fun y => H.neighborFinset y) ∪
              extraRows.filter (fun A => x ∈ A)).card := Finset.card_le_card hsub
        _ ≤ ((H.neighborFinset x).image (fun y => H.neighborFinset y)).card +
              (extraRows.filter (fun A => x ∈ A)).card := Finset.card_union_le _ _
        _ ≤ (H.neighborFinset x).card + (extraRows.filter (fun A => x ∈ A)).card :=
              Nat.add_le_add_right Finset.card_image_le _
        _ = H.degree x + (extraRows.filter (fun A => x ∈ A)).card := by
              rw [H.card_neighborFinset_eq_degree]
    have hcard_r : ((allRows.filter (fun A => x ∈ A)).card : ℝ) ≤
        (H.degree x : ℝ) + ((extraRows.filter (fun A => x ∈ A)).card : ℝ) := by exact_mod_cast hcard
    linarith only [hcard_r, (hdeg_bounds x).2, hrow_deg x]
  let p : V → ℝ := fun x => (1 - ρ) * (H.degree x : ℝ) / D
  have hp_lo : ∀ x : V, 1 - 3 * ρ / 2 ≤ p x := fun x => by
    have h1 := (abs_le.mp (hdeg_rho x)).1
    have h2 : p x = (1 - ρ) * ((H.degree x : ℝ) / D) := by simp only [p]; ring
    rw [h2]
    nlinarith only [h1, hρ_pos, hρ_le10]
  have hp_hi : ∀ x : V, p x ≤ 1 - ρ / 2 := fun x => by
    have h1 := (abs_le.mp (hdeg_rho x)).2
    have h2 : p x = (1 - ρ) * ((H.degree x : ℝ) / D) := by simp only [p]; ring
    rw [h2]
    nlinarith only [h1, hρ_pos, hρ_le10]
  have htail_bound := lemma53_row_tail_bound hc_all_pos hK_row hD64
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hD_ge)))
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hD_ge)))
    hρ_lo
  let ξ : ℝ := Real.exp (-D ^ (7 / 10 : ℝ))
  have hrow_tail : ∀ x : V,
      ∑ A ∈ allRows.filter (fun A => x ∈ A), Real.exp (-2 * ρ ^ 2 * (A.card : ℝ)) ≤ ξ := by
    intro x
    calc ∑ A ∈ allRows.filter (fun A => x ∈ A), Real.exp (-2 * ρ ^ 2 * (A.card : ℝ))
        ≤ ∑ _A ∈ allRows.filter (fun A => x ∈ A), Real.exp (-2 * ρ ^ 2 * (c_all * D)) := by
          refine Finset.sum_le_sum fun A hA => Real.exp_le_exp.mpr ?_
          have hlo := (hrow_all_bounds A (Finset.mem_filter.mp hA).1).1
          nlinarith only [hlo, sq_nonneg ρ]
      _ = ((allRows.filter (fun A => x ∈ A)).card : ℝ) * Real.exp (-2 * ρ ^ 2 * (c_all * D)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 + K_row) * D * Real.exp (-2 * ρ ^ 2 * (c_all * D)) :=
          mul_le_mul_of_nonneg_right (hrow_all_deg x) (Real.exp_pos _).le
      _ ≤ ξ := htail_bound.2.2
  obtain ⟨q, hq0, hq1, hX_mean⟩ := restoration_fixed_point allRows p hρ_pos hρ_le10
    htail_bound.1 htail_bound.2.1 hp_lo hp_hi
    (fun A hA => Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos hc_all_pos hD_pos) (hrow_all_bounds A hA).1))
    hrow_tail
  let Q : V → FinProbSpace Bool := fun y => FinProbSpace.bernoulli (q y) (hq0 y) (hq1 y)
  let P := FinProbSpace.pi Q
  let X : V → (V → Bool) → ℝ := fun x ω =>
    if ω x = true ∨ ∃ A ∈ allRows, x ∈ A ∧
        3 * ρ * (A.card : ℝ) < ((A.filter (fun y => !ω y)).card : ℝ)
    then 1 else 0
  let rowSupp : V → Finset V := fun x => insert x ((allRows.filter (fun A => x ∈ A)).biUnion id)
  have hX_supp : ∀ x ω₁ ω₂, (∀ u ∈ rowSupp x, ω₁ u = ω₂ u) → X x ω₁ = X x ω₂ := by
    intro x ω₁ ω₂ heq
    have hx_eq : ω₁ x = ω₂ x := heq x (Finset.mem_insert_self x _)
    have hfilt_eq : ∀ A ∈ allRows, x ∈ A →
        A.filter (fun y => !ω₁ y) = A.filter (fun y => !ω₂ y) := by
      intro A hA hxA
      refine Finset.filter_congr fun y hy => ?_
      have hy_supp : y ∈ rowSupp x := Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hxA⟩, hy⟩)
      rw [heq y hy_supp]
    simp only [X, hx_eq]
    congr 1
    refine propext (or_congr_right (exists_congr fun A => and_congr_right fun hA =>
      and_congr_right fun hxA => by rw [hfilt_eq A hA hxA]))
  have hrowSupp_card : ∀ x : V, ((rowSupp x).card : ℝ) ≤ 1 + (2 + K_row) * C_all * D ^ 2 := by
    intro x
    have h1 : (rowSupp x).card ≤ 1 + ((allRows.filter (fun A => x ∈ A)).biUnion id).card :=
      le_trans (Finset.card_insert_le _ _) (by omega)
    have h2 : (((allRows.filter (fun A => x ∈ A)).biUnion id).card : ℝ) ≤
        (2 + K_row) * C_all * D ^ 2 := by
      have hbi : ((allRows.filter (fun A => x ∈ A)).biUnion id).card ≤
          ∑ A ∈ allRows.filter (fun A => x ∈ A), A.card := Finset.card_biUnion_le
      have hbi_r : (((allRows.filter (fun A => x ∈ A)).biUnion id).card : ℝ) ≤
          ∑ A ∈ allRows.filter (fun A => x ∈ A), (A.card : ℝ) := by exact_mod_cast hbi
      calc (((allRows.filter (fun A => x ∈ A)).biUnion id).card : ℝ)
          ≤ ∑ A ∈ allRows.filter (fun A => x ∈ A), (A.card : ℝ) := hbi_r
        _ ≤ ∑ _A ∈ allRows.filter (fun A => x ∈ A), (C_all * D) :=
            Finset.sum_le_sum fun A hA => (hrow_all_bounds A (Finset.mem_filter.mp hA).1).2
        _ = ((allRows.filter (fun A => x ∈ A)).card : ℝ) * (C_all * D) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 + K_row) * D) * (C_all * D) :=
            mul_le_mul_of_nonneg_right (hrow_all_deg x) (by positivity)
        _ = (2 + K_row) * C_all * D ^ 2 := by ring
    have h1r : ((rowSupp x).card : ℝ) ≤ 1 + (((allRows.filter (fun A => x ∈ A)).biUnion id).card : ℝ) := by
      exact_mod_cast h1
    linarith only [h1r, h2]
  have hdep_rowSupp : ∀ x : V,
      ((Finset.univ.filter (fun y : V => y ≠ x ∧ (rowSupp x ∩ rowSupp y).Nonempty)).card : ℝ) ≤
        D ^ (30 : ℕ) := by
    intro x
    have hsub : Finset.univ.filter (fun y : V => y ≠ x ∧ (rowSupp x ∩ rowSupp y).Nonempty) ⊆
        (rowSupp x).biUnion rowSupp := by
      intro y hy
      obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hy).2.2
      rw [Finset.mem_inter] at hu
      have hy_u : y ∈ rowSupp u := by
        simp only [rowSupp, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_filter, id_eq] at hu ⊢
        rcases hu.2 with rfl | ⟨A, ⟨hA, hyA⟩, huA⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨A, ⟨hA, huA⟩, hyA⟩
      exact Finset.mem_biUnion.mpr ⟨u, hu.1, hy_u⟩
    have hcard : (Finset.univ.filter (fun y : V => y ≠ x ∧ (rowSupp x ∩ rowSupp y).Nonempty)).card ≤
        ∑ u ∈ rowSupp x, (rowSupp u).card :=
      le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    have hcard_r : ((Finset.univ.filter (fun y : V => y ≠ x ∧ (rowSupp x ∩ rowSupp y).Nonempty)).card : ℝ) ≤
        ∑ u ∈ rowSupp x, ((rowSupp u).card : ℝ) := by exact_mod_cast hcard
    have hD_supp : (1 + (2 + K_row) * C_all) ^ 2 ≤ D :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hD_ge))
    have hbound1 : 1 + (2 + K_row) * C_all * D ^ 2 ≤ (1 + (2 + K_row) * C_all) * D ^ 2 := by
      have hD2 : 1 ≤ D ^ 2 := one_le_pow₀ hD1
      nlinarith only [hD2]
    have hB_nn : 0 ≤ 1 + (2 + K_row) * C_all * D ^ 2 := by
      exact add_nonneg zero_le_one
        (mul_nonneg (mul_nonneg (by linarith only [hK_row]) hC_all_pos.le) (sq_nonneg D))
    calc ((Finset.univ.filter (fun y : V => y ≠ x ∧ (rowSupp x ∩ rowSupp y).Nonempty)).card : ℝ)
        ≤ ∑ u ∈ rowSupp x, ((rowSupp u).card : ℝ) := hcard_r
      _ ≤ ∑ _u ∈ rowSupp x, (1 + (2 + K_row) * C_all * D ^ 2) :=
          Finset.sum_le_sum fun u _ => hrowSupp_card u
      _ = ((rowSupp x).card : ℝ) * (1 + (2 + K_row) * C_all * D ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (1 + (2 + K_row) * C_all * D ^ 2) ^ 2 := by
          have hsq : (1 + (2 + K_row) * C_all * D ^ 2) ^ 2 =
              (1 + (2 + K_row) * C_all * D ^ 2) * (1 + (2 + K_row) * C_all * D ^ 2) := sq _
          rw [hsq]
          exact mul_le_mul_of_nonneg_right (hrowSupp_card x) hB_nn
      _ ≤ ((1 + (2 + K_row) * C_all) * D ^ 2) ^ 2 :=
          pow_le_pow_left₀ hB_nn hbound1 2
      _ = (1 + (2 + K_row) * C_all) ^ 2 * D ^ 4 := by ring
      _ ≤ D * D ^ 4 := mul_le_mul_of_nonneg_right hD_supp (by positivity)
      _ = D ^ 5 := by ring
      _ ≤ D ^ (30 : ℕ) := pow_le_pow_right₀ hD1 (by norm_num)
  -- Deterministic row-loss bound for every `ω` and every `A ∈ allRows`.
  have hZ_rand_row : ∀ ω : V → Bool, ∀ A ∈ allRows,
      ((A.filter (fun y => X y ω = 0)).card : ℝ) ≤ 3 * ρ * (A.card : ℝ) := by
    intro ω A hA
    by_contra hgt
    push Not at hgt
    have hsub : A.filter (fun y => X y ω = 0) ⊆ A.filter (fun y => !ω y) := by
      intro y hy
      obtain ⟨hyA, hX0⟩ := Finset.mem_filter.mp hy
      refine Finset.mem_filter.mpr ⟨hyA, ?_⟩
      simp only [X] at hX0
      cases hωy : ω y
      · simp
      · simp [hωy] at hX0
    have hgt_f : 3 * ρ * (A.card : ℝ) < ((A.filter (fun y => !ω y)).card : ℝ) :=
      lt_of_lt_of_le hgt (by exact_mod_cast Finset.card_le_card hsub)
    have hemp : A.filter (fun y => X y ω = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro y hyA
      have hX1 : X y ω = 1 := by
        have hcond : ω y = true ∨ ∃ A ∈ allRows, y ∈ A ∧
            3 * ρ * (A.card : ℝ) < ((A.filter (fun z => !ω z)).card : ℝ) :=
          Or.inr ⟨A, hA, hyA, hgt_f⟩
        simp only [X, hcond, ↓reduceIte]
      linarith only [hX1]
    rw [hemp, Finset.card_empty, Nat.cast_zero] at hgt
    have hnn : 0 ≤ 3 * ρ * (A.card : ℝ) := by positivity
    linarith only [hgt, hnn]
  -- =========================================================================
  -- STEP 2: Three high-probability events (each failure prob < 1/4)
  -- =========================================================================
  let z : V → (V → Bool) → ℝ := fun x ω => partSign L x * D * (X x ω - p x) / (H.degree x : ℝ)
  have hz_abs : ∀ x ω, |z x ω| ≤ 4 := by
    intro x ω
    have hd_pos : (0 : ℝ) < (H.degree x : ℝ) := Nat.cast_pos.mpr (hdeg_pos x)
    have hsign : |partSign L x| = 1 := by unfold partSign; split_ifs <;> norm_num
    have hD_div : D / (H.degree x : ℝ) ≤ 2 := by rw [div_le_iff₀ hd_pos]; linarith only [(hdeg_bounds x).1]
    have hX01 : 0 ≤ X x ω ∧ X x ω ≤ 1 := by dsimp only [X]; split_ifs <;> constructor <;> norm_num
    have hp01 : 0 ≤ p x ∧ p x ≤ 1 :=
      ⟨by linarith only [hp_lo x, hρ_le10], by linarith only [hp_hi x, hρ_pos]⟩
    have hdiff : |X x ω - p x| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith only [hX01.1, hX01.2, hp01.1, hp01.2]
    have hrew : z x ω = partSign L x * (D / (H.degree x : ℝ)) * (X x ω - p x) := by
      simp only [z]; ring
    rw [hrew, abs_mul, abs_mul, hsign, one_mul, abs_of_nonneg (div_nonneg hD_pos.le hd_pos.le)]
    have hnn1 : 0 ≤ D / (H.degree x : ℝ) := div_nonneg hD_pos.le hd_pos.le
    have hnn2 : 0 ≤ |X x ω - p x| := abs_nonneg _
    nlinarith only [hD_div, hdiff, hnn1, hnn2]
  have hPz_abs : ∀ ω x, |rwOp H (fun v => z v ω) x| ≤ 6 * ρ := by
    intro ω x
    have hd_pos : (0 : ℝ) < (H.degree x : ℝ) := Nat.cast_pos.mpr (hdeg_pos x)
    unfold rwOp
    rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
    have hNx_mem : H.neighborFinset x ∈ allRows :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)
    have hNx_Z := hZ_rand_row ω (H.neighborFinset x) hNx_mem
    rw [H.card_neighborFinset_eq_degree] at hNx_Z
    have hpt : ∀ y ∈ H.neighborFinset x,
        |z y ω| ≤ 3 * ρ + (if X y ω = 0 then (1 : ℝ) else 0) := by
      intro y _
      have hdy_pos : (0 : ℝ) < (H.degree y : ℝ) := Nat.cast_pos.mpr (hdeg_pos y)
      have hsign : |partSign L y| = 1 := by unfold partSign; split_ifs <;> norm_num
      have hD_div : D / (H.degree y : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hdy_pos]; linarith only [(hdeg_bounds y).1]
      have hrew : z y ω = partSign L y * (D / (H.degree y : ℝ)) * (X y ω - p y) := by
        simp only [z]; ring
      rw [hrew, abs_mul, abs_mul, hsign, one_mul, abs_of_nonneg (div_nonneg hD_pos.le hdy_pos.le)]
      by_cases hX0 : X y ω = 0
      · simp only [hX0, ↓reduceIte, zero_sub, abs_neg]
        have hmul_eq : D / (H.degree y : ℝ) * |p y| = 1 - ρ := by
          have hp_nn : 0 ≤ p y := by linarith [hp_lo y, hρ_le10]
          rw [abs_of_nonneg hp_nn]
          simp only [p]
          field_simp [ne_of_gt hD_pos, ne_of_gt hdy_pos]
        rw [hmul_eq]
        linarith only [hρ_pos]
      · have hX1 : X y ω = 1 := by
          dsimp only [X] at hX0 ⊢
          split_ifs at hX0 ⊢ <;> [rfl; exact absurd rfl hX0]
        simp only [hX0, ↓reduceIte, add_zero]
        rw [hX1]
        have hdiff : |1 - p y| ≤ 3 * ρ / 2 := by
          rw [abs_le]; constructor <;> linarith only [hp_lo y, hp_hi y, hρ_pos]
        have hnn : 0 ≤ D / (H.degree y : ℝ) := div_nonneg hD_pos.le hdy_pos.le
        have hdiff_nn : 0 ≤ |1 - p y| := abs_nonneg _
        nlinarith only [hD_div, hdiff, hnn, hdiff_nn]
    calc |∑ y ∈ H.neighborFinset x, z y ω|
        ≤ ∑ y ∈ H.neighborFinset x, |z y ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y ∈ H.neighborFinset x, (3 * ρ + if X y ω = 0 then (1 : ℝ) else 0) :=
          Finset.sum_le_sum hpt
      _ = 3 * ρ * (H.degree x : ℝ) + (((H.neighborFinset x).filter (fun y => X y ω = 0)).card : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, H.card_neighborFinset_eq_degree, nsmul_eq_mul,
            ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          ring
      _ ≤ 6 * ρ * (H.degree x : ℝ) := by linarith only [hNx_Z]
  -- Event 1 (`bad1`): Lemma 5.2 signed-sum failure (`prob < 1/4`).
  let bad1 : Finset (V → Bool) :=
    Finset.univ.filter (fun ω =>
      ∃ S : Finset V,
        let f : V → ℝ := fun v => if v ∈ S then 1 else 0
        C_52 * (6 * ρ) * Real.log D * dirichletEnergy H f +
          T ^ (-10 : ℤ) * degNormSq H f <
          |degInner H f (rwOp H (fun v => z v ω))|)
  have hbad1_prob : P.prob bad1 < 1 / 4 := by
    have hb_lo : D ^ (-(1 / 10 : ℝ)) ≤ 6 * ρ := by
      have h1 : D ^ (-(1 / 10 : ℝ)) ≤ D ^ (-(1 / 20 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
      linarith only [h1, hρ_lo, hρ_pos]
    have hb_hi : 6 * ρ ≤ 1 := by linarith only [hρ_le10]
    have hcyc_52 : bp.SatisfiesCycleCond (Nat.ceil (M_g_52 * Real.log T)) := by
      intro x C hC hlen
      have hle : Nat.ceil (M_g_52 * Real.log T) ≤ Nat.ceil (M_g * Real.log T) :=
        Nat.ceil_le_ceil (mul_le_mul_of_nonneg_right
          (le_trans (le_max_left _ _) (le_max_left _ _)) hlogT_pos.le)
      exact hcyc x C hC (le_trans hlen hle)
    exact h52 T (6 * ρ) hT_52 hb_lo hb_hi H L R bp Q rowSupp z hV_exp hcyc_52 hdeg_bounds hP
      hdep_rowSupp
      (fun x ω₁ ω₂ heq => by simp only [z, hX_supp x ω₁ ω₂ heq])
      (fun x => by
        dsimp only [z]
        have hrew : (fun ω => partSign L x * D * (X x ω - p x) / (H.degree x : ℝ)) =
            (fun ω => (partSign L x * D / (H.degree x : ℝ)) * (X x ω - p x)) := by
          ext ω; ring
        rw [hrew, P.expect_smul, P.expect_sub, hX_mean x, P.expect_const, sub_self, mul_zero])
      hz_abs hPz_abs
  -- Event 2 (`bad2`): `Conc43` local-Dirichlet concentration on `Z_rand` (`prob < 1/4`).
  let bad2 : Finset (V → Bool) :=
    Finset.univ.filter (fun ω =>
      ∃ g ∈ Spec.spectralSubspace H ν,
        T⁻¹ * dirichletEnergy H g <
          |∑ x : V, ((1 - X x ω) - P.expect (fun ω' => 1 - X x ω')) * localDirichlet H x g|)
  have hbad2_prob : P.prob bad2 < 1 / 4 := by
    let Δ_row : ℕ := Nat.floor (D ^ (30 : ℕ))
    let k_loc : ℕ := 12 * Nat.ceil (Real.log T)
    have h2kloc1 : 2 * k_loc + 1 ≤ Nat.ceil (M_g * Real.log T) := by
      have hceil_le : (Nat.ceil (Real.log T) : ℝ) ≤ 2 * Real.log T := by
        linarith only [Nat.ceil_lt_add_one hlogT_pos.le, hlogT_ge1]
      have h1 : ((2 * k_loc + 1 : ℕ) : ℝ) ≤ 52 * Real.log T := by
        simp only [k_loc]; push_cast; linarith only [hceil_le, hlogT_ge1]
      have h2 : 52 * Real.log T ≤ M_g * Real.log T :=
        mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) hlogT_pos.le
      exact_mod_cast le_trans (le_trans h1 h2) (Nat.le_ceil _)
    have hbound_Z : ∀ x ω, ∀ g ∈ Spec.spectralSubspace H ν,
        (1 - X x ω) * localDirichlet H x g ≤ (T ^ (8 : ℕ))⁻¹ * dirichletEnergy H g := by
      intro x ω g hgL
      have ha_le1 : 1 - X x ω ≤ 1 := by dsimp only [X]; split_ifs <;> norm_num
      have hβ : Spec.rwMassLe H k_loc {x} (4 * ν ^ (2 * k_loc) * Real.exp (-(k_loc : ℝ))) := by
        intro u
        simp only [Spec.rwMass, Finset.sum_singleton]
        have h41 := eq41_rwPow_le_of_cycleCond bp hr1 hcyc (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 2) hD_pos
          (fun v => (hdeg_bounds v).1) (fun v => (hdeg_bounds v).2) k_loc h2kloc1 u x
        have hpow : Λ ^ k_loc ≤ ν ^ (2 * k_loc) * Real.exp (-(k_loc : ℝ)) := by
          have h1 : Λ ^ k_loc ≤ m_Λ ^ k_loc := pow_le_pow_left₀ hΛ_nn hΛ_le k_loc
          dsimp only [m_Λ] at h1
          rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul] at h1
          simpa [mul_neg, mul_one] using h1
        have hratio : (2 : ℝ) / (1 / 2 : ℝ) = 4 := by norm_num
        rw [hratio] at h41
        linarith only [h41, mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 4)]
      have h42 := eq42_localDirichlet_on_subset H hdeg_pos hν0 hCP.le hP hgL hβ
      simp only [Finset.sum_singleton] at h42
      have hcancel : ν ^ (2 * k_loc) * ν ^ (-(2 * (k_loc : ℤ))) = 1 := by
        have hpow : ν ^ (2 * k_loc) = ν ^ (2 * (k_loc : ℤ)) := by rw [← zpow_natCast]; norm_cast
        rw [hpow, ← zpow_add₀ (ne_of_gt hν0), add_neg_cancel, zpow_zero]
      have hrew : 4 * C_P * T ^ 2 * (4 * ν ^ (2 * k_loc) * Real.exp (-(k_loc : ℝ))) *
          ν ^ (-(2 * (k_loc : ℤ))) * dirichletEnergy H g =
          16 * C_P * T ^ 2 * Real.exp (-(k_loc : ℝ)) * dirichletEnergy H g := by
        calc 4 * C_P * T ^ 2 * (4 * ν ^ (2 * k_loc) * Real.exp (-(k_loc : ℝ))) *
              ν ^ (-(2 * (k_loc : ℤ))) * dirichletEnergy H g
            = 16 * C_P * T ^ 2 * Real.exp (-(k_loc : ℝ)) *
                (ν ^ (2 * k_loc) * ν ^ (-(2 * (k_loc : ℤ)))) * dirichletEnergy H g := by ring
          _ = 16 * C_P * T ^ 2 * Real.exp (-(k_loc : ℝ)) * dirichletEnergy H g := by
              rw [hcancel, mul_one]
      rw [hrew] at h42
      have hexp_le : Real.exp (-(k_loc : ℝ)) ≤ (T ^ (12 : ℕ))⁻¹ := by
        have hk_ge : (12 : ℝ) * Real.log T ≤ (k_loc : ℝ) := by
          simp only [k_loc]; push_cast; linarith [Nat.le_ceil (Real.log T)]
        have heq : Real.exp (-((12 : ℕ) : ℝ) * Real.log T) = (T ^ (12 : ℕ))⁻¹ := by
          rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hT_pos]
        rw [← heq]
        exact Real.exp_le_exp.mpr (by push_cast; linarith only [hk_ge])
      have hT_CP : 16 * C_P ≤ T ^ 2 := by
        have h1 : 16 * C_P * D + 2 ≤ T :=
          le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hT_ge)))
        nlinarith only [h1, hD64, hCP, hT2]
      have hcoef : 16 * C_P * T ^ 2 * (T ^ (12 : ℕ))⁻¹ ≤ (T ^ (8 : ℕ))⁻¹ := by
        have h1 := mul_le_mul_of_nonneg_right hT_CP (by positivity : 0 ≤ T ^ 2 * (T ^ (12 : ℕ))⁻¹)
        have h2 : T ^ 2 * (T ^ 2 * (T ^ (12 : ℕ))⁻¹) = (T ^ (8 : ℕ))⁻¹ := by
          have h12 : T ^ (12 : ℕ) = T ^ 4 * T ^ (8 : ℕ) := by rw [← pow_add]
          rw [h12]
          field_simp [ne_of_gt hT_pos]
        linarith only [h1, h2]
      calc (1 - X x ω) * localDirichlet H x g
          ≤ 1 * localDirichlet H x g :=
            mul_le_mul_of_nonneg_right ha_le1 (localDirichlet_nonneg H x g)
        _ = localDirichlet H x g := one_mul _
        _ ≤ 16 * C_P * T ^ 2 * Real.exp (-(k_loc : ℝ)) * dirichletEnergy H g := h42
        _ ≤ 16 * C_P * T ^ 2 * (T ^ (12 : ℕ))⁻¹ * dirichletEnergy H g :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (by positivity))
              (dirichletEnergy_nonneg H g)
        _ ≤ (T ^ (8 : ℕ))⁻¹ * dirichletEnergy H g :=
            mul_le_mul_of_nonneg_right hcoef (dirichletEnergy_nonneg H g)
    have hmean_Z : ∀ g ∈ Spec.spectralSubspace H ν,
        ∑ x : V, P.expect (fun ω' => 1 - X x ω') * localDirichlet H x g ≤
          (3 * ρ) * dirichletEnergy H g := by
      intro g _
      calc ∑ x : V, P.expect (fun ω' => 1 - X x ω') * localDirichlet H x g
          ≤ ∑ x : V, (3 * ρ / 2) * localDirichlet H x g := by
            refine Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_right ?_ (localDirichlet_nonneg H x g)
            rw [P.expect_sub, P.expect_const, hX_mean x]
            linarith only [hp_lo x]
        _ = (3 * ρ / 2) * ∑ x : V, localDirichlet H x g := (Finset.mul_sum _ _ _).symm
        _ = (3 * ρ) * dirichletEnergy H g := by unfold dirichletEnergy; ring
    have h43 := conc43_localDirichlet H (Spec.spectralSubspace H ν) hP hdeg_pos Q rowSupp
      (fun x => Nat.le_floor (hdep_rowSupp x))
      (fun x ω => 1 - X x ω)
      (fun x ω => by dsimp only [X]; split_ifs <;> norm_num)
      (fun x ω₁ ω₂ heq => by rw [hX_supp x ω₁ ω₂ heq])
      (by positivity : 0 < (T ^ (8 : ℕ))⁻¹) (by positivity : 0 ≤ 3 * ρ) (inv_pos.mpr hT_pos)
      hbound_Z hmean_Z
    have hC_le : ((Δ_row + 1 : ℕ) : ℝ) ≤ T ^ (1 : ℕ) := by
      have hfl : (Δ_row : ℝ) ≤ D ^ (30 : ℕ) := Nat.floor_le (by positivity)
      push_cast
      linarith only [hfl, hTD30]
    have hT_large : 2 * (3 * ρ + 1) * (((1 : ℕ) : ℝ) + 3 + max 0 (Real.log ((1 : ℕ) / (1 / 4 : ℝ)))) ≤ T := by
      have h1 : 4 * (4 + Real.log 4) + 2 ≤ T :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hT_ge)))
      have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have hrew : ((1 : ℕ) : ℝ) / (1 / 4 : ℝ) = 4 := by norm_num
      rw [hrew, max_eq_right hlog4_nn]
      push_cast
      nlinarith only [h1, hρ_le10, hlog4_nn]
    have htail := bernstein_tail_43_lt hT2 (Nat.succ_pos Δ_row) Nat.one_pos hV_exp hC_le
      (by positivity : 0 < (T ^ (8 : ℕ))⁻¹)
      (by rw [inv_mul_cancel₀ (pow_pos hT_pos _).ne'])
      (by positivity : 0 ≤ 3 * ρ) (by norm_num : (0 : ℝ) < 1 / 4) hT_large
    simp only [Nat.cast_one, one_mul] at htail
    exact lt_of_le_of_lt h43 htail
  -- Event 3 (`bad3`): Chebyshev bound for imbalance `|∑ partSign L x * X x ω| < M_imb` (`prob < 1/4`).
  let M_imb : ℝ := Real.sqrt (8 * (D ^ (30 : ℕ) + 1) * (Fintype.card V : ℝ))
  have hM_imb_pos : 0 < M_imb := Real.sqrt_pos.mpr
    (mul_pos (by positivity) (Nat.cast_pos.mpr Fintype.card_pos))
  let bad3 : Finset (V → Bool) :=
    Finset.univ.filter (fun ω => M_imb ≤ |∑ x : V, partSign L x * X x ω|)
  have hbad3_prob : P.prob bad3 < 1 / 4 := by
    have hp_bal : ∑ x : V, partSign L x * p x = 0 := by
      have h1 : ∑ x : V, partSign L x * p x = ((1 - ρ) / D) * ∑ x : V, partSign L x * (H.degree x : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by simp only [p]; ring
      rw [h1, sum_partSign_deg_univ H bp.bipartite, mul_zero]
    exact lemma53_chebyshev_imbalance Q rowSupp X p hD_pos.le hdep_rowSupp hX_supp hX_mean
      (fun x ω => by dsimp only [X]; split_ifs <;> constructor <;> norm_num)
      (fun x => ⟨by linarith only [hp_lo x, hρ_le10], by linarith only [hp_hi x, hρ_pos]⟩)
      hp_bal
  -- Union bound: exists a good outcome `ω` avoiding `bad1`, `bad2`, `bad3`.
  have hgood_prob : 0 < P.prob (Finset.univ \ (bad1 ∪ bad2 ∪ bad3)) := by
    rw [P.prob_compl]
    have h1 := P.prob_union_le (bad1 ∪ bad2) bad3
    have h2 := P.prob_union_le bad1 bad2
    linarith only [h1, h2, hbad1_prob, hbad2_prob, hbad3_prob]
  obtain ⟨ω, hω_mem, _⟩ := P.exists_pos_of_prob_pos hgood_prob
  have hnot_bad : ω ∉ bad1 ∪ bad2 ∪ bad3 := (Finset.mem_sdiff.mp hω_mem).2
  have hnot1 : ω ∉ bad1 := fun h => hnot_bad (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hnot2 : ω ∉ bad2 := fun h => hnot_bad (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hnot3 : ω ∉ bad3 := fun h => hnot_bad (Finset.mem_union_right _ h)
  -- =========================================================================
  -- STEP 3–5: Extract `Z_rand` and invoke deterministic assembly `lemma53_from_Z_rand`
  -- =========================================================================
  let Z_rand : Finset V := Finset.univ.filter (fun x => X x ω = 0)
  have hX_eq_ind : ∀ x : V, X x ω = if x ∈ Z_rand then 0 else 1 := fun x => by
    by_cases h : X x ω = 0
    · simp only [Z_rand, Finset.mem_filter, Finset.mem_univ, true_and, h, ↓reduceIte]
    · have h1 : X x ω = 1 := by
        dsimp only [X] at h ⊢
        split_ifs at h ⊢ <;> [rfl; exact absurd rfl h]
      simp only [Z_rand, Finset.mem_filter, Finset.mem_univ, true_and, h, ↓reduceIte]
      exact h1
  have hZ_nb : ∀ x : V, ((H.neighborFinset x ∩ Z_rand).card : ℝ) ≤ 3 * ρ * (H.degree x : ℝ) := by
    intro x
    have hNx_mem : H.neighborFinset x ∈ allRows :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)
    have hZ := hZ_rand_row ω (H.neighborFinset x) hNx_mem
    have hfilt_eq : (H.neighborFinset x).filter (fun y => X y ω = 0) = H.neighborFinset x ∩ Z_rand := by
      ext y; simp only [Z_rand, Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and]
    rwa [hfilt_eq, H.card_neighborFinset_eq_degree] at hZ
  have hZ_row : ∀ A ∈ extraRows, ((A ∩ Z_rand).card : ℝ) ≤ 3 * ρ * (A.card : ℝ) := by
    intro A hA
    have hZ := hZ_rand_row ω A (Finset.mem_union_right _ hA)
    have hfilt_eq : A.filter (fun y => X y ω = 0) = A ∩ Z_rand := by
      ext y; simp only [Z_rand, Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and]
    rwa [hfilt_eq] at hZ
  have hZ_imb : |∑ x : V, partSign L x * (if x ∈ Z_rand then (0 : ℝ) else 1)| <
      Real.sqrt (8 * (D ^ (30 : ℕ) + 1) * (Fintype.card V : ℝ)) := by
    have hnot_ge : |∑ x : V, partSign L x * X x ω| < M_imb := by
      by_contra hge
      push Not at hge
      exact hnot3 (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hge⟩)
    simpa only [hX_eq_ind] using hnot_ge
  have hZ_loc : ∀ g ∈ Spec.spectralSubspace H ν,
      ∑ x ∈ Z_rand, localDirichlet H x g ≤ 7 * ρ * dirichletEnergy H g := by
    intro g hgL
    have hdev :
        |∑ x : V, ((1 - X x ω) - P.expect (fun ω' => 1 - X x ω')) * localDirichlet H x g| ≤
          T⁻¹ * dirichletEnergy H g := by
      by_contra hgt
      push Not at hgt
      exact hnot2 (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, ⟨g, hgL, hgt⟩⟩)
    have hsum_Z : ∑ x ∈ Z_rand, localDirichlet H x g =
        ∑ x : V, (1 - X x ω) * localDirichlet H x g := by
      have hpt : ∀ x : V, (1 - X x ω) * localDirichlet H x g =
          if x ∈ Z_rand then localDirichlet H x g else 0 := fun x => by
        rw [hX_eq_ind x]; by_cases hx : x ∈ Z_rand <;> simp [hx]
      simp_rw [hpt, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x; simp
    have hmean_g :
        ∑ x : V, P.expect (fun ω' => 1 - X x ω') * localDirichlet H x g ≤
          3 * ρ * dirichletEnergy H g := by
      calc ∑ x : V, P.expect (fun ω' => 1 - X x ω') * localDirichlet H x g
          ≤ ∑ x : V, (3 * ρ / 2) * localDirichlet H x g := by
            refine Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_right ?_ (localDirichlet_nonneg H x g)
            rw [P.expect_sub, P.expect_const, hX_mean x]
            linarith only [hp_lo x]
        _ = (3 * ρ / 2) * ∑ x : V, localDirichlet H x g := (Finset.mul_sum _ _ _).symm
        _ = 3 * ρ * dirichletEnergy H g := by unfold dirichletEnergy; ring
    have hsplit :
        ∑ x : V, (1 - X x ω) * localDirichlet H x g =
          (∑ x : V, P.expect (fun ω' => 1 - X x ω') * localDirichlet H x g) +
          ∑ x : V, ((1 - X x ω) - P.expect (fun ω' => 1 - X x ω')) * localDirichlet H x g := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    have hTinv_le : T⁻¹ ≤ ρ := le_trans (inv_anti₀ hD_pos hTD) hDinv_le_ρ
    have hE_nn := dirichletEnergy_nonneg H g
    have h1 := mul_le_mul_of_nonneg_right hTinv_le hE_nn
    have hup := (abs_le.mp hdev).2
    have hρE_nn : 0 ≤ ρ * dirichletEnergy H g := mul_nonneg hρ_pos.le hE_nn
    rw [hsum_Z, hsplit]
    linarith only [hmean_g, hup, h1, hρE_nn]
  have hZ_52 : ∀ Sstar : Finset V,
      let f : V → ℝ := fun v => if v ∈ Sstar then 1 else 0
      let zf : V → ℝ := fun x =>
        partSign L x * D * ((if x ∈ Z_rand then (0 : ℝ) else 1) - (1 - ρ) * (H.degree x : ℝ) / D) /
          (H.degree x : ℝ)
      |degInner H f (rwOp H zf)| ≤
        C_52 * (6 * ρ) * Real.log D * dirichletEnergy H f + T ^ (-10 : ℤ) * degNormSq H f := by
    intro Sstar
    dsimp only
    by_contra hgt
    push Not at hgt
    apply hnot1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ ω, ⟨Sstar, ?_⟩⟩
    have hz_eq : (fun v => z v ω) = (fun x => partSign L x * D *
        ((if x ∈ Z_rand then (0 : ℝ) else 1) - (1 - ρ) * (H.degree x : ℝ) / D) / (H.degree x : ℝ)) := by
      ext x; simp only [z, p, hX_eq_ind x]
    rwa [hz_eq]
  exact lemma53_from_Z_rand bp hr1 hν0 hCP hCext_pos hC52_pos hc_row hrow_le hD64 hlogD_ge1
    hT2 hTD hlogT_ge1 hρ_pos hρ_lo hρ_le10 hDinv_le_ρ h8Cext_ρ h8ρ_half
    (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hD_ge)))
    hΛ_le
    (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hT_ge)))
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hT_ge))))
    extraRows Z_rand hcyc hP hdeg_rho hdeg_bounds hmin_5r hrow_card hrow_deg
    hZ_nb hZ_row hZ_imb hZ_loc hZ_52
    (fun Z hZrw hZloc =>
      h51 D T (8 * ρ) hD1 hT2 (mul_pos (by norm_num) hρ_pos) h8ρ_le_η₀ H Z hdeg_bounds hP hZrw hZloc)

end Conjectures.Erdos.P585
