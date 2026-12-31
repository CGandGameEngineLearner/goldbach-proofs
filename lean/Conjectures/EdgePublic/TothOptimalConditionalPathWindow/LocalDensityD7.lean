import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.LayeredNetwork
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.ExposureKernel
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.DiscreteHeat
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.NashDecay
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.TorusBootstrap
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.ImprovedBootstrap

/-!
# Section 16.7.1 Local Blocked & Forced-Transport Density `(D7)` and Absolute Regularity

Establishes on the discrete layered torus `(L, N)`:
1. Product-measure exact probability `cfgProb_edgeSw_all_true` for any finset of edge switches.
2. Arbitrary fixed `k`-subset simultaneous blocked bound `cfgProb_k_subset_blocked_le`
   (`≤ (C_k * β^(-s))^k`) via `returnRate_absorption` + `cfgProb_blockedEAt_le_returnRate_pow_at`.
3. Falling-factorial Markov tail `cfgProb_block_blocked_gt_le` for any cube `Q ⊆ Tor d L`.
4. Exact contiguous-window switch-path length bound `cfgProb_any_traj_touching_long_le`
   (`≤ (ℓ + 1) * choose(K, ℓ) * (pEdge β N)^ℓ`) uniformly over ALL intermediate layers `k ≤ K`!
5. Master good-exposure event `GoodExposureD7` combining:
   - absolute bad rounds per period `≤ N / (100 * β)` (failure prob `≤ C β^(1 - 2s^2)`),
   - `(D7)` local blocked-site count `≤ C β^(1/32) (1 + r/√β)^d`,
   - `(D7)` unit-interval forced-jump count `≤ C β^(1/32) (1 + r/√β)^d`,
   together with uniform forward & backward confined Nash decay `goodExposureD7_nash_decay`.
-/

namespace TothOCW

open Finset BigOperators Matrix
open scoped Classical Matrix

noncomputable section

/-! ## Section 1: Exact Product Measure on Edge Switches & `k`-Subset Blocked Bound -/

/-- Finite union bound for `cfgProb`. -/
lemma cfgProb_biUnion_finset_le {d L N : ℕ} [NeZero L] {hd : 0 < d}
    {β q : ℝ} (hβ : 0 < β) (hN : 0 < N) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {α : Type*} (S : Finset α) (P : α → SwCfg d L N hd → Prop) :
    cfgProb (L := L) (N := N) (hd := hd) β q (fun ω => ∃ a ∈ S, P a ω) ≤
      ∑ a ∈ S, cfgProb (L := L) (N := N) (hd := hd) β q (P a) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, false_and, exists_false, Finset.sum_empty]
    unfold cfgProb; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hsplit : ∀ ω, (∃ b ∈ insert a s, P b ω) → P a ω ∨ ∃ b ∈ s, P b ω := by
      rintro ω ⟨b, hb, hpb⟩
      rcases Finset.mem_insert.mp hb with rfl | hbs
      · exact Or.inl hpb
      · exact Or.inr ⟨b, hbs, hpb⟩
    exact ((cfgProb_mono hβ hN hq0 hq1 hsplit).trans (cfgProb_or_le hβ hN hq0 hq1 _ _)).trans
      (by exact sum_mono_pair le_rfl ih)

/-- Exact product probability that every edge switch in a finset `E` is `true`. -/
lemma cfgProb_edgeSw_all_true {d L N : ℕ} [NeZero L] {hd : 0 < d}
    (β q : ℝ) (E : Finset (EdgeSw d L N hd)) :
    cfgProb (L := L) (N := N) (hd := hd) β q (fun ω => ∀ e ∈ E, ω (Sum.inl e) = true) =
      (pEdge β N) ^ E.card := by
  let S : Finset (SwIdx d L N hd) := E.image Sum.inl
  have hScard : S.card = E.card := Finset.card_image_of_injective E Sum.inl_injective
  have hterm : ∀ ω : SwCfg d L N hd,
      (if ∀ e ∈ E, ω (Sum.inl e) = true then cfgMass β q ω else 0) =
      ∏ j : SwIdx d L N hd,
        if j ∈ S then (if ω j = true then swProb β q j else 0)
        else (if ω j = true then swProb β q j else 1 - swProb β q j) := by
    intro ω
    by_cases hall : ∀ e ∈ E, ω (Sum.inl e) = true
    · rw [if_pos hall]
      unfold cfgMass
      apply Finset.prod_congr rfl; intro j _
      by_cases hj : j ∈ S
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hj
        simp [hj, hall e he]
      · simp [hj]
    · rw [if_neg hall]
      push Not at hall
      obtain ⟨e, he, hne⟩ := hall
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ (Sum.inl e))
      have hmem : (Sum.inl e : SwIdx d L N hd) ∈ S := Finset.mem_image.mpr ⟨e, he, rfl⟩
      rw [if_pos hmem, if_neg hne]
  unfold cfgProb; dsimp only
  trans (∑ ω : SwCfg d L N hd, ∏ j : SwIdx d L N hd,
    if j ∈ S then (if ω j = true then swProb β q j else 0)
    else (if ω j = true then swProb β q j else 1 - swProb β q j))
  · apply Finset.sum_congr rfl; intro ω _
    exact (ite_eq_ite_of_iff Iff.rfl (fun _ => rfl) (fun _ => rfl)).trans (hterm ω)
  rw [← Fintype.prod_sum (fun (j : SwIdx d L N hd) (b : Bool) =>
    if j ∈ S then (if b = true then swProb β q j else 0)
    else (if b = true then swProb β q j else 1 - swProb β q j))]
  have hfac : ∀ j : SwIdx d L N hd,
      (∑ b : Bool, if j ∈ S then (if b = true then swProb β q j else 0)
        else (if b = true then swProb β q j else 1 - swProb β q j)) =
      if j ∈ S then pEdge β N else 1 := by
    intro j
    by_cases hj : j ∈ S
    · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hj
      simp [hj, swProb]
    · simp [hj]
  simp_rw [hfac]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hfilt : (Finset.univ : Finset (SwIdx d L N hd)).filter (fun j => j ∈ S) = S := by
    ext j; simp
  rw [hfilt, hScard]

/-- General `k`-subset simultaneous blocked bound `≤ (C_k * β^(-d/2))^k` for any fixed `k ≥ 1`,
directly generalizing `ImprovedBootstrap.hRet2d` via `returnRate_absorption`. -/
theorem cfgProb_k_subset_blocked_le {d : ℕ} (hd3 : 3 ≤ d) (bt : BootToolkit d)
    (hAbs_K : ∃ K_abs : ℝ, 0 < K_abs ∧
      ∀ {L N : ℕ} [NeZero L] (hL : Even L) (hN : 0 < N), 6 ∣ N →
        ∀ {β q : ℝ} (hβ1 : 1 ≤ β) (hq0 : 0 < q) (hq1 : q < 1),
          8 * (d : ℝ) * β ≤ (N : ℝ) →
          ∀ {A : ℝ}, bt.A₀_all ≤ A → bt.C_prop * β ≤ A → 100 * (A + 1) ≤ (L : ℝ) →
          ∀ {p : ℝ}, 0 ≤ p → p ≤ bt.fc.p₀_sp →
            (∀ (s : Fin (numLayers d N)) (F : Finset (Tor d L)),
              F.Nonempty → sparseT (3 * (bt.fc.M_sp : ℝ)) F →
              cfgProb (L := L) (N := N) (hd := bt.hd) β q
                (fun ω => F ⊆ blockedEAt hL bt.hd hN s ω) ≤ p ^ F.card) →
            ∀ (s : Fin (numLayers d N)) (T : Finset (Tor d L)) (hT : T.Nonempty),
              returnRate hL bt.hd hN β q s T ≤
                K_abs * ((Real.exp (-bt.c_prop * β) +
                    (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
                    bt.fc.C_sp * A ^ d * p ^ (2 * d) +
                    bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A ^ bt.fc.ξ_sp)) +
                  (T.card : ℝ) * β ^ (-(d : ℝ) / 2) +
                  (4 * (T.card : ℝ) ^ 2 * bt.fc.C_dual * (Real.sqrt β) ^ ((2 : ℝ) - (d : ℝ))) / ((T.card : ℝ) * β) +
                  (T.card : ℝ) * (L : ℝ) ^ (-(d : ℝ)) / q))
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ C_k : ℝ, 0 < C_k ∧
      ∀ {L N : ℕ} [NeZero L] (hL : Even L) (hN : 0 < N), 6 ∣ N →
        ∀ {β q : ℝ} (hβ1 : 1 ≤ β) (hq0 : 0 < q) (hq1 : q < 1),
          β ^ (-(9 : ℝ) / 10) ≤ bt.fc.p₀_sp →
          100 * (max bt.A₀_all bt.C_prop * β + 1) ≤ (L : ℝ) →
          β ≤ (L : ℝ) →
          max (8 * (d : ℝ) * β) ((d : ℝ) * (L : ℝ) ^ d * β * β ^ d) ≤ (N : ℝ) →
          1 / (L : ℝ) ≤ q →
          (∀ (s : Fin (numLayers d N)) (F : Finset (Tor d L)),
            F.Nonempty → sparseT (3 * (bt.fc.M_sp : ℝ)) F →
            cfgProb (L := L) (N := N) (hd := bt.hd) β q
              (fun ω => F ⊆ blockedEAt hL bt.hd hN s ω) ≤ (β ^ (-(9 : ℝ) / 10)) ^ F.card) →
          ∀ (s : Fin (numLayers d N)) (F : Finset (Tor d L)), F.card = k →
            cfgProb (L := L) (N := N) (hd := bt.hd) β q
              (fun ω => F ⊆ blockedEAt hL bt.hd hN s ω) ≤ (C_k * β ^ (-(d : ℝ) / 2)) ^ k := by
  obtain ⟨K_abs, hKabs, hAbs⟩ := hAbs_K
  let C_A : ℝ := max bt.A₀_all bt.C_prop
  have hCA1 : 1 ≤ C_A := le_trans bt.hC_prop (le_max_right _ _)
  obtain ⟨C_e1, hCe1, he1⟩ := exists_C_exp_neg_rpow_le bt.hc_prop zero_lt_one (show 0 ≤ 4 * (d : ℝ) / 5 by positivity)
  have hc2_pos : 0 < bt.fc.c_sp * C_A ^ bt.fc.ξ_sp :=
    mul_pos bt.fc.hc_sp (Real.rpow_pos_of_pos (by linarith) _)
  obtain ⟨C_e2, hCe2, he2⟩ := exists_C_exp_neg_rpow_le hc2_pos bt.fc.hξ_sp (show 0 ≤ 4 * (d : ℝ) / 5 by positivity)
  let C_δ : ℝ := C_e1 + 1 + bt.fc.C_sp * C_A ^ d + bt.fc.C_sp * C_e2
  let C_k : ℝ := K_abs * (C_δ + (k : ℝ) + 4 * (k : ℝ) * bt.fc.C_dual + (k : ℝ))
  have hCk_pos : 0 < C_k := by
    have := bt.fc.hC_sp; have := bt.fc.hC_dual; have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  refine ⟨C_k, hCk_pos, ?_⟩
  intro L N _ hL hN hN6 β q hβ1 hq0 hq1 hp_le hLA_boot hL_ge_β hN_ge hq_lo hBoot_all s F hFcard
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
  have hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ) := (le_max_left _ _).trans hN_ge
  have hN_huge : (d : ℝ) * (L : ℝ) ^ d * β * β ^ d ≤ (N : ℝ) := (le_max_right _ _).trans hN_ge
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  let A_boot : ℝ := C_A * β
  have hA_all : bt.A₀_all ≤ A_boot := by
    calc bt.A₀_all ≤ bt.A₀_all * β := by nlinarith [bt.hA₀_all_ge1]
      _ ≤ C_A * β := mul_le_mul_of_nonneg_right (le_max_left _ _) hβpos.le
  have hA_prop : bt.C_prop * β ≤ A_boot := mul_le_mul_of_nonneg_right (le_max_right _ _) hβpos.le
  have hr_le := hAbs hL hN hN6 hβ1 hq0 hq1 hN_big hA_all hA_prop hLA_boot
    (Real.rpow_nonneg hβpos.le _) hp_le hBoot_all s F hFne
  have hδ_le : Real.exp (-bt.c_prop * β) + (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
      bt.fc.C_sp * A_boot ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) +
      bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A_boot ^ bt.fc.ξ_sp) ≤
      C_δ * β ^ (-(d : ℝ) / 2) := by
    have hβ_45 : β ^ (-4 * (d : ℝ) / 5) ≤ β ^ (-(d : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
    have h1 : Real.exp (-bt.c_prop * β) ≤ C_e1 * β ^ (-4 * (d : ℝ) / 5) := by
      have := he1 β hβ1; simpa [Real.rpow_one, neg_div, neg_mul] using this
    have h2 : (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) ≤ 1 * β ^ (-4 * (d : ℝ) / 5) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hdiv : (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) ≤ β ^ (-(d : ℝ)) := by
        rw [div_le_iff₀ hNpos, Real.rpow_neg hβpos.le, Real.rpow_natCast,
          mul_comm ((β ^ d)⁻¹), ← div_eq_mul_inv, le_div_iff₀ (pow_pos hβpos d)]
        exact hN_huge
      have hpow : β ^ (-(d : ℝ)) ≤ β ^ (-4 * (d : ℝ) / 5) :=
        Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
      linarith
    have h3 : bt.fc.C_sp * A_boot ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) =
        bt.fc.C_sp * C_A ^ d * β ^ (-4 * (d : ℝ) / 5) := by
      have hp2d : (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) = β ^ (-9 * (d : ℝ) / 5) := by
        rw [← Real.rpow_natCast _ (2 * d), ← Real.rpow_mul hβpos.le]; congr 1; push_cast; ring
      have hAd : A_boot ^ d = C_A ^ d * β ^ (d : ℝ) := by unfold A_boot; rw [mul_pow, Real.rpow_natCast]
      rw [hAd, hp2d]
      calc bt.fc.C_sp * (C_A ^ d * β ^ (d : ℝ)) * β ^ (-9 * (d : ℝ) / 5)
          = bt.fc.C_sp * C_A ^ d * (β ^ (d : ℝ) * β ^ (-9 * (d : ℝ) / 5)) := by ring
        _ = bt.fc.C_sp * C_A ^ d * β ^ (-4 * (d : ℝ) / 5) := by rw [← Real.rpow_add hβpos]; congr 2; ring
    have h4 : bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A_boot ^ bt.fc.ξ_sp) ≤
        bt.fc.C_sp * C_e2 * β ^ (-4 * (d : ℝ) / 5) := by
      have hmul_pow : -bt.fc.c_sp * A_boot ^ bt.fc.ξ_sp = -(bt.fc.c_sp * C_A ^ bt.fc.ξ_sp) * β ^ bt.fc.ξ_sp := by
        unfold A_boot; rw [Real.mul_rpow (by linarith) hβpos.le]; ring
      rw [hmul_pow]
      have h4'' : Real.exp (-(bt.fc.c_sp * C_A ^ bt.fc.ξ_sp) * β ^ bt.fc.ξ_sp) ≤ C_e2 * β ^ (-4 * (d : ℝ) / 5) := by
        simpa [neg_div, neg_mul] using he2 β hβ1
      calc _ ≤ bt.fc.C_sp * (C_e2 * β ^ (-4 * (d : ℝ) / 5)) := mul_le_mul_of_nonneg_left h4'' bt.fc.hC_sp.le
        _ = _ := by ring
    have hCδ_pos : 0 < C_δ := by unfold C_δ; have := bt.fc.hC_sp; positivity
    have hsum45 : Real.exp (-bt.c_prop * β) + (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
        bt.fc.C_sp * A_boot ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) +
        bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A_boot ^ bt.fc.ξ_sp) ≤ C_δ * β ^ (-4 * (d : ℝ) / 5) := by
      unfold C_δ; linarith
    exact hsum45.trans (mul_le_mul_of_nonneg_left hβ_45 hCδ_pos.le)
  have hFcast : (F.card : ℝ) = (k : ℝ) := by exact_mod_cast hFcard
  have ht3 : (4 * (F.card : ℝ) ^ 2 * bt.fc.C_dual * (Real.sqrt β) ^ ((2 : ℝ) - (d : ℝ))) / ((F.card : ℝ) * β) =
      4 * (k : ℝ) * bt.fc.C_dual * β ^ (-(d : ℝ) / 2) := by
    have hsq : (Real.sqrt β) ^ ((2 : ℝ) - (d : ℝ)) / β = β ^ (-(d : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hβpos.le, ← Real.rpow_sub_one hβpos.ne']
      congr 1; ring
    have hm_ne : (F.card : ℝ) ≠ 0 := by rw [hFcast]; exact Nat.cast_ne_zero.mpr (by omega)
    have heq : (4 * (F.card : ℝ) ^ 2 * bt.fc.C_dual * (Real.sqrt β) ^ ((2 : ℝ) - (d : ℝ))) / ((F.card : ℝ) * β) =
        4 * (F.card : ℝ) * bt.fc.C_dual * ((Real.sqrt β) ^ ((2 : ℝ) - (d : ℝ)) / β) := by field_simp
    rw [heq, hsq, hFcast]
  have ht4 : (F.card : ℝ) * (L : ℝ) ^ (-(d : ℝ)) / q ≤ (k : ℝ) * β ^ (-(d : ℝ) / 2) := by
    have hinv_q : 1 / q ≤ (L : ℝ) := by
      rw [div_le_iff₀ hq0]; have := (div_le_iff₀ hL_pos).mp hq_lo; linarith
    have hL_pow : (L : ℝ) ^ (1 - (d : ℝ)) ≤ β ^ (-(d : ℝ) / 2) := by
      calc (L : ℝ) ^ (1 - (d : ℝ)) ≤ β ^ (1 - (d : ℝ)) :=
            (Real.rpow_le_rpow_iff_of_neg hL_pos hβpos (by linarith : 1 - (d : ℝ) < 0)).mpr hL_ge_β
        _ ≤ β ^ (-(d : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
    rw [hFcast]
    calc (k : ℝ) * (L : ℝ) ^ (-(d : ℝ)) / q
        = (k : ℝ) * (L : ℝ) ^ (-(d : ℝ)) * (1 / q) := by ring
      _ ≤ (k : ℝ) * (L : ℝ) ^ (-(d : ℝ)) * (L : ℝ) :=
          mul_le_mul_of_nonneg_left hinv_q (by positivity)
      _ = (k : ℝ) * ((L : ℝ) ^ (1 : ℝ) * (L : ℝ) ^ (-(d : ℝ))) := by rw [Real.rpow_one]; ring
      _ = (k : ℝ) * (L : ℝ) ^ (1 - (d : ℝ)) := by rw [← Real.rpow_add hL_pos, sub_eq_add_neg]
      _ ≤ (k : ℝ) * β ^ (-(d : ℝ) / 2) := mul_le_mul_of_nonneg_left hL_pow (by positivity)
  have hret_bd : returnRate hL bt.hd hN β q s F ≤ C_k * β ^ (-(d : ℝ) / 2) := by
    refine hr_le.trans ?_
    have hsum : (Real.exp (-bt.c_prop * β) + (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
          bt.fc.C_sp * A_boot ^ d * (β ^ (-(9 : ℝ) / 10)) ^ (2 * d) +
          bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A_boot ^ bt.fc.ξ_sp)) +
        (F.card : ℝ) * β ^ (-(d : ℝ) / 2) +
        (4 * (F.card : ℝ) ^ 2 * bt.fc.C_dual * (Real.sqrt β) ^ ((2 : ℝ) - (d : ℝ))) / ((F.card : ℝ) * β) +
        (F.card : ℝ) * (L : ℝ) ^ (-(d : ℝ)) / q ≤
        (C_δ + (k : ℝ) + 4 * (k : ℝ) * bt.fc.C_dual + (k : ℝ)) * β ^ (-(d : ℝ) / 2) := by
      rw [ht3, hFcast]; rw [hFcast] at ht4; linarith only [hδ_le, ht4]
    calc K_abs * _ ≤ K_abs * ((C_δ + (k : ℝ) + 4 * (k : ℝ) * bt.fc.C_dual + (k : ℝ)) * β ^ (-(d : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hsum hKabs.le
      _ = C_k * β ^ (-(d : ℝ) / 2) := by dsimp only [C_k]; ring
  have hpow_bd := cfgProb_blockedEAt_le_returnRate_pow_at hL bt.hd hN hβpos hq0.le hq1.le s F hFne
  rw [hFcard] at hpow_bd
  exact hpow_bd.trans (pow_le_pow_left₀ (returnRate_nonneg hL bt.hd hN hβpos hq0.le hq1.le s F) hret_bd k)

/-- Falling-factorial Markov tail bound for the number of blocked sites in any subset `Q ⊆ Tor d L`. -/
lemma cfgProb_block_blocked_gt_le {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β q p_site : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp0 : 0 ≤ p_site)
    (s : Fin (numLayers d N)) (Q : Finset (Tor d L)) (k T : ℕ) (hkT : k < T)
    (hBlk_k : ∀ F : Finset (Tor d L), F.card = k →
      cfgProb (L := L) (N := N) (hd := hd) β q (fun ω => F ⊆ blockedEAt hL hd hN s ω) ≤ p_site ^ k) :
    cfgProb (L := L) (N := N) (hd := hd) β q
      (fun ω => T ≤ (Q.filter (fun v => v ∈ blockedEAt hL hd hN s ω)).card) ≤
      ((Q.card : ℝ) * p_site) ^ k / ((T - k : ℕ) : ℝ) ^ k := by
  have hTk_pos : (0 : ℝ) < ((T - k : ℕ) : ℝ) ^ k := by
    have : 0 < T - k := by omega
    positivity
  rw [le_div_iff₀ hTk_pos]
  have hpt : ∀ ω : SwCfg d L N hd,
      (if T ≤ (Q.filter (fun v => v ∈ blockedEAt hL hd hN s ω)).card then ((T - k : ℕ) : ℝ) ^ k else 0) ≤
      (k.factorial : ℝ) * ∑ F ∈ Q.powersetCard k,
        (if F ⊆ blockedEAt hL hd hN s ω then (1 : ℝ) else 0) := by
    intro ω
    set B := Q.filter (fun v => v ∈ blockedEAt hL hd hN s ω)
    have hsum_eq : (∑ F ∈ Q.powersetCard k, if F ⊆ blockedEAt hL hd hN s ω then (1 : ℝ) else 0) =
        (Nat.choose B.card k : ℝ) := by
      have hfilt : (Q.powersetCard k).filter (fun F => F ⊆ blockedEAt hL hd hN s ω) = B.powersetCard k := by
        ext F; simp only [Finset.mem_filter, Finset.mem_powersetCard, B]
        constructor
        · rintro ⟨⟨hFQ, hFc⟩, hFB⟩
          exact ⟨fun v hv => Finset.mem_filter.mpr ⟨hFQ hv, hFB hv⟩, hFc⟩
        · rintro ⟨hFB, hFc⟩
          exact ⟨⟨fun v hv => (Finset.mem_filter.mp (hFB hv)).1, hFc⟩,
            fun v hv => (Finset.mem_filter.mp (hFB hv)).2⟩
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powersetCard]
    rw [hsum_eq]
    by_cases hT : T ≤ B.card
    · rw [if_pos hT]
      have hdesc : (T - k) ^ k ≤ B.card.descFactorial k := by
        have hmono : (T - k) ^ k ≤ (B.card - k + 1) ^ k :=
          Nat.pow_le_pow_left (by omega) k
        have hdesc_ge : ∀ n m : ℕ, n ≤ m → (m - n + 1) ^ n ≤ m.descFactorial n := by
          intro n
          induction n with
          | zero => intro m _; simp
          | succ r ih =>
            intro m hm
            rw [Nat.descFactorial_succ, pow_succ, mul_comm (m - r)]
            have h1 : m - (r + 1) + 1 ≤ m - r := by omega
            have h2 : (m - (r + 1) + 1) ^ r ≤ (m - r + 1) ^ r := Nat.pow_le_pow_left (by omega) r
            exact Nat.mul_le_mul (h2.trans (ih m (by omega))) h1
        exact hmono.trans (hdesc_ge k B.card (by omega))
      have hfact : k.factorial * Nat.choose B.card k = B.card.descFactorial k := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
      have hR : ((T - k : ℕ) : ℝ) ^ k ≤ (k.factorial : ℝ) * (Nat.choose B.card k : ℝ) := by
        exact_mod_cast (hdesc.trans_eq hfact.symm)
      exact hR
    · rw [if_neg hT]; positivity
  have hexp_lhs : cfgExp (L := L) (N := N) (hd := hd) β q
      (fun ω => if T ≤ (Q.filter (fun v => v ∈ blockedEAt hL hd hN s ω)).card then ((T - k : ℕ) : ℝ) ^ k else 0) =
      cfgProb (L := L) (N := N) (hd := hd) β q
        (fun ω => T ≤ (Q.filter (fun v => v ∈ blockedEAt hL hd hN s ω)).card) * ((T - k : ℕ) : ℝ) ^ k := by
    unfold cfgExp cfgProb
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro ω _
    by_cases hcond : T ≤ (Q.filter (fun v => v ∈ blockedEAt hL hd hN s ω)).card
    · simp [hcond]
    · simp [hcond]
  have hexp_rhs : cfgExp (L := L) (N := N) (hd := hd) β q
      (fun ω => (k.factorial : ℝ) * ∑ F ∈ Q.powersetCard k, if F ⊆ blockedEAt hL hd hN s ω then (1 : ℝ) else 0) =
      (k.factorial : ℝ) * ∑ F ∈ Q.powersetCard k,
        cfgProb (L := L) (N := N) (hd := hd) β q (fun ω => F ⊆ blockedEAt hL hd hN s ω) := by
    rw [cfgExp_const_mul]; congr 1
    unfold cfgExp cfgProb
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro F _
    apply Finset.sum_congr rfl; intro ω _
    split_ifs <;> ring
  have h1 := cfgExp_mono hβ hN hq0 hq1 hpt
  rw [hexp_lhs, hexp_rhs] at h1
  refine h1.trans ?_
  have h2 : ∑ F ∈ Q.powersetCard k,
      cfgProb (L := L) (N := N) (hd := hd) β q (fun ω => F ⊆ blockedEAt hL hd hN s ω) ≤
      (Nat.choose Q.card k : ℝ) * p_site ^ k := by
    calc _ ≤ ∑ _F ∈ Q.powersetCard k, p_site ^ k :=
          Finset.sum_le_sum (fun F hF => hBlk_k F (Finset.mem_powersetCard.mp hF).2)
      _ = ((Q.powersetCard k).card : ℝ) * p_site ^ k := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (Nat.choose Q.card k : ℝ) * p_site ^ k := by rw [Finset.card_powersetCard]
  have h3 : (k.factorial : ℝ) * (Nat.choose Q.card k : ℝ) ≤ (Q.card : ℝ) ^ k := by
    have hnat : k.factorial * Nat.choose Q.card k ≤ Q.card ^ k := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow Q.card k
    exact_mod_cast hnat
  calc (k.factorial : ℝ) * ∑ F ∈ Q.powersetCard k,
          cfgProb (L := L) (N := N) (hd := hd) β q (fun ω => F ⊆ blockedEAt hL hd hN s ω)
      ≤ (k.factorial : ℝ) * ((Nat.choose Q.card k : ℝ) * p_site ^ k) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = ((k.factorial : ℝ) * (Nat.choose Q.card k : ℝ)) * p_site ^ k := by ring
    _ ≤ (Q.card : ℝ) ^ k * p_site ^ k := mul_le_mul_of_nonneg_right h3 (pow_nonneg hp0 k)
    _ = ((Q.card : ℝ) * p_site) ^ k := (mul_pow _ _ _).symm

/-! ## Section 2: Segment Permutation & Uniform Single-Trajectory Switch-Path Jump Bound -/

/-- Forward composition of `layerPerm` for `k` layers starting at `s₀`. -/
def segPermFwd {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (ω : SwCfg d L N hd) (s₀ : Fin (numLayers d N)) : ℕ → Equiv.Perm (Tor d L)
  | 0 => 1
  | k + 1 => layerPerm hL hd ω (cycLayer s₀ k) * segPermFwd hL hd hN ω s₀ k

lemma segPermFwd_zero {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (ω : SwCfg d L N hd) (s₀ : Fin (numLayers d N)) (x : Tor d L) :
    segPermFwd hL hd hN ω s₀ 0 x = x := rfl

lemma segPermFwd_succ {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (ω : SwCfg d L N hd) (s₀ : Fin (numLayers d N)) (k : ℕ) (x : Tor d L) :
    segPermFwd hL hd hN ω s₀ (k + 1) x =
      layerPerm hL hd ω (cycLayer s₀ k) (segPermFwd hL hd hN ω s₀ k x) := rfl

lemma segPermFwd_mem_blockedAtLayer {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (s_pin : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (ω : SwCfg d L N hd)
    (s₀ : Fin (numLayers d N)) (k : ℕ) (x : Tor d L) :
    let P := softPins d L N ∪ testPins s_pin T₀
    segPermFwd hL hd hN ω s₀ k x ∈ blockedAtLayer hL hd hN P (cycLayer s₀ k) ω ↔
      x ∈ blockedAtLayer hL hd hN P s₀ ω := by
  intro P
  induction k with
  | zero => simp [segPermFwd, cycLayer_zero]
  | succ k ih =>
    rw [segPermFwd_succ, cycLayer_succ]
    exact (layerPerm_mem_blockedAtLayer hL hd hN s_pin T₀ ω (cycLayer s₀ k) _).trans ih

/-- Set of jump indices in `Fin K` along the forward trajectory starting at `(s₀, x)`. -/
def jumpIndicesFwd {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (ω : SwCfg d L N hd) (s₀ : Fin (numLayers d N)) (K : ℕ) (x : Tor d L) : Finset (Fin K) :=
  Finset.univ.filter (fun i : Fin K =>
    ω (Sum.inl (edgeSwOf hL hd (cycLayer s₀ i.val) (segPermFwd hL hd hN ω s₀ i.val x))) = true)

/-- Number of jumps along the forward trajectory of `x` over `K` layers starting at `s₀`. -/
def pathJumpsFwd {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (ω : SwCfg d L N hd) (s₀ : Fin (numLayers d N)) (K : ℕ) (x : Tor d L) : ℕ :=
  (jumpIndicesFwd hL hd hN ω s₀ K x).card

lemma layerPerm_apply_eq {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (ω : SwCfg d L N hd) (s : Fin (numLayers d N)) (x : Tor d L) :
    layerPerm hL hd ω s x =
      if ω (Sum.inl (edgeSwOf hL hd s x)) = true then mate (layerM hd s) x else x := rfl

lemma rhoT_segPermFwd_le {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (ω : SwCfg d L N hd) (s₀ : Fin (numLayers d N)) {K k : ℕ} (hk : k ≤ K) (x : Tor d L) :
    rhoT (segPermFwd hL hd hN ω s₀ k x) x ≤ (pathJumpsFwd hL hd hN ω s₀ K x : ℝ) := by
  set S_jmp : Finset (Fin K) := jumpIndicesFwd hL hd hN ω s₀ K x
  have hmem_S : ∀ i : Fin K, i ∈ S_jmp ↔
      ω (Sum.inl (edgeSwOf hL hd (cycLayer s₀ i.val) (segPermFwd hL hd hN ω s₀ i.val x))) = true := by
    intro i; simp [S_jmp, jumpIndicesFwd]
  have hsub : ∀ r ≤ K,
      rhoT (segPermFwd hL hd hN ω s₀ r x) x ≤
        ((S_jmp.filter (fun i : Fin K => i.val < r)).card : ℝ) := by
    intro r
    induction r with
    | zero => intro _; rw [segPermFwd_zero, rhoT_self]; positivity
    | succ r ih =>
      intro hrK
      have ihr := ih (by omega)
      rw [segPermFwd_succ, layerPerm_apply_eq]
      let fr : Fin K := ⟨r, hrK⟩
      have hnot : fr ∉ S_jmp.filter (fun i : Fin K => i.val < r) := by simp [fr]
      by_cases hjmp : ω (Sum.inl (edgeSwOf hL hd (cycLayer s₀ r) (segPermFwd hL hd hN ω s₀ r x))) = true
      · rw [if_pos hjmp]
        have hfr_mem : fr ∈ S_jmp := (hmem_S fr).mpr hjmp
        have hfilt_eq : S_jmp.filter (fun i : Fin K => i.val < r + 1) =
            insert fr (S_jmp.filter (fun i : Fin K => i.val < r)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_insert, fr, Fin.ext_iff]
          constructor
          · rintro ⟨h1, h2⟩; by_cases he : i.val = r
            · exact Or.inl he
            · exact Or.inr ⟨h1, by omega⟩
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨hfr_mem, by omega⟩
            · exact ⟨h1, by omega⟩
        rw [hfilt_eq, Finset.card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one]
        have htri := rhoT_tri (mate (layerM hd (cycLayer s₀ r)) (segPermFwd hL hd hN ω s₀ r x))
          (segPermFwd hL hd hN ω s₀ r x) x
        have hstep : rhoT (mate (layerM hd (cycLayer s₀ r)) (segPermFwd hL hd hN ω s₀ r x))
            (segPermFwd hL hd hN ω s₀ r x) ≤ 1 :=
          rhoT_mate_le_one _ _
        linarith only [ihr, htri, hstep]
      · rw [if_neg hjmp]
        have hfr_nmem : fr ∉ S_jmp := fun hm => hjmp ((hmem_S fr).mp hm)
        have hfilt_eq : S_jmp.filter (fun i : Fin K => i.val < r + 1) =
            S_jmp.filter (fun i : Fin K => i.val < r) := by
          ext i; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩
            by_contra hge
            have hfeq : i = fr := Fin.ext (by dsimp [fr]; omega)
            exact hfr_nmem (hfeq ▸ h1)
          · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
        rw [hfilt_eq]; exact ihr
  refine (hsub k hk).trans ?_
  exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)

/-- Deterministic trajectory reconstruction from an anchor site `v`, split index `m ∈ Fin (ℓ + 1)`,
and `ℓ` sorted jump layers `a : Fin ℓ ↪o Fin K`. -/
private def reconPosBwd {d L N : ℕ} [NeZero L] (hd : 0 < d) (s₀ : Fin (numLayers d N))
    {K ℓ : ℕ} (a : Fin ℓ ↪o Fin K) (v : Tor d L) (m : ℕ) : ℕ → Tor d L
  | 0 => v
  | r + 1 =>
    if hr : r < m ∧ m - 1 - r < ℓ then
      mate (layerM hd (cycLayer s₀ (a ⟨m - 1 - r, hr.2⟩).val)) (reconPosBwd hd s₀ a v m r)
    else reconPosBwd hd s₀ a v m r

private def reconPosFwd {d L N : ℕ} [NeZero L] (hd : 0 < d) (s₀ : Fin (numLayers d N))
    {K ℓ : ℕ} (a : Fin ℓ ↪o Fin K) (v : Tor d L) (m : ℕ) : ℕ → Tor d L
  | 0 => v
  | r + 1 =>
    if hr : m + r < ℓ then
      mate (layerM hd (cycLayer s₀ (a ⟨m + r, hr⟩).val)) (reconPosFwd hd s₀ a v m r)
    else reconPosFwd hd s₀ a v m r

private def reconEdgeSw {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (s₀ : Fin (numLayers d N))
    {K ℓ : ℕ} (a : Fin ℓ ↪o Fin K) (v : Tor d L) (m : ℕ) (j : Fin ℓ) : EdgeSw d L N hd :=
  if j.val < m then
    edgeSwOf hL hd (cycLayer s₀ (a j).val) (reconPosBwd hd s₀ a v m (m - 1 - j.val))
  else
    edgeSwOf hL hd (cycLayer s₀ (a j).val) (reconPosFwd hd s₀ a v m (j.val - m))

private lemma reconEdgeSw_layer {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (s₀ : Fin (numLayers d N))
    {K ℓ : ℕ} (a : Fin ℓ ↪o Fin K) (v : Tor d L) (m : ℕ) (j : Fin ℓ) :
    (reconEdgeSw hL hd s₀ a v m j).1.1 = cycLayer s₀ (a j).val := by
  unfold reconEdgeSw; split_ifs <;> unfold edgeSwOf <;> split_ifs <;> rfl

/-- Uniform switch-path jump bound: probability that ANY trajectory touching `v` during `[s₀, s₀ + K)`
makes `≥ ℓ` jumps on `[s₀, s₀ + K)` is at most `(ℓ + 1) * choose(K, ℓ) * (pEdge β N)^ℓ`! -/
theorem cfgProb_any_traj_touching_long_le {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s₀ : Fin (numLayers d N)) {K : ℕ} (hK : K ≤ numLayers d N) (v : Tor d L) (ℓ : ℕ) :
    cfgProb (L := L) (N := N) (hd := hd) β q
      (fun ω => ∃ k ≤ K, ℓ ≤ pathJumpsFwd hL hd hN ω s₀ K ((segPermFwd hL hd hN ω s₀ k).symm v)) ≤
      ((ℓ + 1 : ℕ) : ℝ) * (Nat.choose K ℓ : ℝ) * (pEdge β N) ^ ℓ := by
  -- Helper: if no jump occurs strictly inside `[i₁, i₂)`, `segPermFwd` is constant!
  have hconst_no_jump : ∀ (ω : SwCfg d L N hd) (x : Tor d L) (i₁ i₂ : ℕ),
      i₁ ≤ i₂ → i₂ ≤ K →
      (∀ i : Fin K, i₁ ≤ i.val → i.val < i₂ → i ∉ jumpIndicesFwd hL hd hN ω s₀ K x) →
      segPermFwd hL hd hN ω s₀ i₂ x = segPermFwd hL hd hN ω s₀ i₁ x := by
    intro ω x i₁ i₂ h12 h2K hno
    induction i₂ with
    | zero =>
      have hi0 : i₁ = 0 := Nat.eq_zero_of_le_zero h12
      subst hi0; rfl
    | succ r ih =>
      by_cases h1r : i₁ = r + 1
      · subst h1r; rfl
      · have hr_no : (⟨r, by omega⟩ : Fin K) ∉ jumpIndicesFwd hL hd hN ω s₀ K x :=
          hno ⟨r, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        have hfalse : ω (Sum.inl (edgeSwOf hL hd (cycLayer s₀ r) (segPermFwd hL hd hN ω s₀ r x))) ≠ true := by
          simpa [jumpIndicesFwd] using hr_no
        rw [segPermFwd_succ, layerPerm_apply_eq, if_neg hfalse]
        exact ih (by omega) (by omega) (fun i hi1 hi2 => hno i hi1 (by omega))
  -- Cover event by finite union over `(m, I) ∈ Fin (ℓ + 1) × (Fin K).powersetCard ℓ`:
  let idxSet : Finset (Fin (ℓ + 1) × Finset (Fin K)) :=
    Finset.univ ×ˢ (Finset.univ : Finset (Fin K)).powersetCard ℓ
  let E_of : Fin (ℓ + 1) × Finset (Fin K) → Finset (EdgeSw d L N hd) := fun p =>
    if hI : p.2.card = ℓ then
      Finset.univ.image (reconEdgeSw hL hd s₀ (p.2.orderEmbOfFin hI) v p.1.val)
    else ∅
  have hE_card : ∀ p ∈ idxSet, (E_of p).card = ℓ := by
    intro ⟨m, I⟩ hp
    have hI : I.card = ℓ := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).2).2
    dsimp only [E_of]; rw [dif_pos hI]
    rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro j₁ j₂ heq
    have hlay := congrArg (fun e : EdgeSw d L N hd => e.1.1) heq
    rw [reconEdgeSw_layer, reconEdgeSw_layer] at hlay
    have hval := congrArg Fin.val hlay
    unfold cycLayer at hval; dsimp only at hval
    have hlt1 : (I.orderEmbOfFin hI j₁).val < numLayers d N := lt_of_lt_of_le (I.orderEmbOfFin hI j₁).isLt hK
    have hlt2 : (I.orderEmbOfFin hI j₂).val < numLayers d N := lt_of_lt_of_le (I.orderEmbOfFin hI j₂).isLt hK
    have hlt_eq : (I.orderEmbOfFin hI j₁).val = (I.orderEmbOfFin hI j₂).val := by
      have hm1 := Nat.mod_eq_of_lt (show s₀.val + (I.orderEmbOfFin hI j₁).val < 2 * numLayers d N by omega)
      have hm2 := Nat.mod_eq_of_lt (show s₀.val + (I.orderEmbOfFin hI j₂).val < 2 * numLayers d N by omega)
      have hsub1 : (s₀.val + (I.orderEmbOfFin hI j₁).val) % numLayers d N =
          if s₀.val + (I.orderEmbOfFin hI j₁).val < numLayers d N then s₀.val + (I.orderEmbOfFin hI j₁).val
          else s₀.val + (I.orderEmbOfFin hI j₁).val - numLayers d N := by
        split_ifs with h1
        · exact Nat.mod_eq_of_lt h1
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hsub2 : (s₀.val + (I.orderEmbOfFin hI j₂).val) % numLayers d N =
          if s₀.val + (I.orderEmbOfFin hI j₂).val < numLayers d N then s₀.val + (I.orderEmbOfFin hI j₂).val
          else s₀.val + (I.orderEmbOfFin hI j₂).val - numLayers d N := by
        split_ifs with h2
        · exact Nat.mod_eq_of_lt h2
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub1, hsub2] at hval; split_ifs at hval <;> omega
    exact (I.orderEmbOfFin hI).injective (Fin.ext hlt_eq)
  have hcov : ∀ ω : SwCfg d L N hd,
      (∃ k ≤ K, ℓ ≤ pathJumpsFwd hL hd hN ω s₀ K ((segPermFwd hL hd hN ω s₀ k).symm v)) →
      ∃ p ∈ idxSet, ∀ e ∈ E_of p, ω (Sum.inl e) = true := by
    rintro ω ⟨k, hkK, hge⟩
    set x := (segPermFwd hL hd hN ω s₀ k).symm v
    have hxk : segPermFwd hL hd hN ω s₀ k x = v := Equiv.apply_symm_apply _ v
    set J := jumpIndicesFwd hL hd hN ω s₀ K x
    set J_lt := J.filter (fun i : Fin K => i.val < k)
    set J_ge := J.filter (fun i : Fin K => k ≤ i.val)
    have hJ_card : J_lt.card + J_ge.card = J.card := by
      have h1 := Finset.card_filter_add_card_filter_not (s := J) (p := fun i : Fin K => i.val < k)
      have h2 : J.filter (fun i : Fin K => ¬ i.val < k) = J_ge := by
        ext i; simp only [Finset.mem_filter, J_ge, not_lt]
      rwa [h2] at h1
    set m : ℕ := min J_lt.card ℓ
    have hm_le_lt : m ≤ J_lt.card := min_le_left _ _
    have hm_le_l : m ≤ ℓ := min_le_right _ _
    have hlm_le_ge : ℓ - m ≤ J_ge.card := by
      have hge' : ℓ ≤ J.card := hge
      omega
    let embLt := J_lt.orderEmbOfFin rfl
    let embGe := J_ge.orderEmbOfFin rfl
    -- Take the largest `m` elements of `J_lt` and smallest `ℓ - m` elements of `J_ge`!
    let I_lt : Finset (Fin K) := (Finset.univ : Finset (Fin m)).image (fun r => embLt ⟨J_lt.card - m + r.val, by omega⟩)
    let I_ge : Finset (Fin K) := (Finset.univ : Finset (Fin (ℓ - m))).image (fun r => embGe ⟨r.val, by omega⟩)
    let I : Finset (Fin K) := I_lt ∪ I_ge
    have hI_lt_sub : I_lt ⊆ J_lt := by
      intro i hi; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hi; exact J_lt.orderEmbOfFin_mem rfl _
    have hI_ge_sub : I_ge ⊆ J_ge := by
      intro i hi; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hi; exact J_ge.orderEmbOfFin_mem rfl _
    have hdisj_I : Disjoint I_lt I_ge := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have hlt1 := (Finset.mem_filter.mp (hI_lt_sub h1)).2
      have hge2 := (Finset.mem_filter.mp (hI_ge_sub h2)).2
      omega
    have hI_lt_card : I_lt.card = m := by
      rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
      intro r₁ r₂ heq
      have h1 := embLt.injective heq
      have h2 : J_lt.card - m + r₁.val = J_lt.card - m + r₂.val := congrArg Fin.val h1
      exact Fin.ext (by omega)
    have hI_ge_card : I_ge.card = ℓ - m := by
      rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
      intro r₁ r₂ heq
      have h1 := embGe.injective heq
      have h2 : r₁.val = r₂.val := congrArg (fun z : Fin J_ge.card => z.val) h1
      exact Fin.ext h2
    have hI_card : I.card = ℓ := by
      rw [Finset.card_union_of_disjoint hdisj_I, hI_lt_card, hI_ge_card]; omega
    let a := I.orderEmbOfFin hI_card
    -- Explicit identification of `a j` for `j < m` and `j ≥ m`:
    have hpiece_mono : StrictMono (fun j : Fin ℓ =>
        if h : j.val < m then embLt ⟨J_lt.card - m + j.val, by omega⟩ else embGe ⟨j.val - m, by omega⟩) := by
      intro j₁ j₂ hlt
      dsimp only
      have hlt' : j₁.val < j₂.val := hlt
      split_ifs with h1 h2
      · exact embLt.strictMono (show (⟨J_lt.card - m + j₁.val, _⟩ : Fin J_lt.card) < ⟨J_lt.card - m + j₂.val, _⟩ by
          show J_lt.card - m + j₁.val < J_lt.card - m + j₂.val; omega)
      · have m1 : (embLt ⟨J_lt.card - m + j₁.val, by omega⟩).val < k :=
          (Finset.mem_filter.mp (J_lt.orderEmbOfFin_mem rfl ⟨J_lt.card - m + j₁.val, by omega⟩)).2
        have m2 : k ≤ (embGe ⟨j₂.val - m, by omega⟩).val :=
          (Finset.mem_filter.mp (J_ge.orderEmbOfFin_mem rfl ⟨j₂.val - m, by omega⟩)).2
        exact Fin.lt_def.mpr (lt_of_lt_of_le m1 m2)
      · omega
      · exact embGe.strictMono (show (⟨j₁.val - m, _⟩ : Fin J_ge.card) < ⟨j₂.val - m, _⟩ by
          show j₁.val - m < j₂.val - m; omega)
    let f_emb : Fin ℓ ↪o Fin K := OrderEmbedding.ofStrictMono _ hpiece_mono
    have hf_apply : ∀ j : Fin ℓ, f_emb j =
        if h : j.val < m then embLt ⟨J_lt.card - m + j.val, by omega⟩ else embGe ⟨j.val - m, by omega⟩ :=
      fun _ => rfl
    have hrange : Finset.univ.image f_emb = I := by
      ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, I, Finset.mem_union, I_lt, I_ge]
      constructor
      · rintro ⟨j, rfl⟩; rw [hf_apply]; split_ifs with h
        · exact Or.inl ⟨⟨j.val, h⟩, rfl⟩
        · exact Or.inr ⟨⟨j.val - m, by have := j.isLt; omega⟩, rfl⟩
      · rintro (⟨r, rfl⟩ | ⟨r, rfl⟩)
        · refine ⟨⟨r.val, by have := r.isLt; omega⟩, ?_⟩
          rw [hf_apply, dif_pos r.isLt]
        · refine ⟨⟨m + r.val, by have := r.isLt; omega⟩, ?_⟩
          rw [hf_apply, dif_neg (by dsimp; omega)]; congr 1; exact Fin.ext (by dsimp; omega)
    have heq_emb : a = f_emb := by
      have h1 : Set.range (a : Fin ℓ → Fin K) = (I : Set (Fin K)) := Finset.range_orderEmbOfFin I hI_card
      have h2 : Set.range (f_emb : Fin ℓ → Fin K) = (I : Set (Fin K)) := by rw [← hrange]; ext z; simp
      exact OrderEmbedding.eq_of_range_eq (h1.trans h2.symm)
    have ha_eq_lt : ∀ j : Fin ℓ, (hj : j.val < m) → a j = embLt ⟨J_lt.card - m + j.val, by omega⟩ := fun j hj => by
      rw [heq_emb, hf_apply, dif_pos hj]
    have ha_eq_ge : ∀ j : Fin ℓ, (hj : ¬ j.val < m) → a j = embGe ⟨j.val - m, by omega⟩ := fun j hj => by
      rw [heq_emb, hf_apply, dif_neg hj]
    -- Every `a j` is in `J`:
    have ha_mem_J : ∀ j : Fin ℓ, a j ∈ J := fun j => by
      have hm : a j ∈ I := I.orderEmbOfFin_mem hI_card j
      rcases Finset.mem_union.mp hm with h1 | h2
      · exact (Finset.mem_filter.mp (hI_lt_sub h1)).1
      · exact (Finset.mem_filter.mp (hI_ge_sub h2)).1
    -- No jump strictly between consecutive elements of `I_lt` or between last of `I_lt` and `k`:
    have hpos_bwd : ∀ r : ℕ, (hr : r < m) →
        segPermFwd hL hd hN ω s₀ ((a ⟨m - 1 - r, by omega⟩).val + 1) x = reconPosBwd hd s₀ a v m r := by
      intro r
      induction r with
      | zero =>
        intro hm0
        simp only [Nat.sub_zero]
        dsimp only [reconPosBwd]
        have ha_last : a ⟨m - 1, by omega⟩ = embLt ⟨J_lt.card - 1, by omega⟩ := by
          rw [ha_eq_lt ⟨m - 1, by omega⟩ (by dsimp; omega)]
          congr 1; exact Fin.ext (by dsimp; omega)
        have hlt_k : (a ⟨m - 1, by omega⟩).val < k := by
          rw [ha_last]; exact (Finset.mem_filter.mp (J_lt.orderEmbOfFin_mem rfl _)).2
        have hno : ∀ i : Fin K, (a ⟨m - 1, by omega⟩).val + 1 ≤ i.val → i.val < k → i ∉ J := by
          intro i hi1 hi2 hiJ
          have hi_lt : i ∈ J_lt := Finset.mem_filter.mpr ⟨hiJ, hi2⟩
          have hr_mem : i ∈ Set.range embLt := by rw [Finset.range_orderEmbOfFin]; exact hi_lt
          obtain ⟨q, hq⟩ := hr_mem
          have hq_le : q ≤ ⟨J_lt.card - 1, by omega⟩ := by show q.val ≤ J_lt.card - 1; have := q.isLt; omega
          have hle : i ≤ embLt ⟨J_lt.card - 1, by omega⟩ := hq ▸ embLt.monotone hq_le
          rw [← ha_last] at hle
          have hle' : i.val ≤ (a ⟨m - 1, by omega⟩).val := hle
          omega
        exact (hconst_no_jump ω x _ k (by omega) hkK hno).symm.trans hxk
      | succ r ih =>
        intro hr1
        have hprev := ih (by omega)
        have hj_prev : a ⟨m - 1 - r, by omega⟩ ∈ J := ha_mem_J ⟨m - 1 - r, by omega⟩
        have hsw_prev : ω (Sum.inl (edgeSwOf hL hd (cycLayer s₀ (a ⟨m - 1 - r, by omega⟩).val)
            (segPermFwd hL hd hN ω s₀ (a ⟨m - 1 - r, by omega⟩).val x))) = true :=
          (Finset.mem_filter.mp hj_prev).2
        have hstep_prev : segPermFwd hL hd hN ω s₀ (a ⟨m - 1 - r, by omega⟩).val x =
            mate (layerM hd (cycLayer s₀ (a ⟨m - 1 - r, by omega⟩).val)) (reconPosBwd hd s₀ a v m r) := by
          have h1 : segPermFwd hL hd hN ω s₀ ((a ⟨m - 1 - r, by omega⟩).val + 1) x =
              mate (layerM hd (cycLayer s₀ (a ⟨m - 1 - r, by omega⟩).val))
                (segPermFwd hL hd hN ω s₀ (a ⟨m - 1 - r, by omega⟩).val x) := by
            rw [segPermFwd_succ, layerPerm_apply_eq, if_pos hsw_prev]
          rw [hprev] at h1
          have h2 := congrArg (mate (layerM hd (cycLayer s₀ (a ⟨m - 1 - r, by omega⟩).val))) h1
          rw [mate_invol hL] at h2; exact h2.symm
        have hrecon : reconPosBwd hd s₀ a v m (r + 1) =
            mate (layerM hd (cycLayer s₀ (a ⟨m - 1 - r, by omega⟩).val)) (reconPosBwd hd s₀ a v m r) := by
          dsimp only [reconPosBwd]; rw [dif_pos ⟨by omega, by omega⟩]
        rw [hrecon, ← hstep_prev]
        have hlt_a : (a ⟨m - 1 - (r + 1), by omega⟩).val < (a ⟨m - 1 - r, by omega⟩).val :=
          a.strictMono (show (⟨m - 1 - (r + 1), _⟩ : Fin ℓ) < ⟨m - 1 - r, _⟩ by
            show m - 1 - (r + 1) < m - 1 - r; omega)
        have hno : ∀ i : Fin K, (a ⟨m - 1 - (r + 1), by omega⟩).val + 1 ≤ i.val →
            i.val < (a ⟨m - 1 - r, by omega⟩).val → i ∉ J := by
          intro i hi1 hi2 hiJ
          have hi_k : i.val < k := by
            have hmk : (a ⟨m - 1 - r, by omega⟩).val < k := by
              rw [ha_eq_lt ⟨m - 1 - r, by omega⟩ (by dsimp; omega)]
              exact (Finset.mem_filter.mp (J_lt.orderEmbOfFin_mem rfl _)).2
            omega
          have hi_lt : i ∈ J_lt := Finset.mem_filter.mpr ⟨hiJ, hi_k⟩
          have hr_mem : i ∈ Set.range embLt := by rw [Finset.range_orderEmbOfFin]; exact hi_lt
          obtain ⟨q, hq⟩ := hr_mem
          have h1 : embLt ⟨J_lt.card - m + (m - 1 - (r + 1)), by omega⟩ < embLt q := by
            rw [hq, ← ha_eq_lt ⟨m - 1 - (r + 1), by omega⟩ (by dsimp; omega)]; exact Nat.lt_of_succ_le hi1
          have h2 : embLt q < embLt ⟨J_lt.card - m + (m - 1 - r), by omega⟩ := by
            rw [hq, ← ha_eq_lt ⟨m - 1 - r, by omega⟩ (by dsimp; omega)]; exact hi2
          have hq1 : J_lt.card - m + (m - 1 - (r + 1)) < q.val := embLt.lt_iff_lt.mp h1
          have hq2 : q.val < J_lt.card - m + (m - 1 - r) := embLt.lt_iff_lt.mp h2
          omega
        exact (hconst_no_jump ω x _ _ (by omega) (a ⟨m - 1 - r, by omega⟩).isLt.le hno).symm
    have hpos_fwd : ∀ r : ℕ, (hr : m + r < ℓ) →
        segPermFwd hL hd hN ω s₀ (a ⟨m + r, hr⟩).val x = reconPosFwd hd s₀ a v m r := by
      intro r
      induction r with
      | zero =>
        intro hm0
        dsimp only [reconPosFwd]
        have ha_first : a ⟨m, hm0⟩ = embGe ⟨0, by omega⟩ := by
          rw [ha_eq_ge ⟨m, hm0⟩ (by dsimp; omega)]; congr 1; exact Fin.ext (by dsimp; omega)
        have hge_k : k ≤ (a ⟨m, hm0⟩).val := by
          rw [ha_first]; exact (Finset.mem_filter.mp (J_ge.orderEmbOfFin_mem rfl _)).2
        have hno : ∀ i : Fin K, k ≤ i.val → i.val < (a ⟨m, hm0⟩).val → i ∉ J := by
          intro i hi1 hi2 hiJ
          have hi_ge : i ∈ J_ge := Finset.mem_filter.mpr ⟨hiJ, hi1⟩
          have hr_mem : i ∈ Set.range embGe := by rw [Finset.range_orderEmbOfFin]; exact hi_ge
          obtain ⟨q, hq⟩ := hr_mem
          have hle : embGe ⟨0, by omega⟩ ≤ embGe q := embGe.monotone (Nat.zero_le q.val)
          rw [hq, ← ha_first] at hle
          have hle' : (a ⟨m, hm0⟩).val ≤ i.val := hle
          omega
        rw [← hxk]; exact hconst_no_jump ω x k _ hge_k (a ⟨m, hm0⟩).isLt.le hno
      | succ r ih =>
        intro hr1
        have hprev := ih (by omega)
        have hj_prev : a ⟨m + r, by omega⟩ ∈ J := ha_mem_J ⟨m + r, by omega⟩
        have hsw_prev : ω (Sum.inl (edgeSwOf hL hd (cycLayer s₀ (a ⟨m + r, by omega⟩).val)
            (segPermFwd hL hd hN ω s₀ (a ⟨m + r, by omega⟩).val x))) = true :=
          (Finset.mem_filter.mp hj_prev).2
        have hstep_prev : segPermFwd hL hd hN ω s₀ ((a ⟨m + r, by omega⟩).val + 1) x =
            reconPosFwd hd s₀ a v m (r + 1) := by
          rw [segPermFwd_succ, layerPerm_apply_eq, if_pos hsw_prev, hprev]
          dsimp only [reconPosFwd]; rw [dif_pos (by omega)]
        rw [← hstep_prev]
        have hlt_a : (a ⟨m + r, by omega⟩).val < (a ⟨m + (r + 1), hr1⟩).val :=
          a.strictMono (show (⟨m + r, _⟩ : Fin ℓ) < ⟨m + (r + 1), hr1⟩ by show m + r < m + (r + 1); omega)
        have hno : ∀ i : Fin K, (a ⟨m + r, by omega⟩).val + 1 ≤ i.val →
            i.val < (a ⟨m + (r + 1), hr1⟩).val → i ∉ J := by
          intro i hi1 hi2 hiJ
          have hi_k : k ≤ i.val := by
            have hmk : k ≤ (a ⟨m + r, by omega⟩).val := by
              rw [ha_eq_ge ⟨m + r, by omega⟩ (by dsimp; omega)]
              exact (Finset.mem_filter.mp (J_ge.orderEmbOfFin_mem rfl _)).2
            omega
          have hi_ge : i ∈ J_ge := Finset.mem_filter.mpr ⟨hiJ, hi_k⟩
          have hr_mem : i ∈ Set.range embGe := by rw [Finset.range_orderEmbOfFin]; exact hi_ge
          obtain ⟨q, hq⟩ := hr_mem
          have h1 : embGe ⟨r, by omega⟩ < embGe q := by
            have he1 : a ⟨m + r, by omega⟩ = embGe ⟨r, by omega⟩ := by
              rw [ha_eq_ge ⟨m + r, by omega⟩ (by dsimp; omega)]; congr 1; exact Fin.ext (by dsimp; omega)
            rw [hq, ← he1]; exact Nat.lt_of_succ_le hi1
          have h2 : embGe q < embGe ⟨r + 1, by omega⟩ := by
            have he2 : a ⟨m + (r + 1), hr1⟩ = embGe ⟨r + 1, by omega⟩ := by
              rw [ha_eq_ge ⟨m + (r + 1), hr1⟩ (by dsimp; omega)]; congr 1; exact Fin.ext (by dsimp; omega)
            rw [hq, ← he2]; exact hi2
          have hq1 : r < q.val := embGe.lt_iff_lt.mp h1
          have hq2 : q.val < r + 1 := embGe.lt_iff_lt.mp h2
          omega
        exact hconst_no_jump ω x _ _ (by omega) (a ⟨m + (r + 1), hr1⟩).isLt.le hno
    -- Therefore EVERY switch in `E_of (⟨m, _⟩, I)` is `true`!
    refine ⟨(⟨m, by omega⟩, I), Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI_card⟩⟩, ?_⟩
    intro e he
    dsimp only [E_of] at he; rw [dif_pos hI_card] at he
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
    have hj_lt : j.val < ℓ := j.isLt
    have hj_mem : a j ∈ J := ha_mem_J j
    have hj_sw : ω (Sum.inl (edgeSwOf hL hd (cycLayer s₀ (a j).val)
        (segPermFwd hL hd hN ω s₀ (a j).val x))) = true := (Finset.mem_filter.mp hj_mem).2
    unfold reconEdgeSw
    split_ifs with hjm
    · have hpb := hpos_bwd (m - 1 - j.val) (by omega)
      have hidx : (⟨m - 1 - (m - 1 - j.val), by omega⟩ : Fin ℓ) = j := Fin.ext (by dsimp; omega)
      rw [hidx] at hpb
      have hmate : segPermFwd hL hd hN ω s₀ ((a j).val + 1) x =
          mate (layerM hd (cycLayer s₀ (a j).val)) (segPermFwd hL hd hN ω s₀ (a j).val x) := by
        rw [segPermFwd_succ, layerPerm_apply_eq, if_pos hj_sw]
      rw [← hpb, hmate, edgeSwOf_mate]; exact hj_sw
    · have hpf := hpos_fwd (j.val - m) (by omega)
      have hidx : (⟨m + (j.val - m), by omega⟩ : Fin ℓ) = j := Fin.ext (by dsimp; omega)
      rw [hidx] at hpf
      rw [← hpf]; exact hj_sw
  -- Union bound over `idxSet`:
  refine ((cfgProb_mono hβ hN hq0 hq1 hcov).trans
    (cfgProb_biUnion_finset_le hβ hN hq0 hq1 idxSet (fun p ω => ∀ e ∈ E_of p, ω (Sum.inl e) = true))).trans_eq ?_
  calc ∑ p ∈ idxSet, cfgProb (L := L) (N := N) (hd := hd) β q (fun ω => ∀ e ∈ E_of p, ω (Sum.inl e) = true)
      = ∑ p ∈ idxSet, (pEdge β N) ^ ℓ := by
        apply Finset.sum_congr rfl; intro p hp
        rw [cfgProb_edgeSw_all_true, hE_card p hp]
    _ = (idxSet.card : ℝ) * (pEdge β N) ^ ℓ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((ℓ + 1 : ℕ) : ℝ) * (Nat.choose K ℓ : ℝ) * (pEdge β N) ^ ℓ := by
        simp only [idxSet, Finset.card_product, Finset.card_univ, Fintype.card_fin,
          Finset.card_powersetCard, Nat.cast_mul]

/-! ## Section 3: Master Good-Exposure Event `GoodExposureD7` & Uniform Confined Nash Decay -/

/-- The §16.7.1 good exposure predicate `GoodExposureD7` on `SwCfg d L N hd`:
1. Absolute bad rounds (`¬ JumpFreeRound ∨ ¬ nashSparseT`) in one period `≤ N / (100 * β)`.
2. `(D7)` Local blocked-site count in `B(z, r) ∩ B(x₀, A + 1)` at EVERY layer `s` is `≤ C_d7 * β^(1/32) * (1 + r/√β)^d`.
3. `(D7)` Unit-interval forced-jump count touching `B(z, r) ∩ B(x₀, A + 1)` over ANY `R_u` rounds
   with `R_u * β ≤ N` is `≤ C_d7 * β^(1/32) * (1 + r/√β)^d`. -/
def GoodExposureD7 {d L N : ℕ} [NeZero L] (bt : BootToolkit d) (hL : Even L) (hN : 0 < N)
    (β : ℝ) (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L))
    (x₀ : Fin d → ℤ) (A C_d7 : ℝ) (ω : SwCfg d L N bt.hd) : Prop :=
  let P := softPins d L N ∪ testPins s₀ T₀
  -- (1) Absolute bad rounds in one period `≤ N / (100 * β)`:
  ((Finset.univ.filter (fun r : Fin N =>
      ¬ (JumpFreeRound hL bt.hd hN P ω (cycLayer s₀ (2 * d * r.val)) ∧
         nashSparseT (blockedAtLayer hL bt.hd hN P (cycLayer s₀ (2 * d * r.val)) ω)
           x₀ A bt.M_nash (L / 4 + 2)))).card : ℝ) ≤ (N : ℝ) / (100 * β) ∧
  -- (2) `(D7)` Blocked sites in `B(z, r) ∩ B(x₀, A + 1)` at EVERY layer `s`:
  (∀ (s : Fin (numLayers d N)) (z : Fin d → ℤ), rhoZ z x₀ ≤ A + 1 → ∀ r : ℝ, 1 ≤ r →
    (((cubeZ x₀ (Nat.floor (A + 1))).filter (fun w =>
        rhoZ w z ≤ r ∧ redT (L := L) w ∈ blockedAtLayer hL bt.hd hN P s ω)).card : ℝ) ≤
      C_d7 * β ^ ((1 : ℝ) / 32) * (1 + r / Real.sqrt β) ^ d) ∧
  -- (3) `(D7)` Unit-interval forced jumps touching `B(z, r) ∩ B(x₀, A + 1)`:
  (∀ (r₀ : Fin N) (R_u : ℕ), (R_u : ℝ) * β ≤ (N : ℝ) →
    ∀ (z : Fin d → ℤ), rhoZ z x₀ ≤ A + 1 → ∀ r : ℝ, 1 ≤ r →
    (∑ i ∈ Finset.range (2 * d * R_u),
      (((cubeZ x₀ (Nat.floor (A + 1))).filter (fun w =>
          rhoZ w z ≤ r ∧
          ω (Sum.inl (edgeSwOf hL bt.hd (cycLayer (cycLayer s₀ (2 * d * r₀.val)) i) (redT w))) = true ∧
          (redT (L := L) w ∈ blockedAtLayer hL bt.hd hN P (cycLayer (cycLayer s₀ (2 * d * r₀.val)) i) ω ∨
           mate (layerM bt.hd (cycLayer (cycLayer s₀ (2 * d * r₀.val)) i)) (redT w) ∈
             blockedAtLayer hL bt.hd hN P (cycLayer (cycLayer s₀ (2 * d * r₀.val)) i) ω))).card : ℝ)) ≤
      C_d7 * β ^ ((1 : ℝ) / 32) * (1 + r / Real.sqrt β) ^ d)

/-- Uniform forward AND backward confined Nash pointwise decay on `GoodExposureD7`:
for ANY starting round `r₀ : Fin N` and ANY `R ≥ 2` rounds with `1 ≤ R * β / N`,
both `extSegBox` and `(extSegBox)ᵀ` are bounded by `C_pt * (R * β / N)^(-d/2)` on holes! -/
theorem goodExposureD7_nash_decay {d L N : ℕ} [NeZero L] (bt : BootToolkit d)
    (hL : Even L) (hN : 0 < N) {β A C_d7 : ℝ} (hβ1 : 1 ≤ β)
    (hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ))
    (hA : bt.A₀_nash ≤ A) (hLA : 100 * (A + 1) ≤ (L : ℝ))
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (x₀ : Fin d → ℤ)
    (ω : SwCfg d L N bt.hd) (hGood : GoodExposureD7 bt hL hN β s₀ T₀ x₀ A C_d7 ω)
    (r₀ : Fin N) {R : ℕ} (hR : 2 ≤ R) (ht1 : 1 ≤ (R : ℝ) * β / (N : ℝ)) :
    let P := softPins d L N ∪ testPins s₀ T₀
    let s_start := cycLayer s₀ (2 * d * r₀.val)
    ∀ u ∈ boxT x₀ A, ∀ v ∈ boxT x₀ A,
      u ∉ blockedAtLayer hL bt.hd hN P s_start ω →
      v ∉ blockedAtLayer hL bt.hd hN P (cycLayer s_start (2 * d * R)) ω →
      extSegBox hL bt.hd hN β P ω x₀ A s_start (2 * d * R) v u ≤
        bt.C_pt * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) ∧
      (extSegBox hL bt.hd hN β P ω x₀ A s_start (2 * d * R))ᵀ u v ≤
        bt.C_pt * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) := by
  intro P s_start u hu v hv hu_nb hv_nb
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hRA : A + 2 ≤ ((L / 4 + 2 : ℕ) : ℝ) := by
    have : L < 4 * (L / 4 + 1) := by omega
    have hcast : (L : ℝ) < 4 * ((L / 4 + 1 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at hcast ⊢; linarith
  have hRL : ((L / 4 + 2 : ℕ) : ℝ) < (L : ℝ) / 2 := by
    have hL100 : (100 : ℝ) ≤ (L : ℝ) := by linarith [bt.hA₀_nash, hA]
    have hL100N : 100 ≤ L := by exact_mod_cast hL100
    have : 2 * (L / 4 + 2) < L := by omega
    have hcast : (2 : ℝ) * ((L / 4 + 2 : ℕ) : ℝ) < (L : ℝ) := by exact_mod_cast this
    linarith
  -- Count bad rounds in `Fin R`: each period-round `r' ∈ Fin N` is visited at most `R / N + 1` times!
  let badRound : Fin N → Prop := fun r =>
    ¬ (JumpFreeRound hL bt.hd hN P ω (cycLayer s₀ (2 * d * r.val)) ∧
       nashSparseT (blockedAtLayer hL bt.hd hN P (cycLayer s₀ (2 * d * r.val)) ω)
         x₀ A bt.M_nash (L / 4 + 2))
  let badR : Finset (Fin R) := Finset.univ.filter (fun r : Fin R =>
    ¬ (JumpFreeRound hL bt.hd hN P ω (cycLayer s_start (2 * d * r.val)) ∧
       nashSparseT (blockedAtLayer hL bt.hd hN P (cycLayer s_start (2 * d * r.val)) ω)
         x₀ A bt.M_nash (L / 4 + 2)))
  have hcyc_mod : ∀ r : Fin R,
      cycLayer s_start (2 * d * r.val) = cycLayer s₀ (2 * d * ((r₀.val + r.val) % N)) := by
    intro r
    apply Fin.ext; unfold s_start cycLayer numLayers; dsimp only
    have hmod_add : (s₀.val + 2 * d * r₀.val) % (2 * d * N) + 2 * d * r.val ≡
        s₀.val + 2 * d * (r₀.val + r.val) [MOD 2 * d * N] := by
      have h1 : (s₀.val + 2 * d * r₀.val) % (2 * d * N) ≡ s₀.val + 2 * d * r₀.val [MOD 2 * d * N] :=
        Nat.mod_modEq _ _
      simpa [Nat.mul_add, Nat.add_assoc] using h1.add_right (2 * d * r.val)
    have hmod_mul : 2 * d * (r₀.val + r.val) ≡ 2 * d * ((r₀.val + r.val) % N) [MOD 2 * d * N] := by
      have hq : r₀.val + r.val = N * ((r₀.val + r.val) / N) + (r₀.val + r.val) % N :=
        (Nat.div_add_mod _ _).symm
      rw [Nat.ModEq]
      conv_lhs => rw [hq, Nat.mul_add]
      rw [show 2 * d * (N * ((r₀.val + r.val) / N)) = (2 * d * N) * ((r₀.val + r.val) / N) by ring,
        Nat.mul_add_mod]
    exact hmod_add.trans (Nat.ModEq.add_left s₀.val hmod_mul)
  have hbadR_card : (badR.card : ℝ) ≤ (R : ℝ) / 10 := by
    let mapMod : Fin R → Fin N := fun r => ⟨(r₀.val + r.val) % N, Nat.mod_lt _ hN⟩
    have hmaps : ∀ r ∈ badR, mapMod r ∈ Finset.univ.filter badRound := by
      intro r hr
      have hr' := (Finset.mem_filter.mp hr).2
      rw [hcyc_mod r] at hr'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩
    have hfib : ∀ q ∈ Finset.univ.filter badRound, (badR.filter (fun r => mapMod r = q)).card ≤ R / N + 1 := by
      intro q _
      let inj : Fin R → Fin (R / N + 1) := fun r => ⟨r.val / N, Nat.lt_succ_of_le (Nat.div_le_div_right r.isLt.le)⟩
      have hinj : Set.InjOn inj (badR.filter (fun r => mapMod r = q)) := by
        intro r₁ h1 r₂ h2 heq
        have hm1 : (r₀.val + r₁.val) % N = q.val := congrArg Fin.val (Finset.mem_filter.mp h1).2
        have hm2 : (r₀.val + r₂.val) % N = q.val := congrArg Fin.val (Finset.mem_filter.mp h2).2
        have hd_eq : r₁.val / N = r₂.val / N := congrArg Fin.val heq
        have hmod_eq : r₁.val % N = r₂.val % N := by
          have h12 : (r₀.val + r₁.val) % N = (r₀.val + r₂.val) % N := hm1.trans hm2.symm
          have hle1 := Nat.mod_lt r₁.val hN
          have hle2 := Nat.mod_lt r₂.val hN
          have heq1 : (r₀.val % N + r₁.val % N) % N = (r₀.val % N + r₂.val % N) % N := by
            rwa [← Nat.add_mod, ← Nat.add_mod]
          have ha := Nat.mod_lt r₀.val hN
          have hsplit : ∀ a b : ℕ, a < N → b < N → (a + b) % N = if a + b < N then a + b else a + b - N := by
            intro a b ha' hb'; split_ifs with hlt
            · exact Nat.mod_eq_of_lt hlt
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hsplit _ _ ha hle1, hsplit _ _ ha hle2] at heq1
          split_ifs at heq1 <;> omega
        have hdiv1 := Nat.div_add_mod r₁.val N
        have hdiv2 := Nat.div_add_mod r₂.val N
        rw [hd_eq, hmod_eq] at hdiv1
        exact Fin.ext (by omega)
      calc (badR.filter (fun r => mapMod r = q)).card
          = ((badR.filter (fun r => mapMod r = q)).image inj).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin (R / N + 1))).card := Finset.card_le_card (Finset.subset_univ _)
        _ = R / N + 1 := by simp
    have hcard_nat : badR.card ≤ (Finset.univ.filter badRound).card * (R / N + 1) := by
      have hpart := Finset.card_eq_sum_card_fiberwise (f := mapMod) (s := badR) (t := Finset.univ.filter badRound) hmaps
      rw [hpart]
      calc ∑ q ∈ Finset.univ.filter badRound, (badR.filter (fun r => mapMod r = q)).card
          ≤ ∑ _q ∈ Finset.univ.filter badRound, (R / N + 1) := Finset.sum_le_sum hfib
        _ = (Finset.univ.filter badRound).card * (R / N + 1) := by rw [Finset.sum_const, smul_eq_mul]
    have hcard_R : (badR.card : ℝ) ≤ ((Finset.univ.filter badRound).card : ℝ) * ((R : ℝ) / (N : ℝ) + 1) := by
      have hdiv_le : ((R / N + 1 : ℕ) : ℝ) ≤ (R : ℝ) / (N : ℝ) + 1 := by
        push_cast; linarith [Nat.cast_div_le (m := R) (n := N) (α := ℝ)]
      calc (badR.card : ℝ)
          ≤ ((Finset.univ.filter badRound).card : ℝ) * ((R / N + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_nat
        _ ≤ ((Finset.univ.filter badRound).card : ℝ) * ((R : ℝ) / (N : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hdiv_le (Nat.cast_nonneg _)
    have hgood1 : ((Finset.univ.filter badRound).card : ℝ) ≤ (N : ℝ) / (100 * β) := hGood.1
    have hNR_le : (N : ℝ) ≤ (R : ℝ) * β := (one_le_div hNpos).mp ht1
    calc (badR.card : ℝ)
        ≤ ((N : ℝ) / (100 * β)) * ((R : ℝ) / (N : ℝ) + 1) :=
          hcard_R.trans (mul_le_mul_of_nonneg_right hgood1 (by positivity))
      _ = (R : ℝ) / (100 * β) + (N : ℝ) / (100 * β) := by
          have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
          have hβne : β ≠ 0 := hβpos.ne'
          field_simp
      _ ≤ (R : ℝ) / 100 + (R : ℝ) / 100 := by
          have h1 : (R : ℝ) / (100 * β) ≤ (R : ℝ) / 100 := by
            apply div_le_div_of_nonneg_left (Nat.cast_nonneg R) (by norm_num) (by linarith)
          have h2 : (N : ℝ) / (100 * β) ≤ (R : ℝ) / 100 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
          linarith
      _ ≤ (R : ℝ) / 10 := by linarith
  have hpt := bt.hNash hL hN hβpos hN_big s₀ T₀ ω x₀ hA hRA hRL s_start hR hbadR_card u hu v hv hu_nb hv_nb
  exact ⟨hpt, by simpa [Matrix.transpose_apply] using hpt⟩

end
end TothOCW
