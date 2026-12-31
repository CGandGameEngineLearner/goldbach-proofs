import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.PathCylinderAlgebra
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.DelayedTail
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.OffDiagSchur
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.ImprovedBootstrap
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.TwoPointCoupling
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RWIncrements
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.SameOrbitPositivity

/-!
# Section 16.7.2 Two-Sided Delayed Tail, One-Sided `m`-Step Bound & Positivity
-/

namespace TothOCW

open Finset BigOperators Matrix MeasureTheory
open scoped Classical Matrix

noncomputable section

private lemma killedA_bounds {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (hT₀ : T₀.Nonempty)
    (ω : SwCfg d L N hd) (i j : Tor d L) :
    let kd := mkKilledData hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω
    let U := Uext hL hd hN β q s₀ T₀ ω
    0 ≤ kd.A i j ∧ kd.A i j ≤ Uᵀ i j := by
  intro kd U
  have hU_nn : 0 ≤ U j i := by
    unfold U Uext; simp only [Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (by linarith only [hq1]) ((Kext_doubly_stoch hL hd hN hβ s₀ T₀ ω).1 j i)
  rw [kd.hA_def]; dsimp only
  split_ifs
  · exact ⟨le_rfl, hU_nn⟩
  · exact ⟨hU_nn, le_rfl⟩

/-! ## Section 1: Two-Sided Delayed Tail Bound at Arbitrary `n ≥ 1` -/

private lemma dirichletT_eq_ip_sub_transpose {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (hN : 0 < N) (β q : ℝ) (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L))
    (ω : SwCfg d L N hd) (v : Tor d L → ℝ) :
    dirichletT hL hd hN β q s₀ T₀ ω v =
      ipT v (v - (Uext hL hd hN β q s₀ T₀ ω)ᵀ *ᵥ v) := by
  unfold dirichletT
  set U := Uext hL hd hN β q s₀ T₀ ω
  have hsym : ipT v (U *ᵥ v) = ipT v (Uᵀ *ᵥ v) := by
    rw [ipT_comm, ipT_mulVec]
  unfold ipT at hsym ⊢
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_sub, mul_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : ∑ x : Tor d L, v x * (1 / 2 * (U *ᵥ v) x) = (1 / 2 : ℝ) * ∑ x : Tor d L, v x * (U *ᵥ v) x := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
  have h2 : ∑ x : Tor d L, v x * (1 / 2 * (Uᵀ *ᵥ v) x) = (1 / 2 : ℝ) * ∑ x : Tor d L, v x * (Uᵀ *ᵥ v) x := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
  linarith only [hsym, h1, h2]

private lemma sum_comp_le_univ {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (emb : α → β) (hemb : Function.Injective emb) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ a : α, f (emb a) ≤ ∑ b : β, f b := by
  rw [← Finset.sum_image (f := f) (fun _ _ _ _ h => hemb h)]
  exact Finset.sum_le_univ_sum_of_nonneg hf

private lemma matrix_mul_pow_comm {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (n : ℕ) : M * M ^ n = M ^ n * M := by
  rw [← pow_succ', ← pow_succ]

private lemma ipT_pow_split {d L : ℕ} [NeZero L] (M : Matrix (Tor d L) (Tor d L) ℝ)
    (u w : Tor d L → ℝ) (n : ℕ) :
    ipT ((M ^ (2 * n)) *ᵥ u) w = ipT ((M ^ n) *ᵥ u) ((Mᵀ ^ n) *ᵥ w) := by
  rw [two_mul, pow_add, ← Matrix.mulVec_mulVec, ipT_mulVec, Matrix.transpose_pow]

private lemma Kext_transpose_pow_eq {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (ω : SwCfg d L N hd) (k : ℕ) :
    (Kext hL hd hN β s₀ T₀ ω)ᵀ ^ k =
      (extSegMat hL hd hN β (softPins d L N ∪ testPins s₀ T₀) ω s₀ (2 * d * (k * N)))ᵀ := by
  rw [← Matrix.transpose_pow, Kext_pow_eq_extSegMat]

set_option maxHeartbeats 1200000 in
/-- Unified averaged slice-pairing bound (both `bwd = false` and `bwd = true`) for `v ω = (Uᵀ)^n *ᵥ f`,
yielding the two coupled inequalities of Section 16.2 / Section 16.7.2 at arbitrary `n ≥ 1`. -/
theorem two_sided_delayed_tail_ineqs {d L N : ℕ} [NeZero L] (bt : BootToolkit d)
    (hL : Even L) (hN : 0 < N) (hN6 : 6 ∣ N)
    {β q C_A regErr_n : ℝ} (hβ1 : 1 ≤ β) (hq0 : 0 < q) (hq1 : q < 1)
    (hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ))
    (hCA_all : bt.A₀_all ≤ C_A) (hCA_prop : bt.C_prop ≤ C_A)
    (hp_le : β ^ (-(9 : ℝ) / 10) ≤ bt.fc.p₀_sp)
    (hBoot_all : ∀ (s : Fin (numLayers d N)) (F : Finset (Tor d L)),
      F.Nonempty → sparseT (3 * (bt.fc.M_sp : ℝ)) F →
      cfgProb (L := L) (N := N) (hd := bt.hd) β q
        (fun ω => F ⊆ blockedEAt hL bt.hd hN s ω) ≤ (β ^ (-(9 : ℝ) / 10)) ^ F.card)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (hT₀ : T₀.Nonempty) (hT₀_card : T₀.card ≤ 2)
    (n : ℕ) (hn : 1 ≤ n)
    (hLA_n : 100 * ((n : ℝ) * (C_A * β) + 1) ≤ (L : ℝ))
    (hreg_nn : 0 ≤ regErr_n)
    (hReg_n : ∀ (x₀ : Fin d → ℤ) (s_l : Fin (numLayers d N)),
      cfgProb (L := L) (N := N) (hd := bt.hd) β q
        (fun ω => ¬ regSliceZ bt.fc.Mstar
          (liftBlocked (L := L) x₀ (blockedAtLayer hL bt.hd hN (softPins d L N ∪ testPins s₀ T₀) s_l ω))
          x₀ ((n : ℝ) * (C_A * β))) ≤ regErr_n)
    (hL_absorb : (L : ℝ) ^ (-(d : ℝ) / 2) / Real.sqrt q ≤
      Real.sqrt (β ^ (-(d : ℝ) / 2) * (n : ℝ) ^ (1 - (d : ℝ) / 2))) :
    let hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
    let U := fun ω => Uext hL bt.hd hN β q s₀ T₀ ω
    let f := fun ω => (mkKilledData hL bt.hd hN hβpos hq0 hq1 s₀ T₀ hT₀ ω).f
    let v := fun ω => ((U ω)ᵀ ^ n) *ᵥ f ω
    let E_val := cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω => dirichletT hL bt.hd hN β q s₀ T₀ ω (v ω))
    let L_val := cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω => ipT (((U ω) ^ (2 * n)) *ᵥ etaT T₀) (f ω))
    let A_n : ℝ := (n : ℝ) * (C_A * β)
    let exit_n : ℝ := (n : ℝ) * ((2 * Nat.floor A_n + 1 : ℕ) : ℝ) ^ d * Real.exp (-bt.c_prop * β)
    let tail_n : ℝ := β ^ (-(d : ℝ) / 2) * (n : ℝ) ^ (1 - (d : ℝ) / 2)
    let errBad : ℝ := exit_n + 11 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) + regErr_n)
    0 ≤ E_val ∧ 0 ≤ L_val ∧
    E_val ≤ 2 * errBad + (Real.sqrt (48 * bt.fc.C_dual) + 2 * bt.fc.C_dual) * Real.sqrt tail_n * Real.sqrt E_val ∧
    L_val ≤ 2 * errBad + (Real.sqrt (48 * bt.fc.C_dual) + 2 * bt.fc.C_dual) * Real.sqrt tail_n * Real.sqrt E_val := by
  let hd := bt.hd
  intro hβpos U f v E_val L_val A_n exit_n tail_n errBad
  let P := softPins d L N ∪ testPins s₀ T₀
  let K := fun ω => Kext hL hd hN β s₀ T₀ ω
  let A₁ : ℝ := C_A * β
  let s_n : ℝ := Real.sqrt ((n : ℝ) * β)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hCA1 : 1 ≤ C_A := bt.hC_prop.trans hCA_prop
  have hA₁_prop : bt.C_prop * β ≤ A₁ := mul_le_mul_of_nonneg_right hCA_prop hβpos.le
  have hA_all : bt.A₀_all ≤ A_n := by
    have h1 : C_A ≤ A₁ := le_mul_of_one_le_right (by linarith) hβ1
    exact hCA_all.trans (h1.trans (le_mul_of_one_le_left (by positivity) hn_ge1))
  have hs_ge1 : 1 ≤ s_n := by
    unfold s_n
    have h1 : (1 : ℝ) ≤ (n : ℝ) * β := one_le_mul_of_one_le_of_one_le hn_ge1 hβ1
    simpa using Real.sqrt_le_sqrt h1
  have hs_leA : s_n ≤ A_n := by
    have hnb : (1 : ℝ) ≤ (n : ℝ) * β := one_le_mul_of_one_le_of_one_le hn_ge1 hβ1
    have hsq : s_n ≤ (n : ℝ) * β := by
      have h1 : s_n ^ 2 ≤ ((n : ℝ) * β) ^ 2 := by
        unfold s_n; rw [Real.sq_sqrt (by positivity)]; nlinarith only [hnb]
      have hsn0 : 0 ≤ s_n := Real.sqrt_nonneg _
      nlinarith only [h1, hsn0, hnb]
    have h2 : (n : ℝ) * β ≤ A_n := by
      dsimp only [A_n]
      calc (n : ℝ) * β = (n : ℝ) * (1 * β) := by ring
        _ ≤ (n : ℝ) * (C_A * β) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCA1 hβpos.le) hn_pos.le
    linarith
  have hp0 : 0 ≤ β ^ (-(9 : ℝ) / 10) := Real.rpow_nonneg hβpos.le _
  have herr_nn : 0 ≤ errBad := by dsimp only [errBad, exit_n]; positivity
  have htail_nn : 0 ≤ tail_n := by dsimp only [tail_n]; positivity
  have hTcard_le2 : (T₀.card : ℝ) ≤ 2 := by exact_mod_cast hT₀_card
  have hU_pow_le_K : ∀ ω k a b, 0 ≤ ((U ω) ^ k) a b ∧ ((U ω) ^ k) a b ≤ ((K ω) ^ k) a b := by
    intro ω k a b
    have hKnn : ∀ m x y, 0 ≤ ((K ω) ^ m) x y := by
      intro m; induction m with
      | zero => intro x y; by_cases h : x = y <;> simp [h]
      | succ m ih =>
        intro x y; rw [pow_succ', Matrix.mul_apply]
        exact Finset.sum_nonneg (fun z _ => mul_nonneg ((Kext_doubly_stoch hL hd hN hβpos s₀ T₀ ω).1 x z) (ih z y))
    rw [show (U ω) ^ k = (1 - q) ^ k • (K ω) ^ k from Uext_pow_eq_smul_Kext_pow hL hd hN β q s₀ T₀ ω k]
    simp only [Matrix.smul_apply, smul_eq_mul]
    have h1q0 : 0 ≤ (1 - q) ^ k := pow_nonneg (by linarith) k
    have h1q1 : (1 - q) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    exact ⟨mul_nonneg h1q0 (hKnn k a b), mul_le_of_le_one_left (hKnn k a b) h1q1⟩
  have hK_pow_col : ∀ ω k b, ∑ a : Tor d L, ((K ω) ^ k) a b = 1 := by
    intro ω k; induction k with
    | zero => intro b; simp [Matrix.one_apply]
    | succ k ih =>
      intro b; simp_rw [pow_succ', Matrix.mul_apply]; rw [Finset.sum_comm]
      calc ∑ z : Tor d L, ∑ a : Tor d L, K ω a z * ((K ω) ^ k) z b
          = ∑ z : Tor d L, (∑ a : Tor d L, K ω a z) * ((K ω) ^ k) z b := by
            apply Finset.sum_congr rfl; intro z _; rw [Finset.sum_mul]
        _ = ∑ z : Tor d L, ((K ω) ^ k) z b := by
            apply Finset.sum_congr rfl; intro z _; rw [(Kext_doubly_stoch hL hd hN hβpos s₀ T₀ ω).2.2 z, one_mul]
        _ = 1 := ih b
  have hv_bd : ∀ ω z, 0 ≤ v ω z ∧ v ω z ≤ 1 := by
    intro ω z
    have htr : ((U ω)ᵀ ^ n) = ((U ω) ^ n)ᵀ := (Matrix.transpose_pow (U ω) n).symm
    dsimp only [v]; rw [htr]; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    constructor
    · exact Finset.sum_nonneg (fun u _ => mul_nonneg (hU_pow_le_K ω n u z).1
        ((mkKilledData hL hd hN hβpos hq0 hq1 s₀ T₀ hT₀ ω).hf_bounds u).1)
    · calc ∑ u : Tor d L, ((U ω) ^ n) u z * f ω u
          ≤ ∑ u : Tor d L, ((K ω) ^ n) u z := by
            apply Finset.sum_le_sum; intro u _
            have hf1 := (mkKilledData hL hd hN hβpos hq0 hq1 s₀ T₀ hT₀ ω).hf_bounds u
            have hUk := hU_pow_le_K ω n u z
            calc ((U ω) ^ n) u z * f ω u ≤ ((U ω) ^ n) u z * 1 := mul_le_mul_of_nonneg_left hf1.2 hUk.1
              _ = ((U ω) ^ n) u z := mul_one _
              _ ≤ ((K ω) ^ n) u z := hUk.2
        _ = 1 := hK_pow_col ω n z
  have hE_nn : 0 ≤ E_val := by
    apply cfgExp_nonneg hβpos hN hq0.le hq1.le; intro ω
    have hco := (mkKilledData hL hd hN hβpos hq0 hq1 s₀ T₀ hT₀ ω).hD_coercive (v ω)
    have hip_nn : 0 ≤ ipT (v ω) (v ω) := Finset.sum_nonneg (fun z _ => mul_self_nonneg (v ω z))
    nlinarith only [hco, hip_nn, hq0]
  have hL_nn : 0 ≤ L_val := by
    apply cfgExp_nonneg hβpos hN hq0.le hq1.le; intro ω
    unfold ipT; apply Finset.sum_nonneg; intro z _
    apply mul_nonneg
    · simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg (fun u _ => mul_nonneg (hU_pow_le_K ω (2 * n) z u).1
        (by unfold etaT; split_ifs <;> norm_num))
    · exact ((mkKilledData hL hd hN hβpos hq0 hq1 s₀ T₀ hT₀ ω).hf_bounds z).1
  have hnorm_v_le : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => normSqT (v ω)) ≤ E_val / q := by
    rw [le_div_iff₀ hq0, mul_comm, ← cfgExp_const_mul]
    apply cfgExp_mono hβpos hN hq0.le hq1.le; intro ω
    have hsq : normSqT (v ω) = ipT (v ω) (v ω) := by unfold normSqT ipT; simp_rw [sq]
    rw [hsq]; exact (mkKilledData hL hd hN hβpos hq0 hq1 s₀ T₀ hT₀ ω).hD_coercive (v ω)
  have hE_le_Kt : E_val ≤ cfgExp (L := L) (N := N) (hd := hd) β q
      (fun ω => ipT (((K ω)ᵀ ^ n) *ᵥ etaT T₀) (v ω)) := by
    apply cfgExp_mono hβpos hN hq0.le hq1.le; intro ω
    rw [dirichletT_eq_ip_sub_transpose]
    have hdiff : v ω - (U ω)ᵀ *ᵥ v ω = ((U ω)ᵀ ^ n) *ᵥ (f ω - (U ω)ᵀ *ᵥ f ω) := by
      dsimp only [v]
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, matrix_mul_pow_comm]
    rw [hdiff, ipT_comm]
    have hrho_le : ∀ u, (f ω - (U ω)ᵀ *ᵥ f ω) u ≤ etaT T₀ u := by
      intro u
      have hUt_nn : 0 ≤ ((U ω)ᵀ *ᵥ f ω) u := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        exact Finset.sum_nonneg (fun w _ => mul_nonneg (by simpa [pow_one] using (hU_pow_le_K ω 1 w u).1)
          ((mkKilledData hL hd hN hβpos hq0 hq1 s₀ T₀ hT₀ ω).hf_bounds w).1)
      by_cases hu : u ∈ T₀
      · simp only [Pi.sub_apply, etaT, hu, ite_true]
        have hf1 := (mkKilledData hL hd hN hβpos hq0 hq1 s₀ T₀ hT₀ ω).hf_on_T u hu
        change f ω u = 1 at hf1; linarith
      · simp only [Pi.sub_apply, etaT, hu, ite_false]
        have hfo := (mkKilledData hL hd hN hβpos hq0 hq1 s₀ T₀ hT₀ ω).hf_off_T u hu
        change f ω u = ((U ω)ᵀ *ᵥ f ω) u at hfo; linarith
    unfold ipT; apply Finset.sum_le_sum; intro z _
    apply mul_le_mul_of_nonneg_right _ (hv_bd ω z).1
    rw [← Matrix.transpose_pow, ← Matrix.transpose_pow]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    apply Finset.sum_le_sum; intro u _
    have hUk := hU_pow_le_K ω n u z
    have heta_nn : 0 ≤ etaT T₀ u := by unfold etaT; split_ifs <;> norm_num
    calc ((U ω) ^ n) u z * (f ω - (U ω)ᵀ *ᵥ f ω) u
        ≤ ((U ω) ^ n) u z * etaT T₀ u := mul_le_mul_of_nonneg_left (hrho_le u) hUk.1
      _ ≤ ((K ω) ^ n) u z * etaT T₀ u := mul_le_mul_of_nonneg_right hUk.2 heta_nn
  have hL_le_K : L_val ≤ cfgExp (L := L) (N := N) (hd := hd) β q
      (fun ω => ipT (((K ω) ^ n) *ᵥ etaT T₀) (v ω)) := by
    apply cfgExp_mono hβpos hN hq0.le hq1.le; intro ω
    rw [ipT_pow_split (U ω) (etaT T₀) (f ω) n]
    unfold ipT; apply Finset.sum_le_sum; intro z _
    apply mul_le_mul_of_nonneg_right _ (hv_bd ω z).1
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_le_sum; intro u _
    have heta_nn : 0 ≤ etaT T₀ u := by unfold etaT; split_ifs <;> norm_num
    exact mul_le_mul_of_nonneg_right (hU_pow_le_K ω n z u).2 heta_nn
  obtain ⟨k6, hk6⟩ := hN6
  set M3 : ℕ := N / 3
  have hM3_pos : 0 < M3 := by omega
  have hM3_posR : (0 : ℝ) < (M3 : ℝ) := Nat.cast_pos.mpr hM3_pos
  have hM3_cast : (M3 : ℝ) = (N : ℝ) / 3 := by
    have h3 : 3 * M3 = N := by omega
    have hcast : 3 * (M3 : ℝ) = (N : ℝ) := by exact_mod_cast h3
    linarith
  have havg_bound : ∀ bwd : Bool,
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        ipT ((if bwd then (K ω)ᵀ ^ n else (K ω) ^ n) *ᵥ etaT T₀) (v ω)) ≤
      2 * errBad + (Real.sqrt (48 * bt.fc.C_dual) + 2 * bt.fc.C_dual) * Real.sqrt tail_n * Real.sqrt E_val := by
    intro bwd
    let target := cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
      ipT ((if bwd then (K ω)ᵀ ^ n else (K ω) ^ n) *ᵥ etaT T₀) (v ω))
    let E_raw : Fin M3 → ℝ := fun u =>
      let r_sh := M3 + u.val
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        if bwd then
          if JumpFreeRound hL hd hN P ω (cycLayer s₀ (2 * d * r_sh)) then
            dirAll (blockedAtLayer hL hd hN P (cycLayer s₀ (2 * d * r_sh)) ω)
              (extSegMat hL hd hN β P ω s₀ (2 * d * r_sh) *ᵥ v ω)
          else 0
        else
          if JumpFreeRound hL hd hN P ω (cycLayer s₀ (2 * d * (N - 1 - r_sh))) then
            dirAll (blockedAtLayer hL hd hN P (cycLayer s₀ (2 * d * (N - 1 - r_sh))) ω)
              ((extSegMat hL hd hN β P ω (cycLayer s₀ (2 * d * (N - r_sh))) (2 * d * r_sh))ᵀ *ᵥ v ω)
          else 0)
    have hEraw_nn : ∀ u : Fin M3, 0 ≤ E_raw u := fun u =>
      cfgExp_nonneg hβpos hN hq0.le hq1.le (fun ω => by
        cases bwd
        · simp only [Bool.false_eq_true, ite_false]; split_ifs <;> [exact dirAll_nonneg _ _; exact le_rfl]
        · simp only [ite_true]; split_ifs <;> [exact dirAll_nonneg _ _; exact le_rfl])
    have hslice : ∀ u : Fin M3,
        target ≤ (T₀.card : ℝ) * errBad +
          Real.sqrt ((T₀.card : ℝ) ^ 2 * bt.fc.C_dual * s_n ^ ((2 : ℝ) - (d : ℝ)) * E_raw u) +
          bt.fc.C_dual * (T₀.card : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt (E_val / q) := by
      intro u
      let r_sh := M3 + u.val
      let R_lg := n * N - r_sh
      have hr_sh_lt : r_sh < N := by omega
      have hR_ge : n * M3 ≤ R_lg := by
        have h1 : r_sh < 2 * M3 := by omega
        have h3 : 3 * M3 = N := by omega
        have h4 : 3 * (n * M3) = n * N := by rw [← h3]; ring
        have h5 : M3 ≤ n * M3 := Nat.le_mul_of_pos_left M3 (by omega)
        dsimp only [R_lg]; omega
      have hR_ge2 : 2 ≤ R_lg := by
        have : M3 ≤ n * M3 := Nat.le_mul_of_pos_left M3 (by omega)
        omega
      have hR_le : R_lg ≤ n * N := Nat.sub_le _ _
      have hScale : ((R_lg : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) ≤
          (3 : ℝ) ^ ((d : ℝ) / 2) * s_n ^ (-(d : ℝ)) := by
        have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
        have hR_cast : (n : ℝ) * ((N : ℝ) / 3) ≤ (R_lg : ℝ) := by
          rw [← hM3_cast]; exact_mod_cast hR_ge
        have hratio : (n : ℝ) * β / 3 ≤ (R_lg : ℝ) * β / (N : ℝ) := by
          rw [div_le_div_iff₀ (by norm_num) hNpos]; linarith only [mul_le_mul_of_nonneg_right hR_cast hβpos.le]
        have hR_pos : (0 : ℝ) < (R_lg : ℝ) := Nat.cast_pos.mpr (by omega)
        have hneg : -(d : ℝ) / 2 < 0 := by have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd; linarith
        have h1 : ((R_lg : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) ≤
            ((n : ℝ) * β / 3) ^ (-(d : ℝ) / 2) :=
          (Real.rpow_le_rpow_iff_of_neg (div_pos (mul_pos hR_pos hβpos) hNpos)
            (div_pos (mul_pos hn_pos hβpos) (by norm_num)) hneg).mpr hratio
        have h2 : ((n : ℝ) * β / 3) ^ (-(d : ℝ) / 2) =
            (3 : ℝ) ^ ((d : ℝ) / 2) * s_n ^ (-(d : ℝ)) := by
          unfold s_n
          rw [Real.div_rpow (mul_nonneg hn_pos.le hβpos.le) (by norm_num : (0 : ℝ) ≤ 3), neg_div,
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), div_inv_eq_mul, mul_comm,
            Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_nonneg hn_pos.le hβpos.le)]
          congr 2; ring
        linarith
      cases bwd with
      | false =>
        let s_mid := cycLayer s₀ (2 * d * R_lg)
        let s_blk := cycLayer s₀ (2 * d * (N - 1 - r_sh))
        have hs_mid_eq : s_mid = cycLayer s₀ (2 * d * (N - r_sh)) := by
          dsimp only [s_mid]
          have hsplit : 2 * d * R_lg = (n - 1) * numLayers d N + 2 * d * (N - r_sh) := by
            unfold numLayers
            have : R_lg = (n - 1) * N + (N - r_sh) := by
              have : n * N = (n - 1) * N + N := by
                cases n with
                | zero => omega
                | succ m => simp [Nat.add_mul]
              omega
            rw [this]; ring
          rw [hsplit, ← cycLayer_add_val, cycLayer_mul_numLayers]
        let Y_raw : SwCfg d L N hd → Tor d L → ℝ := fun ω =>
          (extSegMat hL hd hN β P ω s_mid (2 * d * r_sh))ᵀ *ᵥ v ω
        have hY_bd : ∀ ω z, |Y_raw ω z| ≤ 1 := by
          intro ω z; simp only [Y_raw, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
          calc |∑ w : Tor d L, extSegMat hL hd hN β P ω s_mid (2 * d * r_sh) w z * v ω w|
              ≤ ∑ w : Tor d L, |extSegMat hL hd hN β P ω s_mid (2 * d * r_sh) w z * v ω w| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ w : Tor d L, extSegMat hL hd hN β P ω s_mid (2 * d * r_sh) w z := by
                apply Finset.sum_le_sum; intro w _
                have hds := (extSegMat_doubly_stoch hL hd hN hβpos P ω s_mid (2 * d * r_sh)).1 w z
                rw [abs_mul, abs_of_nonneg hds, abs_of_nonneg (hv_bd ω w).1]
                exact mul_le_of_le_one_right hds (hv_bd ω w).2
            _ = 1 := (extSegMat_doubly_stoch hL hd hN hβpos P ω s_mid (2 * d * r_sh)).2.2 z
        have hY_norm : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => normSqT (Y_raw ω)) ≤ E_val / q :=
          (cfgExp_mono hβpos hN hq0.le hq1.le
            (fun ω => extSegMat_transpose_normSq_le hL hd hN hβpos P ω s_mid (2 * d * r_sh) (v ω))).trans hnorm_v_le
        have hBlkEq : ∀ ω, JumpFreeRound hL hd hN P ω s_blk →
            blockedAtLayer hL hd hN P s_blk ω = blockedAtLayer hL hd hN P s_mid ω := by
          intro ω hjf
          have hstep := blockedAtLayer_const_of_jumpFreeRound hL hd hN s₀ T₀ ω s_blk hjf (2 * d) le_rfl
          have hcyc : cycLayer s_blk (2 * d) = s_mid := by
            rw [hs_mid_eq]; dsimp only [s_blk]; rw [cycLayer_add_val]; congr 1
            have : N - 1 - r_sh + 1 = N - r_sh := by omega
            calc 2 * d * (N - 1 - r_sh) + 2 * d = 2 * d * (N - 1 - r_sh + 1) := by ring
              _ = 2 * d * (N - r_sh) := by rw [this]
          rw [hcyc] at hstep; exact hstep.symm
        have hpair := cfgExp_slice_pairing_improved bt hL hN hβpos hq0.le hq1.le hN_big hA_all
          hs_ge1 hs_leA hLA_n hp0 hp_le hBoot_all s₀ T₀ T₀ false s₀ s_blk hR_ge2 hScale hBlkEq
          (fun ω z hz => testPin_not_mem_blockedAtLayer hL hd hN s₀ T₀ ω hz)
          hReg_n
          (exitBound := exit_n)
          (fun x₀ => by simpa [A_n, A₁, exit_n] using (bt.hExitMulti hL hN hβ1 hq0.le hq1.le P x₀ hA₁_prop s₀ n hR_le).1)
          Y_raw hY_bd
        simp only [Bool.false_eq_true, ite_false] at hpair
        have htarget_eq : target = cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
            ipT (extSegMat hL hd hN β P ω s₀ (2 * d * R_lg) *ᵥ etaT T₀) (Y_raw ω)) := by
          dsimp only [target, Y_raw, K]; simp only [Bool.false_eq_true, ite_false]
          unfold cfgExp; apply Finset.sum_congr rfl; intro ω _; congr 1
          dsimp only
          rw [Kext_pow_eq_extSegMat]
          have hseg : extSegMat hL hd hN β P ω s₀ (2 * d * (n * N)) =
              extSegMat hL hd hN β P ω s_mid (2 * d * r_sh) *
                extSegMat hL hd hN β P ω s₀ (2 * d * R_lg) := by
            rw [extSegMat_add]; congr 1
            have : R_lg + r_sh = n * N := by omega
            calc 2 * d * (n * N) = 2 * d * (R_lg + r_sh) := by rw [this]
              _ = 2 * d * R_lg + 2 * d * r_sh := by ring
          rw [hseg, ipT_mul_mulVec_l]
        have hE_eq : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
            if JumpFreeRound hL hd hN P ω s_blk then
              dirAll (blockedAtLayer hL hd hN P s_blk ω) (Y_raw ω)
            else 0) = E_raw u := by
          dsimp only [E_raw, Y_raw, s_blk, r_sh]; rw [hs_mid_eq]; simp only [Bool.false_eq_true, ite_false]; rfl
        rw [htarget_eq]; rw [hE_eq] at hpair
        have hterm3 : bt.fc.C_dual * (T₀.card : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) *
            Real.sqrt (cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => normSqT (Y_raw ω))) ≤
            bt.fc.C_dual * (T₀.card : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt (E_val / q) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hY_norm)
            (mul_nonneg (mul_nonneg bt.fc.hC_dual.le (Nat.cast_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg L) _))
        linarith only [hpair, hterm3]
      | true =>
        let s_mid := cycLayer s₀ (2 * d * r_sh)
        let Y_raw : SwCfg d L N hd → Tor d L → ℝ := fun ω =>
          extSegMat hL hd hN β P ω s₀ (2 * d * r_sh) *ᵥ v ω
        have hY_bd : ∀ ω z, |Y_raw ω z| ≤ 1 := by
          intro ω z; simp only [Y_raw, Matrix.mulVec, dotProduct]
          calc |∑ w : Tor d L, extSegMat hL hd hN β P ω s₀ (2 * d * r_sh) z w * v ω w|
              ≤ ∑ w : Tor d L, |extSegMat hL hd hN β P ω s₀ (2 * d * r_sh) z w * v ω w| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ w : Tor d L, extSegMat hL hd hN β P ω s₀ (2 * d * r_sh) z w := by
                apply Finset.sum_le_sum; intro w _
                have hds := (extSegMat_doubly_stoch hL hd hN hβpos P ω s₀ (2 * d * r_sh)).1 z w
                rw [abs_mul, abs_of_nonneg hds, abs_of_nonneg (hv_bd ω w).1]
                exact mul_le_of_le_one_right hds (hv_bd ω w).2
            _ = 1 := (extSegMat_doubly_stoch hL hd hN hβpos P ω s₀ (2 * d * r_sh)).2.1 z
        have hY_norm : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => normSqT (Y_raw ω)) ≤ E_val / q :=
          (cfgExp_mono hβpos hN hq0.le hq1.le
            (fun ω => extSegMat_normSq_le hL hd hN hβpos P ω s₀ (2 * d * r_sh) (v ω))).trans hnorm_v_le
        have hcyc_end : cycLayer s_mid (2 * d * R_lg) = s₀ := by
          dsimp only [s_mid]; rw [cycLayer_add_val]
          have hsum : 2 * d * r_sh + 2 * d * R_lg = n * numLayers d N := by
            unfold numLayers
            have : r_sh + R_lg = n * N := by omega
            calc 2 * d * r_sh + 2 * d * R_lg = 2 * d * (r_sh + R_lg) := by ring
              _ = 2 * d * (n * N) := by rw [this]
              _ = n * (2 * d * N) := by ring
          rw [hsum, cycLayer_mul_numLayers]
        have hpair := cfgExp_slice_pairing_improved bt hL hN hβpos hq0.le hq1.le hN_big hA_all
          hs_ge1 hs_leA hLA_n hp0 hp_le hBoot_all s₀ T₀ T₀ true s_mid s_mid hR_ge2 hScale
          (fun _ _ => rfl)
          (fun ω z hz => by simp only [ite_true, hcyc_end]; exact testPin_not_mem_blockedAtLayer hL hd hN s₀ T₀ ω hz)
          hReg_n
          (exitBound := exit_n)
          (fun x₀ => by simpa [A_n, A₁, exit_n] using (bt.hExitMulti hL hN hβ1 hq0.le hq1.le P x₀ hA₁_prop s_mid n hR_le).2)
          Y_raw hY_bd
        simp only [ite_true] at hpair
        have htarget_eq : target = cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
            ipT ((extSegMat hL hd hN β P ω s_mid (2 * d * R_lg))ᵀ *ᵥ etaT T₀) (Y_raw ω)) := by
          dsimp only [target, Y_raw, K]; simp only [ite_true]
          unfold cfgExp; apply Finset.sum_congr rfl; intro ω _; congr 1
          dsimp only
          rw [Kext_transpose_pow_eq]
          have hseg : extSegMat hL hd hN β P ω s₀ (2 * d * (n * N)) =
              extSegMat hL hd hN β P ω s_mid (2 * d * R_lg) *
                extSegMat hL hd hN β P ω s₀ (2 * d * r_sh) := by
            rw [extSegMat_add]; congr 1
            have : r_sh + R_lg = n * N := by omega
            calc 2 * d * (n * N) = 2 * d * (r_sh + R_lg) := by rw [this]
              _ = 2 * d * r_sh + 2 * d * R_lg := by ring
          rw [hseg, Matrix.transpose_mul, ipT_mul_mulVec_l, Matrix.transpose_transpose]
        have hE_eq : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
            if JumpFreeRound hL hd hN P ω s_mid then
              dirAll (blockedAtLayer hL hd hN P s_mid ω) (Y_raw ω)
            else 0) = E_raw u := by
          dsimp only [E_raw, Y_raw, s_mid, r_sh]; simp only [ite_true]
        rw [htarget_eq]; rw [hE_eq] at hpair
        have hterm3 : bt.fc.C_dual * (T₀.card : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) *
            Real.sqrt (cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => normSqT (Y_raw ω))) ≤
            bt.fc.C_dual * (T₀.card : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt (E_val / q) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hY_norm)
            (mul_nonneg (mul_nonneg bt.fc.hC_dual.le (Nat.cast_nonneg _)) (Real.rpow_nonneg (Nat.cast_nonneg L) _))
        linarith only [hpair, hterm3]
    have hsum_E : (β / (N : ℝ)) * ∑ u : Fin M3, E_raw u ≤ 4 * E_val := by
      let emb : Fin M3 → Fin N := fun u => ⟨M3 + u.val, by omega⟩
      have hemb_inj : Function.Injective emb := fun a b h => by
        have := congrArg Fin.val h; dsimp only [emb] at this; exact Fin.ext (by omega)
      have hpt : ∀ ω : SwCfg d L N hd,
          (β / (N : ℝ)) * ∑ u : Fin M3,
            (if bwd then
              if JumpFreeRound hL hd hN P ω (cycLayer s₀ (2 * d * (M3 + u.val))) then
                dirAll (blockedAtLayer hL hd hN P (cycLayer s₀ (2 * d * (M3 + u.val))) ω)
                  (extSegMat hL hd hN β P ω s₀ (2 * d * (M3 + u.val)) *ᵥ v ω)
              else 0
            else
              if JumpFreeRound hL hd hN P ω (cycLayer s₀ (2 * d * (N - 1 - (M3 + u.val)))) then
                dirAll (blockedAtLayer hL hd hN P (cycLayer s₀ (2 * d * (N - 1 - (M3 + u.val)))) ω)
                  ((extSegMat hL hd hN β P ω (cycLayer s₀ (2 * d * (N - (M3 + u.val)))) (2 * d * (M3 + u.val)))ᵀ *ᵥ v ω)
              else 0) ≤ 4 * dirichletT hL hd hN β q s₀ T₀ ω (v ω) := by
        intro ω
        cases bwd with
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          refine le_trans ?_ (sum_jumpFree_dirAll_bwd_le_dirichletT hL hd hN hβpos hq0.le hq1.le hN_big s₀ T₀ ω (v ω))
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact sum_comp_le_univ emb hemb_inj (fun r : Fin N =>
            if JumpFreeRound hL hd hN P ω (cycLayer s₀ (2 * d * (N - 1 - r.val))) then
              dirAll (blockedAtLayer hL hd hN P (cycLayer s₀ (2 * d * (N - 1 - r.val))) ω)
                ((extSegMat hL hd hN β P ω (cycLayer s₀ (2 * d * (N - r.val))) (2 * d * r.val))ᵀ *ᵥ v ω)
            else 0) (fun r => by split_ifs <;> [exact dirAll_nonneg _ _; exact le_rfl])
        | true =>
          simp only [ite_true]
          refine le_trans ?_ (sum_jumpFree_dirAll_fwd_le_dirichletT hL hd hN hβpos hq0.le hq1.le hN_big s₀ T₀ ω (v ω))
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact sum_comp_le_univ emb hemb_inj (fun r : Fin N =>
            if JumpFreeRound hL hd hN P ω (cycLayer s₀ (2 * d * r.val)) then
              dirAll (blockedAtLayer hL hd hN P (cycLayer s₀ (2 * d * r.val)) ω)
                (extSegMat hL hd hN β P ω s₀ (2 * d * r.val) *ᵥ v ω)
            else 0) (fun r => by split_ifs <;> [exact dirAll_nonneg _ _; exact le_rfl])
      have hExp := cfgExp_mono hβpos hN hq0.le hq1.le hpt
      rw [cfgExp_const_mul, cfgExp_const_mul, cfgExp_sum_fin] at hExp
      exact hExp
    have havg_E : (∑ u : Fin M3, E_raw u) / (M3 : ℝ) ≤ 12 * E_val / β := by
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      rw [hM3_cast, div_div_eq_mul_div, div_le_div_iff₀ hNpos hβpos]
      have hmul := (mul_le_mul_iff_right₀ hNpos).mpr hsum_E
      have h1 : (β / (N : ℝ)) * (∑ u : Fin M3, E_raw u) * (N : ℝ) = β * ∑ u : Fin M3, E_raw u := by
        field_simp
      nlinarith only [hmul, h1]
    let a_c : ℝ := (T₀.card : ℝ) ^ 2 * bt.fc.C_dual * s_n ^ ((2 : ℝ) - (d : ℝ))
    have ha_nn : 0 ≤ a_c := by
      have := bt.fc.hC_dual; dsimp only [a_c]; exact mul_nonneg (mul_nonneg (sq_nonneg _) this.le)
        (Real.rpow_nonneg (by linarith only [hs_ge1]) _)
    have havg_sqrt : (∑ u : Fin M3, Real.sqrt (a_c * E_raw u)) / (M3 : ℝ) ≤
        Real.sqrt (48 * bt.fc.C_dual) * Real.sqrt tail_n * Real.sqrt E_val := by
      have hcs : (∑ u : Fin M3, (1 : ℝ) * Real.sqrt (a_c * E_raw u)) ^ 2 ≤
          (∑ _u : Fin M3, (1 : ℝ) ^ 2) * ∑ u : Fin M3, (Real.sqrt (a_c * E_raw u)) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hcs
      have hsq_eq : ∑ u : Fin M3, (Real.sqrt (a_c * E_raw u)) ^ 2 = a_c * ∑ u : Fin M3, E_raw u := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _
        exact Real.sq_sqrt (mul_nonneg ha_nn (hEraw_nn u))
      rw [hsq_eq] at hcs
      have hdiv_sq : ((∑ u : Fin M3, Real.sqrt (a_c * E_raw u)) / (M3 : ℝ)) ^ 2 ≤
          a_c * ((∑ u : Fin M3, E_raw u) / (M3 : ℝ)) := by
        rw [div_pow, div_le_iff₀ (sq_pos_of_pos hM3_posR)]
        have h1 : a_c * ((∑ u : Fin M3, E_raw u) / (M3 : ℝ)) * (M3 : ℝ) ^ 2 =
            (M3 : ℝ) * (a_c * ∑ u : Fin M3, E_raw u) := by field_simp
        linarith only [hcs, h1]
      have hsn_div : s_n ^ ((2 : ℝ) - (d : ℝ)) / β = tail_n := by
        dsimp only [s_n, tail_n]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_nonneg hn_pos.le hβpos.le),
          Real.mul_rpow hn_pos.le hβpos.le,
          show (1 / 2 : ℝ) * (2 - (d : ℝ)) = 1 - (d : ℝ) / 2 by ring,
          mul_div_assoc, div_eq_mul_inv (β ^ _), ← Real.rpow_neg_one β,
          ← Real.rpow_add hβpos, mul_comm]
        congr 2; ring
      have hprod_le : a_c * ((∑ u : Fin M3, E_raw u) / (M3 : ℝ)) ≤
          (Real.sqrt (48 * bt.fc.C_dual) * Real.sqrt tail_n * Real.sqrt E_val) ^ 2 := by
        have h1 : a_c * ((∑ u : Fin M3, E_raw u) / (M3 : ℝ)) ≤ a_c * (12 * E_val / β) :=
          mul_le_mul_of_nonneg_left havg_E ha_nn
        have hcard_sq : (T₀.card : ℝ) ^ 2 ≤ 4 := by
          nlinarith only [hTcard_le2, Nat.cast_nonneg (α := ℝ) T₀.card]
        have h2 : a_c * (12 * E_val / β) = 12 * (T₀.card : ℝ) ^ 2 * bt.fc.C_dual * tail_n * E_val := by
          dsimp only [a_c]; rw [← hsn_div]; ring
        have h3 : (Real.sqrt (48 * bt.fc.C_dual) * Real.sqrt tail_n * Real.sqrt E_val) ^ 2 =
            48 * bt.fc.C_dual * tail_n * E_val := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by have := bt.fc.hC_dual; positivity),
            Real.sq_sqrt htail_nn, Real.sq_sqrt hE_nn]
        rw [h3]
        have h4 : 12 * (T₀.card : ℝ) ^ 2 * bt.fc.C_dual * tail_n * E_val ≤
            48 * bt.fc.C_dual * tail_n * E_val := by
          have hnn : 0 ≤ bt.fc.C_dual * tail_n * E_val :=
            mul_nonneg (mul_nonneg bt.fc.hC_dual.le htail_nn) hE_nn
          nlinarith only [hcard_sq, hnn]
        linarith only [h1, h2, h4]
      have hLHS_nn : 0 ≤ (∑ u : Fin M3, Real.sqrt (a_c * E_raw u)) / (M3 : ℝ) :=
        div_nonneg (Finset.sum_nonneg (fun u _ => Real.sqrt_nonneg _)) hM3_posR.le
      have hRHS_nn : 0 ≤ Real.sqrt (48 * bt.fc.C_dual) * Real.sqrt tail_n * Real.sqrt E_val := by positivity
      have hsq_le := hdiv_sq.trans hprod_le
      nlinarith only [hsq_le, hLHS_nn, hRHS_nn]
    have hsum_slice := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M3))) (fun u _ => hslice u)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum_slice
    have hdiv := div_le_div_of_nonneg_right hsum_slice hM3_posR.le
    have hdiv_lhs : (M3 : ℝ) * target / (M3 : ℝ) = target := mul_div_cancel_left₀ target hM3_posR.ne'
    have hdiv_rhs : ((M3 : ℝ) * ((T₀.card : ℝ) * errBad) +
        ∑ u : Fin M3, Real.sqrt (a_c * E_raw u) +
        (M3 : ℝ) * (bt.fc.C_dual * (T₀.card : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt (E_val / q))) /
        (M3 : ℝ) =
        (T₀.card : ℝ) * errBad + (∑ u : Fin M3, Real.sqrt (a_c * E_raw u)) / (M3 : ℝ) +
        bt.fc.C_dual * (T₀.card : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt (E_val / q) := by
      have hne := hM3_posR.ne'; field_simp
    rw [hdiv_lhs, hdiv_rhs] at hdiv
    have hT_err : (T₀.card : ℝ) * errBad ≤ 2 * errBad := mul_le_mul_of_nonneg_right hTcard_le2 herr_nn
    have hL_term : bt.fc.C_dual * (T₀.card : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt (E_val / q) ≤
        2 * bt.fc.C_dual * Real.sqrt tail_n * Real.sqrt E_val := by
      rw [Real.sqrt_div hE_nn]
      calc bt.fc.C_dual * (T₀.card : ℝ) * (L : ℝ) ^ (-(d : ℝ) / 2) * (Real.sqrt E_val / Real.sqrt q)
          = (bt.fc.C_dual * (T₀.card : ℝ)) * ((L : ℝ) ^ (-(d : ℝ) / 2) / Real.sqrt q) * Real.sqrt E_val := by ring
        _ ≤ (bt.fc.C_dual * 2) * Real.sqrt tail_n * Real.sqrt E_val := by
            apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hTcard_le2 bt.fc.hC_dual.le)
              hL_absorb (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg L) _) (Real.sqrt_nonneg _))
              (mul_nonneg bt.fc.hC_dual.le (by norm_num))
        _ = 2 * bt.fc.C_dual * Real.sqrt tail_n * Real.sqrt E_val := by ring
    linarith only [hdiv, hT_err, havg_sqrt, hL_term]
  refine ⟨hE_nn, hL_nn, ?_, ?_⟩
  · exact hE_le_Kt.trans (by simpa using havg_bound true)
  · exact hL_le_K.trans (by simpa using havg_bound false)

/-- Closed-form AM-GM elimination of `√E_val` from `two_sided_delayed_tail_ineqs`. -/
lemma delayed_tail_elim {E L a b : ℝ} (hE : 0 ≤ E) (h1 : E ≤ a + b * Real.sqrt E)
    (h2 : L ≤ a + b * Real.sqrt E) :
    L ≤ 2 * a + b ^ 2 := by
  have hsq : Real.sqrt E ^ 2 = E := Real.sq_sqrt hE
  have ham : b * Real.sqrt E ≤ (1 / 2 : ℝ) * E + (1 / 2 : ℝ) * b ^ 2 := by
    nlinarith [sq_nonneg (Real.sqrt E - b), hsq]
  linarith

/-! ## Section 2: Upper-Bound-Only `m`-Step First-Hit Decomposition -/

/-- Upper-bound-only `m`-step first-hit inequality (zero overcount term, zero `m^2 * q` term!):
`cfgProb (nextPinV (s₀, x) = (s₀, y)) ≤ (∑_{j=1}^m cfgExp ((K ω)^j y x)) + cfgExp (ipT (U^m *ᵥ etaT T₀) f)`. -/
theorem cfgProb_nextPin_le_sum_Kext_add_tail {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (hT₀ : T₀.Nonempty)
    {x y : Tor d L} (hx : x ∈ T₀) (hy : y ∈ T₀) (m : ℕ) :
    let P := softPins d L N ∪ testPins s₀ T₀
    let K := fun ω => Kext hL hd hN β s₀ T₀ ω
    let U := fun ω => Uext hL hd hN β q s₀ T₀ ω
    let f := fun ω => (mkKilledData hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω).f
    cfgProb (L := L) (N := N) (hd := hd) β q
      (fun ω => nextPinV hL hd hN P ω (Sum.inl (s₀, x)) = Sum.inl (s₀, y)) ≤
    (∑ j ∈ Finset.Icc 1 m, cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => ((K ω) ^ j) y x)) +
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => ipT (((U ω) ^ m) *ᵥ etaT T₀) (f ω)) := by
  intro P K U f
  rw [cfgProb_nextPin_eq_cfgExp_ip_Ufy hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ hx hy]
  have hpt : ∀ ω : SwCfg d L N hd,
      ipT (U ω *ᵥ etaT ({x} : Finset (Tor d L))) (hitVec hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ y ω) ≤
      (∑ j ∈ Finset.Icc 1 m, ((K ω) ^ j) y x) + ipT (((U ω) ^ m) *ᵥ etaT T₀) (f ω) := by
    intro ω
    let kd := mkKilledData hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω
    let fy := hitVec hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ y ω
    have hKds := Kext_doubly_stoch hL hd hN hβ s₀ T₀ ω
    have hK_pow_nn : ∀ k a b, 0 ≤ ((K ω) ^ k) a b := by
      intro k; induction k with
      | zero => intro a b; by_cases h : a = b <;> simp [h]
      | succ k ih =>
        intro a b; rw [pow_succ', Matrix.mul_apply]
        exact Finset.sum_nonneg (fun z _ => mul_nonneg (hKds.1 a z) (ih z b))
    have hU_nn : ∀ a b, 0 ≤ U ω a b := fun a b => by
      unfold U Uext; simp only [Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg (by linarith) (hKds.1 a b)
    have hU_pow_le_K : ∀ k a b, 0 ≤ ((U ω) ^ k) a b ∧ ((U ω) ^ k) a b ≤ ((K ω) ^ k) a b := by
      intro k a b
      rw [show (U ω) ^ k = (1 - q) ^ k • (K ω) ^ k from Uext_pow_eq_smul_Kext_pow hL hd hN β q s₀ T₀ ω k]
      simp only [Matrix.smul_apply, smul_eq_mul]
      have h1q : 0 ≤ (1 - q) ^ k := pow_nonneg (by linarith) k
      have h1q1 : (1 - q) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      exact ⟨mul_nonneg h1q (hK_pow_nn k a b), mul_le_of_le_one_left (hK_pow_nn k a b) h1q1⟩
    have hApow_le : ∀ (k : ℕ) (v : Tor d L → ℝ), (∀ z, 0 ≤ v z) →
        ∀ z, 0 ≤ ((kd.A ^ k) *ᵥ v) z ∧ ((kd.A ^ k) *ᵥ v) z ≤ (((U ω)ᵀ ^ k) *ᵥ v) z := by
      intro k v hv
      induction k with
      | zero => intro z; simp [hv z]
      | succ k ih =>
        intro z
        rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ', ← Matrix.mulVec_mulVec]
        simp only [Matrix.mulVec, dotProduct]
        refine ⟨Finset.sum_nonneg (fun u _ => mul_nonneg (killedA_bounds hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω z u).1 (ih u).1),
          Finset.sum_le_sum (fun u _ => mul_le_mul (killedA_bounds hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω z u).2
            (ih u).2 (ih u).1 (hU_nn u z))⟩
    have hiter : ∀ k : ℕ, fy = (∑ r ∈ Finset.range k, (kd.A ^ r) *ᵥ etaT ({y} : Finset (Tor d L))) +
        (kd.A ^ k) *ᵥ fy := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, add_assoc]
        conv_lhs => rw [ih]
        congr 1
        conv_lhs => rw [show fy = etaT ({y} : Finset (Tor d L)) + kd.A *ᵥ fy from
          hitVec_eq_eta_add hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ hy ω]
        rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ]
    have hip_split : ipT (U ω *ᵥ etaT ({x} : Finset (Tor d L))) fy =
        (∑ j ∈ Finset.Icc 1 m, ipT (U ω *ᵥ etaT ({x} : Finset (Tor d L)))
          ((kd.A ^ (j - 1)) *ᵥ etaT ({y} : Finset (Tor d L)))) +
        ipT (U ω *ᵥ etaT ({x} : Finset (Tor d L))) ((kd.A ^ m) *ᵥ fy) := by
      conv_lhs => rw [hiter m]
      unfold ipT; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      congr 1
      have hsum_v : ∀ z, (∑ r ∈ Finset.range m, (kd.A ^ r) *ᵥ etaT ({y} : Finset (Tor d L))) z =
          ∑ r ∈ Finset.range m, ((kd.A ^ r) *ᵥ etaT ({y} : Finset (Tor d L))) z := fun z =>
        Finset.sum_apply z _ _
      simp_rw [hsum_v, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_nbij' (fun r => r + 1) (fun j => j - 1) ?_ ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_range] at hr; rw [Finset.mem_Icc]; omega
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      · intro r _; omega
      · intro j hj; rw [Finset.mem_Icc] at hj; omega
      · intro r _; rfl
    rw [hip_split]
    apply sum_mono_pair
    · apply Finset.sum_le_sum; intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have h1 : ipT (U ω *ᵥ etaT ({x} : Finset (Tor d L))) ((kd.A ^ (j - 1)) *ᵥ etaT ({y} : Finset (Tor d L))) ≤
          ipT (U ω *ᵥ etaT ({x} : Finset (Tor d L))) (((U ω)ᵀ ^ (j - 1)) *ᵥ etaT ({y} : Finset (Tor d L))) := by
        unfold ipT; apply Finset.sum_le_sum; intro z _
        have hUx_nn : 0 ≤ (U ω *ᵥ etaT ({x} : Finset (Tor d L))) z := by
          simp [Matrix.mulVec, dotProduct, etaT]; exact hU_nn z x
        exact mul_le_mul_of_nonneg_left
          (hApow_le (j - 1) (etaT ({y} : Finset (Tor d L))) (fun u => by unfold etaT; split_ifs <;> norm_num) z).2 hUx_nn
      have h2 : ipT (U ω *ᵥ etaT ({x} : Finset (Tor d L))) (((U ω)ᵀ ^ (j - 1)) *ᵥ etaT ({y} : Finset (Tor d L))) =
          ((U ω) ^ j) y x := by
        rw [← Matrix.transpose_pow, ← ipT_mulVec, Matrix.mulVec_mulVec, ← pow_succ,
          show j - 1 + 1 = j by omega, ipT_eta_singleton_right, mulVec_eta_singleton]
      rw [h2] at h1
      exact h1.trans (hU_pow_le_K j y x).2
    · have hfy_bd : ∀ z, 0 ≤ fy z ∧ fy z ≤ f ω z := hitVec_bounds hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ hy ω
      have hUtf_le_f : ∀ z, ((U ω)ᵀ *ᵥ f ω) z ≤ f ω z := by
        intro z
        by_cases hz : z ∈ T₀
        · change ((U ω)ᵀ *ᵥ kd.f) z ≤ kd.f z
          rw [kd.hf_on_T z hz]
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, U, Uext, Matrix.smul_apply, smul_eq_mul]
          calc ∑ u : Tor d L, (1 - q) * K ω u z * kd.f u
              ≤ ∑ u : Tor d L, K ω u z := by
                apply Finset.sum_le_sum; intro u _
                have hf1 := kd.hf_bounds u
                have hKnn : 0 ≤ K ω u z := hKds.1 u z
                calc (1 - q) * K ω u z * kd.f u
                    ≤ (1 - q) * K ω u z * 1 := mul_le_mul_of_nonneg_left hf1.2 (mul_nonneg (by linarith) hKnn)
                  _ ≤ K ω u z := by rw [mul_one]; exact mul_le_of_le_one_left hKnn (by linarith only [hq0])
            _ = 1 := hKds.2.2 z
        · change ((U ω)ᵀ *ᵥ kd.f) z ≤ kd.f z
          rw [← kd.hf_off_T z hz]
      have h1 : ipT (U ω *ᵥ etaT ({x} : Finset (Tor d L))) ((kd.A ^ m) *ᵥ fy) ≤
          ipT (U ω *ᵥ etaT T₀) (((U ω)ᵀ ^ m) *ᵥ f ω) := by
        unfold ipT; apply Finset.sum_le_sum; intro z _
        have hUx_le : (U ω *ᵥ etaT ({x} : Finset (Tor d L))) z ≤ (U ω *ᵥ etaT T₀) z := by
          simp only [Matrix.mulVec, dotProduct]
          apply Finset.sum_le_sum; intro u _
          apply mul_le_mul_of_nonneg_left _ (hU_nn z u)
          unfold etaT; split_ifs with h1 h2
          · exact le_rfl
          · exfalso; exact h2 ((Finset.mem_singleton.mp h1) ▸ hx)
          · norm_num
          · exact le_rfl
        have hA_le : ((kd.A ^ m) *ᵥ fy) z ≤ (((U ω)ᵀ ^ m) *ᵥ f ω) z := by
          refine (hApow_le m fy (fun u => (hfy_bd u).1) z).2.trans ?_
          simp only [Matrix.mulVec, dotProduct, ← Matrix.transpose_pow, Matrix.transpose_apply]
          exact Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (hfy_bd u).2 (hU_pow_le_K m u z).1)
        exact mul_le_mul hUx_le hA_le (hApow_le m fy (fun u => (hfy_bd u).1) z).1
          (Finset.sum_nonneg (fun u _ => mul_nonneg (hU_nn z u) (by unfold etaT; split_ifs <;> norm_num)))
      have h2 : ipT (U ω *ᵥ etaT T₀) (((U ω)ᵀ ^ m) *ᵥ f ω) =
          ipT (((U ω) ^ m) *ᵥ etaT T₀) ((U ω)ᵀ *ᵥ f ω) := by
        rw [← Matrix.transpose_pow, ← ipT_mulVec, Matrix.mulVec_mulVec, ← matrix_mul_pow_comm,
          ← Matrix.mulVec_mulVec, ipT_mulVec]
      refine h1.trans (h2 ▸ ?_)
      unfold ipT; apply Finset.sum_le_sum; intro z _
      apply mul_le_mul_of_nonneg_left (hUtf_le_f z)
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg (fun u _ => mul_nonneg (hU_pow_le_K m z u).1 (by unfold etaT; split_ifs <;> norm_num))
  refine (cfgExp_mono hβ hN hq0.le hq1.le hpt).trans_eq ?_
  rw [cfgExp_add]
  congr 1
  unfold cfgExp
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]

/-! ## Section 5: Positivity `0 < M Set.univ ∧ 0 < G x y` for ALL `x ≠ y` -/

/-- Helper: `cfgProb (nextPinV (s₀, x) = (s₀, y)) ≤ (T₀.card : ℝ) * returnRate T₀` for `x ∈ T₀`. -/
private lemma cfgProb_nextPin_pair_le_card_mul_returnRate {d L N : ℕ} [NeZero L]
    (hL : Even L) (hd : 0 < d) (hN : 0 < N) {β q : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) {x y : Tor d L} (hx : x ∈ T₀) (hy : y ∈ T₀) :
    cfgProb (L := L) (N := N) (hd := hd) β q
      (fun ω => nextPinV hL hd hN (softPins d L N ∪ testPins s₀ T₀) ω (Sum.inl (s₀, x)) = Sum.inl (s₀, y)) ≤
    (T₀.card : ℝ) * returnRate hL hd hN β q s₀ T₀ := by
  have hTpos : (0 : ℝ) < (T₀.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, hx⟩)
  unfold returnRate
  rw [mul_div_cancel₀ _ hTpos.ne']
  have h1 : cfgProb (L := L) (N := N) (hd := hd) β q
      (fun ω => nextPinV hL hd hN (softPins d L N ∪ testPins s₀ T₀) ω (Sum.inl (s₀, x)) = Sum.inl (s₀, y)) ≤
      cfgProb (L := L) (N := N) (hd := hd) β q
        (fun ω => nextPinV hL hd hN (softPins d L N ∪ testPins s₀ T₀) ω (Sum.inl (s₀, x)) ∈ testPins s₀ T₀) := by
    apply cfgProb_mono hβ hN hq0 hq1; intro ω heq
    rw [heq]; exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
  refine h1.trans ?_
  exact Finset.single_le_sum (f := fun z => cfgProb (L := L) (N := N) (hd := hd) β q
      (fun ω => nextPinV hL hd hN (softPins d L N ∪ testPins s₀ T₀) ω (Sum.inl (s₀, z)) ∈ testPins s₀ T₀))
    (fun z _ => cfgProb_nonneg hβ hN hq0 hq1 _) hx

/-- Strict positivity `0 < M Set.univ` and `0 < G x y` for EVERY `x ≠ y` and BOTH `flag : Bool`. -/
theorem same_orbit_pos_and_green_pos {d : ℕ} (hd3 : 3 ≤ d) :
    ∃ b₀ : ℝ, 1 < b₀ ∧
      ∀ {β : ℝ}, b₀ ≤ β →
        ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
          (bells : ((Fin d → ℤ) × Fin d) → Ω → Finset ℝ),
        (∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β) →
        (∀ e s t, Measurable (fun ω => ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card)) →
        (∀ (n : ℕ) (edge : Fin n → ((Fin d → ℤ) × Fin d)) (a b : Fin n → ℝ) (k : Fin n → ℕ),
          (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
          (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
          (μ {ω | ∀ i, ((bells (edge i) ω).filter (fun u => a i < u ∧ u ≤ b i)).card = k i}).toReal =
            ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))) →
        ∀ π : ℝ → Ω → Equiv.Perm (Fin d → ℤ),
        (∀ t z, Measurable (fun ω => π t ω z)) →
        (∀ t : ℝ, 0 ≤ t → t ≤ β →
          μ {ω | ¬ (∀ u v, π t ω u = v ↔
            (∃ a : ℝ, a ≤ t ∧
              Relation.ReflTransGen (fun (p r : ℝ × (Fin d → ℤ)) =>
                p.1 < r.1 ∧
                (∀ e, touchesZ e p.2 → ∀ u ∈ bells e ω, p.1 < u → u < r.1 → False) ∧
                ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tipZ e) ∨ (p.2 = tipZ e ∧ r.2 = e.1))) (0, u) (a, v) ∧
              ∀ e, touchesZ e v → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0) →
        ∀ (Ξ : Type) [MeasurableSpace Ξ] (ν : MeasureTheory.Measure Ξ) [MeasureTheory.IsProbabilityMeasure ν]
          (Nproc : (Fin d × Bool) → ℝ → Ξ → ℕ),
        (∀ i s, Measurable (Nproc i s)) →
        (∀ i ξ, Nproc i 0 ξ = 0) →
        (∀ (m : ℕ) (e : Fin m → (Fin d × Bool)) (a b : Fin m → ℝ) (k : Fin m → ℕ),
          (∀ i, 0 ≤ a i ∧ a i < b i) →
          (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
          (ν {ξ | ∀ i, Nproc (e i) (b i) ξ - Nproc (e i) (a i) ξ = k i}).toReal =
            ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)) →
        ∀ (x y : Fin d → ℤ), x ≠ y → ∀ (flag : Bool),
          let orbit := fun ω k (z : Fin d → ℤ) => Nat.iterate (π β ω : (Fin d → ℤ) → (Fin d → ℤ)) k z
          let hit := fun ω (T : Finset (Fin d → ℤ)) (u v : Fin d → ℤ) (j : ℕ) =>
            0 < j ∧ orbit ω j u = v ∧ ∀ k : ℕ, 0 < k → k < j → orbit ω k u ∉ T
          let free := fun ω (z : Fin d → ℤ) => ∀ k : ℕ, 0 < k → orbit ω k z ≠ z
          let G := ∑' i : ℕ, (ν {ξ | (fun c : Fin d => x c +
            (Nproc (c, true) (((i : ℝ) + 1) * β) ξ : ℤ) - (Nproc (c, false) (((i : ℝ) + 1) * β) ξ : ℤ)) = y}).toReal
          0 < (μ {ω | (flag = true → free ω x) ∧ ∃ j, hit ω {x, y} x y j}).toReal ∧ 0 < G := by
  obtain ⟨bt, B_reg, C₁, C_loc, C_far, c_far, ξ_far, hBreg, hC₁, _, _, _, _, hRegPkg⟩ :=
    torus_bootstrap_improved hd3
  obtain ⟨b_G, c_G, C_G, hbG1, hcG, _, hGreen⟩ := green_two_sided_bounds hd3
  let s : ℝ := (d : ℝ) / 2
  have hs0 : 0 < s := by
    dsimp only [s]
    have hd : 0 < d := by omega
    positivity
  let b₀ : ℝ := max (max 2 b_G) (max B_reg ((16 * C₁) ^ (1 / s) + 1))
  have hb0_gt1 : 1 < b₀ := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
    (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨b₀, hb0_gt1, ?_⟩
  intro β hβ Ω _ μ _ bells hbells_ran hcount_m hcount_law π hπm hπdef
    Ξ _ ν _ Nproc hNm hN0 hNlaw x y hxy flag orbit hit free G
  have hβ1 : 1 ≤ β := hb0_gt1.le.trans hβ
  have hβ0 : 0 < β := by linarith
  have hβ_reg : B_reg ≤ β := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hβ
  have hβ_G : b_G ≤ β := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hβ
  have hC1_small : C₁ * β ^ (-s) ≤ 1 / 16 := by
    have h1 : (16 * C₁) ^ (1 / s) ≤ β := by
      have := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hβ; linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1 hs0.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hs0.ne', Real.rpow_one] at h2
    rw [Real.rpow_neg hβ0.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hβ0 s)]
    linarith
  -- Part 1: `0 < G` directly from `RWIncrements.rwInc_prob_eq_kernel` + `green_two_sided_bounds`:
  have hG_pos : 0 < G := by
    have hG_eq : G = ∑' i : ℕ, TothGreen.kernel (((i : ℝ) + 1) * β) (y - x) := by
      dsimp only [G]; apply tsum_congr; intro i
      have hset : {ξ | (fun c : Fin d => x c + (Nproc (c, true) (((i : ℝ) + 1) * β) ξ : ℤ) -
            (Nproc (c, false) (((i : ℝ) + 1) * β) ξ : ℤ)) = y} =
          {ξ | rwInc Nproc 0 (((i : ℝ) + 1) * β) ξ = y - x} := by
        ext ξ; simp only [Set.mem_setOf_eq, rwInc, hN0, Nat.sub_zero, Nat.cast_zero, sub_zero, funext_iff, Pi.sub_apply]
        constructor <;> intro h c <;> linarith only [h c]
      rw [hset]
      simpa only [sub_zero] using rwInc_prob_eq_kernel Ξ ν Nproc hNm hNlaw
        (a := 0) (b := ((i : ℝ) + 1) * β) le_rfl (by positivity) (y - x)
    rw [hG_eq]; exact (hGreen hβ_G (y - x)).1
  -- Part 2: `0 < M Set.univ` via `same_pos_of_sep_pos`:
  obtain ⟨L₀_reg, _, hRegAtβ⟩ := hRegPkg hβ1 hβ_reg
  have h1sub_free_le : ∀ z : Fin d → ℤ, 1 - (μ {ω | free ω z}).toReal ≤ C₁ * β ^ (-s) + 1 / 32 := by
    intro z
    obtain ⟨q, L_coup, hq0, hq_le, _, hCoup⟩ :=
      exists_shifted_clock_coupling_params bt.hd hβ0 Ω μ bells hbells_ran hcount_m hcount_law π hπm hπdef
        z (δ := 1 / 32) (q_max := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    have hq1 : q < 1 := by linarith
    let L_raw : ℕ := max (Nat.ceil (max (max L₀_reg L_coup) (1 / q))) 2
    let L : ℕ := 2 * L_raw
    have hL_ev : Even L := ⟨L_raw, by omega⟩
    haveI : NeZero L := ⟨by omega⟩
    have hL_ge : max (max L₀_reg L_coup) (1 / q) ≤ (L : ℝ) := by
      have h1 : max (max L₀_reg L_coup) (1 / q) ≤ (L_raw : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_left _ 2)
      have h2 : (L_raw : ℝ) ≤ (L : ℝ) := by dsimp only [L]; push_cast; linarith
      exact h1.trans h2
    have hL_reg : L₀_reg ≤ (L : ℝ) := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hL_ge
    have hL_coup : L_coup ≤ (L : ℝ) := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hL_ge
    have hq_lo : 1 / (L : ℝ) ≤ q := by
      have h1 : 1 / q ≤ (L : ℝ) := (le_max_right _ _).trans hL_ge
      rw [div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos L))]; have := (div_le_iff₀ hq0).mp h1; linarith
    obtain ⟨N_coup, _, hNc⟩ := hCoup hL_ev hL_coup
    let N_raw : ℕ := max (Nat.ceil (max N_coup (max (8 * (d : ℝ) * β) ((d : ℝ) * (L : ℝ) ^ d * β * β ^ d)))) 1
    let N : ℕ := 6 * N_raw
    have hN : 0 < N := by omega
    have hN6 : 6 ∣ N := ⟨N_raw, rfl⟩
    have hN_ge : max N_coup (max (8 * (d : ℝ) * β) ((d : ℝ) * (L : ℝ) ^ d * β * β ^ d)) ≤ (N : ℝ) := by
      have h1 : max N_coup (max (8 * (d : ℝ) * β) ((d : ℝ) * (L : ℝ) ^ d * β * β ^ d)) ≤ (N_raw : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_left _ 1))
      have h2 : (N_raw : ℝ) ≤ (N : ℝ) := by dsimp only [N]; push_cast; linarith
      exact h1.trans h2
    obtain ⟨_, hEq18, _, _⟩ := hRegAtβ hL_ev hN hN6 hL_reg ((le_max_right _ _).trans hN_ge) hq0 hq1 hq_lo
    have hret := (hEq18 ⟨0, numLayers_pos bt.hd hN⟩ {0} (Finset.singleton_nonempty _) (by simp)).trans_eq rfl
    have hD_nn : 0 ≤ cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
        dirichletT hL_ev bt.hd hN β q ⟨0, numLayers_pos bt.hd hN⟩ {0} ω
          ((mkKilledData hL_ev bt.hd hN hβ0 hq0 hq1 ⟨0, numLayers_pos bt.hd hN⟩ {0}
            (Finset.singleton_nonempty _) ω).f - etaT {0})) := by
      apply cfgExp_nonneg hβ0 hN hq0.le hq1.le; intro ω
      have hco := (mkKilledData hL_ev bt.hd hN hβ0 hq0 hq1 ⟨0, numLayers_pos bt.hd hN⟩ {0}
        (Finset.singleton_nonempty _) ω).hD_coercive
        ((mkKilledData hL_ev bt.hd hN hβ0 hq0 hq1 ⟨0, numLayers_pos bt.hd hN⟩ {0}
          (Finset.singleton_nonempty _) ω).f - etaT {0})
      apply le_trans _ hco
      exact mul_nonneg hq0.le (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    have hdist := hNc hN ((le_max_left _ _).trans hN_ge)
    have h1 := (abs_le.mp hdist).1
    simp only [neg_div] at hret
    linarith only [hret,hD_nn,h1]
  have hhit_le : ∀ u v : Fin d → ℤ,
      (μ {ω | hitPairEvent π β u v ω}).toReal ≤ 2 * C₁ * β ^ (-s) + 1 / 32 := by
    intro u v
    obtain ⟨q, L_coup, hq0, hq_le, _, hCoup⟩ :=
      exists_two_point_hit_coupling bt.hd hβ0 Ω μ bells hbells_ran hcount_m hcount_law π hπm hπdef
        u v (δ := 1 / 32) (q_max := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    have hq1 : q < 1 := by linarith
    let L_raw : ℕ := max (Nat.ceil (max (max L₀_reg L_coup) (1 / q))) 2
    let L : ℕ := 2 * L_raw
    have hL_ev : Even L := ⟨L_raw, by omega⟩
    haveI : NeZero L := ⟨by omega⟩
    have hL_ge : max (max L₀_reg L_coup) (1 / q) ≤ (L : ℝ) := by
      have h1 : max (max L₀_reg L_coup) (1 / q) ≤ (L_raw : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_left _ 2)
      have h2 : (L_raw : ℝ) ≤ (L : ℝ) := by dsimp only [L]; push_cast; linarith
      exact h1.trans h2
    have hL_reg : L₀_reg ≤ (L : ℝ) := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hL_ge
    have hL_coup : L_coup ≤ (L : ℝ) := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hL_ge
    have hq_lo : 1 / (L : ℝ) ≤ q := by
      have h1 : 1 / q ≤ (L : ℝ) := (le_max_right _ _).trans hL_ge
      rw [div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos L))]; have := (div_le_iff₀ hq0).mp h1; linarith
    obtain ⟨N_coup, _, hNc⟩ := hCoup hL_ev hL_coup
    let N_raw : ℕ := max (Nat.ceil (max N_coup (max (8 * (d : ℝ) * β) ((d : ℝ) * (L : ℝ) ^ d * β * β ^ d)))) 1
    let N : ℕ := 6 * N_raw
    have hN : 0 < N := by omega
    have hN6 : 6 ∣ N := ⟨N_raw, rfl⟩
    have hN_ge : max N_coup (max (8 * (d : ℝ) * β) ((d : ℝ) * (L : ℝ) ^ d * β * β ^ d)) ≤ (N : ℝ) := by
      have h1 : max N_coup (max (8 * (d : ℝ) * β) ((d : ℝ) * (L : ℝ) ^ d * β * β ^ d)) ≤ (N_raw : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_left _ 1))
      have h2 : (N_raw : ℝ) ≤ (N : ℝ) := by dsimp only [N]; push_cast; linarith
      exact h1.trans h2
    obtain ⟨_, hEq18, _, _⟩ := hRegAtβ hL_ev hN hN6 hL_reg ((le_max_right _ _).trans hN_ge) hq0 hq1 hq_lo
    let s₀ : Fin (numLayers d N) := ⟨0, numLayers_pos bt.hd hN⟩
    let T₀ : Finset (Tor d L) := {redT u, redT v}
    have hTne : T₀.Nonempty := ⟨redT u, by simp [T₀]⟩
    have hTcard : T₀.card ≤ 2 := Finset.card_le_two
    have hret := hEq18 s₀ T₀ hTne hTcard
    have hD_nn : 0 ≤ cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
        dirichletT hL_ev bt.hd hN β q s₀ T₀ ω
          ((mkKilledData hL_ev bt.hd hN hβ0 hq0 hq1 s₀ T₀ hTne ω).f - etaT T₀)) := by
      apply cfgExp_nonneg hβ0 hN hq0.le hq1.le; intro ω
      have hco := (mkKilledData hL_ev bt.hd hN hβ0 hq0 hq1 s₀ T₀ hTne ω).hD_coercive
        ((mkKilledData hL_ev bt.hd hN hβ0 hq0 hq1 s₀ T₀ hTne ω).f - etaT T₀)
      apply le_trans _ hco
      exact mul_nonneg hq0.le (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    have hret_le : returnRate hL_ev bt.hd hN β q s₀ T₀ ≤ C₁ * β ^ (-s) := by
      simp only [neg_div] at hret
      linarith only [hret,hD_nn]
    have hpair_le : cfgProb (L := L) (N := N) (hd := bt.hd) β q
        (fun ω => nextPinV hL_ev bt.hd hN (softPins d L N ∪ testPins s₀ T₀) ω
          (Sum.inl (s₀, redT u)) = Sum.inl (s₀, redT v)) ≤ 2 * C₁ * β ^ (-s) := by
      have h1 := cfgProb_nextPin_pair_le_card_mul_returnRate hL_ev bt.hd hN hβ0 hq0.le hq1.le s₀ T₀ (x := redT u) (y := redT v)
        (by simp [T₀]) (by simp [T₀])
      have h2 : (T₀.card : ℝ) ≤ 2 := by exact_mod_cast hTcard
      have hret_nn : 0 ≤ returnRate hL_ev bt.hd hN β q s₀ T₀ := by
        unfold returnRate; apply div_nonneg
        · exact Finset.sum_nonneg (fun z _ => cfgProb_nonneg hβ0 hN hq0.le hq1.le _)
        · exact Nat.cast_nonneg _
      linarith only [h1,hret_le,mul_le_mul_of_nonneg_right h2 hret_nn]
    have hdist := hNc hN ((le_max_left _ _).trans hN_ge)
    have h1 := (abs_le.mp hdist).1
    linarith
  have hsep_pos : 0 < (μ {ω | free ω x ∧ free ω y ∧ ∀ n k : ℕ, orbit ω n x ≠ orbit ω k y}).toReal := by
    have hdecomp := sep_eq_decomp μ π hπm β hxy
    have hboth_nn : 0 ≤ (μ {ω | ¬ free ω x ∧ ¬ free ω y}).toReal := ENNReal.toReal_nonneg
    have hsame_xy : (μ {ω | free ω x ∧ ∃ n : ℕ, 0 < n ∧ orbit ω n x = y}).toReal ≤
        (μ {ω | hitPairEvent π β x y ω}).toReal := by
      apply ENNReal.toReal_mono (measure_ne_top μ _); apply measure_mono
      rintro ω ⟨hfx, hex⟩
      let k := Nat.find hex
      have hk := Nat.find_spec hex
      refine ⟨k, hk.1, hk.2, fun m hm1 hm2 => ⟨hfx m hm1, fun hmy => Nat.find_min hex hm2 ⟨hm1, hmy⟩⟩⟩
    have hsame_yx : (μ {ω | free ω y ∧ ∃ n : ℕ, 0 < n ∧ orbit ω n y = x}).toReal ≤
        (μ {ω | hitPairEvent π β y x ω}).toReal := by
      apply ENNReal.toReal_mono (measure_ne_top μ _); apply measure_mono
      rintro ω ⟨hfy, hex⟩
      let k := Nat.find hex
      have hk := Nat.find_spec hex
      refine ⟨k, hk.1, hk.2, fun m hm1 hm2 => ⟨hfy m hm1, fun hmx => Nat.find_min hex hm2 ⟨hm1, hmx⟩⟩⟩
    have hx_le := h1sub_free_le x
    have hy_le := h1sub_free_le y
    have hxy_le := hhit_le x y
    have hyx_le := hhit_le y x
    have hfree_m : ∀ z : Fin d → ℤ, MeasurableSet {ω | free ω z} := by
      intro z
      have heq : {ω | free ω z} = ⋂ k : ℕ, ((fun ω => orbit ω (k + 1) z) ⁻¹' {z})ᶜ := by
        ext ω; simp only [Set.mem_ofPred_eq, free, Set.mem_iInter, Set.mem_compl_iff,
          Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · intro h k; exact h (k + 1) (by omega)
        · intro h k hk; rw [show k = (k - 1) + 1 by omega]; exact h (k - 1)
      rw [heq]; exact MeasurableSet.iInter (fun k => (measurable_orbit_iter π hπm β z (k + 1) (MeasurableSet.singleton z)).compl)
    have hfn (z : Fin d → ℤ) : (μ {ω | ¬ free ω z}).toReal = 1 - (μ {ω | free ω z}).toReal :=
      probReal_compl_eq_one_sub (μ := μ) (hfree_m z)
    dsimp only at hdecomp
    linarith only [hdecomp, hboth_nn, hsame_xy, hsame_yx, hfn x, hfn y,
      hx_le, hy_le, hxy_le, hyx_le, hC1_small]
  have hsame_pos := same_pos_of_sep_pos bt.hd hβ0 Ω μ bells hbells_ran hcount_m hcount_law π hπm hπdef hxy hsep_pos
  have hM_ge : (μ {ω | free ω x ∧ ∃ n : ℕ, 0 < n ∧ orbit ω n x = y}).toReal ≤
      (μ {ω | (flag = true → free ω x) ∧ ∃ j, hit ω {x, y} x y j}).toReal := by
    apply ENNReal.toReal_mono (measure_ne_top μ _); apply measure_mono
    rintro ω ⟨hfx, hex⟩
    refine ⟨fun _ => hfx, ?_⟩
    let j := Nat.find hex
    have hj := Nat.find_spec hex
    refine ⟨j, hj.1, hj.2, fun k hk1 hk2 hmem => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hkx | hky
    · exact hfx k hk1 hkx
    · exact Nat.find_min hex hk2 ⟨hk1, hky⟩
  exact ⟨lt_of_lt_of_le hsame_pos hM_ge, hG_pos⟩


end
end TothOCW
