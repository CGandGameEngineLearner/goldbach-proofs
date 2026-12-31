import Mathlib
import Conjectures.EdgePublic.TothPrescribedReturnGraph.LayeredNetwork
import Conjectures.EdgePublic.TothPrescribedReturnGraph.ExposureKernel
import Conjectures.EdgePublic.TothPrescribedReturnGraph.ExposureSchur
import Conjectures.EdgePublic.TothPrescribedReturnGraph.DiscreteHeat
import Conjectures.EdgePublic.TothPrescribedReturnGraph.NashDecay
import Conjectures.EdgePublic.TothPrescribedReturnGraph.ConfinedExit
import Conjectures.EdgePublic.TothPrescribedReturnGraph.TorusBootstrap
import Conjectures.EdgePublic.TothPrescribedReturnGraph.DelayedTail
import Conjectures.EdgePublic.TothPrescribedReturnGraph.FlipEntropy

/-!
# Section 16.3 New Pins at Seam `0` and Intermediate Slices `t ∈ [h, β - h]` (`D5`)

Proves:
- `same_slice_new_pins_D5`: inserting `F₀` (`|F₀| ≤ 2`, disjoint from `T₀`) at seam `0`.
- `cross_slice_hit_bound`: single-path cross-slice hitting bound `≤ C_m * h^(-d/2)` via the
  generalized two-slice Schur upper bound + discrete Nash + middle-third slice pairing.
- `inter_slice_new_pins_D5`: inserting `F₀` (`|F₀| ≤ 2`) at any intermediate slice `s_t`
  at forward and backward distance `≥ h / 2` from seam `0`.
-/

namespace TothPRG

open Finset BigOperators Matrix
open scoped Classical Matrix

noncomputable section

/-- Monotone pin removal: if `P₁ ⊆ P₂` and `v ∈ P₁`, then hitting a target `Y ⊆ P₁` next
under `P₂` implies hitting `Y` next under `P₁`. -/
lemma nextPinV_mem_of_subset {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {P₁ P₂ Y : Finset (VNet d L N)} (hP : P₁ ⊆ P₂) (hY : Y ⊆ P₁) (ω : SwCfg d L N hd)
    {v : VNet d L N} (hv : v ∈ P₁)
    (hnext : nextPinV hL hd hN P₂ ω v ∈ Y) :
    nextPinV hL hd hN P₁ ω v ∈ Y := by
  have h1 := hitStep_spec hL hd hN P₁ ω hv
  have h2 := hitStep_spec hL hd hN P₂ ω (hP hv)
  have hk_eq : hitStep hL hd hN P₁ ω v = hitStep hL hd hN P₂ ω v := by
    apply le_antisymm
    · exact h1.2.2.2 _ h2.1 (hY hnext)
    · exact h2.2.2.2 _ h1.1 (hP h1.2.2.1)
  unfold nextPinV at hnext ⊢
  rwa [hk_eq]

/-- Helper: `ipT ((B * A) *ᵥ u) v = ipT (A *ᵥ u) (Bᵀ *ᵥ v)`. -/
private lemma ipT_mul_left {d L : ℕ} [NeZero L] (A B : Matrix (Tor d L) (Tor d L) ℝ)
    (u v : Tor d L → ℝ) :
    ipT ((B * A) *ᵥ u) v = ipT (A *ᵥ u) (Bᵀ *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec]; exact ipT_mulVec B (A *ᵥ u) v

/-- Helper: `wLayerOfP P ω s_dst f s_src x ≤ ipT (extSegMat P ω s_src (2*d*R_gap) *ᵥ etaT {x}) f`
when `s_src, s_dst` are round-aligned with forward round gap `R_gap` (`0 < R_gap < N`). -/
private lemma wLayerOfP_le_ipT_extSegMat {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (hN : 0 < N) {β q : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (s_src s_dst : Fin (numLayers d N)) {R_gap : ℕ}
    (hR_pos : 0 < R_gap) (hR_lt : R_gap < N)
    (hcyc : cycLayer s_src (2 * d * R_gap) = s_dst)
    {f : Tor d L → ℝ} (hf : ∀ z, 0 ≤ f z) (x : Tor d L) :
    wLayerOfP hL hd hN β q P ω s_dst f s_src x ≤
      ipT (extSegMat hL hd hN β P ω s_src (2 * d * R_gap) *ᵥ etaT {x}) f := by
  have hS : numLayers d N = 2 * d * N := rfl
  have hgap_lt : 2 * d * R_gap < numLayers d N := by
    rw [hS]; exact Nat.mul_lt_mul_of_pos_left hR_lt (by positivity)
  have hgap_pos : 0 < 2 * d * R_gap := by positivity
  have hdst_val : s_dst.val = (s_src.val + 2 * d * R_gap) % numLayers d N := by
    rw [← hcyc]; rfl
  have hip_eq : ipT (extSegMat hL hd hN β P ω s_src (2 * d * R_gap) *ᵥ etaT {x}) f =
      ((extSegMat hL hd hN β P ω s_src (2 * d * R_gap))ᵀ *ᵥ f) x := by
    rw [ipT_mulVec]; unfold ipT etaT
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ x) h
  rw [hip_eq]
  unfold wLayerOfP
  by_cases hle : s_src.val ≤ s_dst.val
  · simp only [hle, ite_true]
    have hsub : s_dst.val - s_src.val = 2 * d * R_gap := by
      by_cases hlt : s_src.val + 2 * d * R_gap < numLayers d N
      · rw [Nat.mod_eq_of_lt hlt] at hdst_val; omega
      · have hmod : (s_src.val + 2 * d * R_gap) % numLayers d N =
            s_src.val + 2 * d * R_gap - numLayers d N := by
          have h1 : s_src.val < numLayers d N := s_src.isLt
          have h2 : s_src.val + 2 * d * R_gap < 2 * numLayers d N := by omega
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at hdst_val; omega
    rw [hsub]
  · simp only [hle, ite_false, Pi.smul_apply, smul_eq_mul]
    have hwrap : numLayers d N - s_src.val + s_dst.val = 2 * d * R_gap := by
      have h1 : s_src.val < numLayers d N := s_src.isLt
      have hge : numLayers d N ≤ s_src.val + 2 * d * R_gap := by
        by_contra hlt; push Not at hlt
        rw [Nat.mod_eq_of_lt hlt] at hdst_val; omega
      have hmod : (s_src.val + 2 * d * R_gap) % numLayers d N =
          s_src.val + 2 * d * R_gap - numLayers d N := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hdst_val; omega
    have hcyc0 : cycLayer s_src (numLayers d N - s_src.val) = ⟨0, numLayers_pos hd hN⟩ := by
      apply Fin.ext
      change (s_src.val + (numLayers d N - s_src.val)) % numLayers d N = 0
      rw [Nat.add_sub_of_le s_src.isLt.le, Nat.mod_self]
    have hcomb : ((extSegMat hL hd hN β P ω s_src (numLayers d N - s_src.val))ᵀ *ᵥ
        ((extSegMat hL hd hN β P ω ⟨0, numLayers_pos hd hN⟩ s_dst.val)ᵀ *ᵥ f)) x =
        ((extSegMat hL hd hN β P ω s_src (2 * d * R_gap))ᵀ *ᵥ f) x := by
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← hcyc0, extSegMat_add, hwrap]
    rw [hcomb]
    have hnn : 0 ≤ ((extSegMat hL hd hN β P ω s_src (2 * d * R_gap))ᵀ *ᵥ f) x := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      exact Finset.sum_nonneg (fun z _ =>
        mul_nonneg ((extSegMat_doubly_stoch hL hd hN hβ P ω s_src (2 * d * R_gap)).1 z x) (hf z))
    nlinarith only [hq0, hq1, hnn]

/-- Single-segment Nash + exit upper bound for `cfgExp (ipT (extSegMat P s_src (2*d*R) *ᵥ etaT {x}) (etaT Z))`. -/
private lemma cfgExp_extSegMat_eta_le {d L N : ℕ} [NeZero L] (bt : BootToolkit d)
    (hL : Even L) (hN : 0 < N) {β q A p_boot exitB : ℝ}
    (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ))
    (hA_all : bt.A₀_all ≤ A) (hLA : 100 * (A + 1) ≤ (L : ℝ))
    (hp0 : 0 ≤ p_boot) (hp_le : p_boot ≤ bt.fc.p₀_sp)
    (hBoot_all : ∀ (s : Fin (numLayers d N)) (F : Finset (Tor d L)),
      F.Nonempty → sparseT (3 * (bt.fc.M_sp : ℝ)) F →
      cfgProb (L := L) (N := N) (hd := bt.hd) β q
        (fun ω => F ⊆ blockedEAt hL bt.hd hN s ω) ≤ p_boot ^ F.card)
    {P : Finset (VNet d L N)} (hSoft : softPins d L N ⊆ P)
    (s_src s_dst : Fin (numLayers d N)) {R : ℕ} (hR2 : 2 ≤ R)
    (hcyc : cycLayer s_src (2 * d * R) = s_dst)
    (x : Tor d L) (hxP : (Sum.inl (s_src, x) : VNet d L N) ∈ P)
    (Z : Finset (Tor d L)) (hZP : testPins s_dst Z ⊆ P)
    (hExit : cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
      exitMass hL bt.hd hN β P ω (liftT (L := L) 0 x) A s_src (2 * d * R) x) ≤ exitB) :
    cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
      ipT (extSegMat hL bt.hd hN β P ω s_src (2 * d * R) *ᵥ etaT {x}) (etaT Z)) ≤
      (Z.card : ℝ) * bt.C_pt * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) +
      exitB +
      10 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
        bt.fc.C_sp * A ^ d * p_boot ^ (2 * d) +
        bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A ^ bt.fc.ξ_sp)) := by
  let hd := bt.hd
  have hA_nash : bt.A₀_nash ≤ A := (le_max_left _ _).trans hA_all
  have hA_flow : bt.fc.A₀_flow ≤ A := (le_max_right _ _).trans hA_all
  have hA1 : 1 ≤ A := bt.hA₀_all_ge1.trans hA_all
  have hRL_lt : ((L / 4 + 2 : ℕ) : ℝ) < (L : ℝ) / 2 := by
    have hL200 : (200 : ℝ) ≤ (L : ℝ) := by linarith only [hA1, hLA]
    have hdiv : ((L / 4 : ℕ) : ℝ) ≤ (L : ℝ) / 4 := by
      have : 4 * (L / 4) ≤ L := Nat.mul_div_le L 4
      have hcast : 4 * ((L / 4 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast this
      linarith only [hcast]
    push_cast; linarith only [hL200, hdiv]
  have hA_lt_RL : A + 2 ≤ ((L / 4 + 2 : ℕ) : ℝ) := by
    have : L < 4 * (L / 4 + 1) := by omega
    have hcast : (L : ℝ) < 4 * ((L / 4 + 1 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at hcast ⊢; linarith only [hA1, hLA, hcast]
  set x₀ := liftT (L := L) 0 x
  have hx_red : redT (L := L) x₀ = x := redT_liftT 0 x
  have hx_box : x ∈ boxT x₀ A :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hx_red, rhoT_self]; linarith only [hA1]⟩
  have h2dR_pos : 0 < 2 * d * R := by positivity
  have hpt : ∀ ω : SwCfg d L N hd,
      ipT (extSegMat hL hd hN β P ω s_src (2 * d * R) *ᵥ etaT {x}) (etaT Z) ≤
      (Z.card : ℝ) * bt.C_pt * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) +
      exitMass hL hd hN β P ω x₀ A s_src (2 * d * R) x +
      (if ¬ nashGood hL hd hN P x₀ A bt.M_nash s_src R ω then (1 : ℝ) else 0) := by
    intro ω
    have hip_eq : ipT (extSegMat hL hd hN β P ω s_src (2 * d * R) *ᵥ etaT {x}) (etaT Z) =
        ∑ y ∈ Z, extSegMat hL hd hN β P ω s_src (2 * d * R) y x := by
      unfold ipT etaT
      rw [← Finset.sum_subset (s₁ := Z) (Finset.subset_univ _)]
      · apply Finset.sum_congr rfl; intro y hy
        simp only [hy, ite_true, mul_one, Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single x]
        · simp
        · intro z _ hz; simp [hz]
        · intro h; exact absurd (Finset.mem_univ x) h
      · intro y _ hy; simp [hy]
    rw [hip_eq]
    have hex_nn := exitMass_nonneg hL hd hN hβ P ω x₀ A s_src (2 * d * R) x
    have hZ_nn : 0 ≤ (Z.card : ℝ) * bt.C_pt * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) bt.hC_pt.le) (Real.rpow_nonneg (by positivity) _)
    by_cases hng : nashGood hL hd hN P x₀ A bt.M_nash s_src R ω
    · simp only [hng, not_true_eq_false, ite_false, add_zero]
      have hsplit : ∑ y ∈ Z, extSegMat hL hd hN β P ω s_src (2 * d * R) y x =
          (∑ y ∈ Z, extSegBox hL hd hN β P ω x₀ A s_src (2 * d * R) y x) +
          ∑ y ∈ Z, (extSegMat hL hd hN β P ω s_src (2 * d * R) y x -
            extSegBox hL hd hN β P ω x₀ A s_src (2 * d * R) y x) := by
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro y _; ring
      rw [hsplit]
      have hbox_le : ∑ y ∈ Z, extSegBox hL hd hN β P ω x₀ A s_src (2 * d * R) y x ≤
          (Z.card : ℝ) * bt.C_pt * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) := by
        calc ∑ y ∈ Z, extSegBox hL hd hN β P ω x₀ A s_src (2 * d * R) y x
            ≤ ∑ _y ∈ Z, bt.C_pt * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) := by
              apply Finset.sum_le_sum; intro y hy
              by_cases hyb : y ∈ boxT x₀ A
              · have hxn : x ∉ blockedAtLayer hL hd hN P s_src ω := by
                  simp only [blockedAtLayer, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact blockedSet_disjoint_P hL hd hN P ω hxP
                have hyn : y ∉ blockedAtLayer hL hd hN P (cycLayer s_src (2 * d * R)) ω := by
                  rw [hcyc]
                  exact testPin_not_mem_blockedAtLayer_of hL hd hN s_dst Z hZP ω hy
                exact bt.hNash hL hN hβ hN_big hSoft ω x₀ hA_nash hA_lt_RL hRL_lt s_src hR2 hng
                  x hx_box y hyb hxn hyn
              · rw [extSegBox_zero_of_not_mem_boxT_left hL hd hN β P ω x₀ A s_src h2dR_pos hyb]
                exact mul_nonneg bt.hC_pt.le (Real.rpow_nonneg (by positivity) _)
          _ = (Z.card : ℝ) * bt.C_pt * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) := by simp; ring
      have hout_le : ∑ y ∈ Z, (extSegMat hL hd hN β P ω s_src (2 * d * R) y x -
            extSegBox hL hd hN β P ω x₀ A s_src (2 * d * R) y x) ≤
          exitMass hL hd hN β P ω x₀ A s_src (2 * d * R) x := by
        calc _ ≤ ∑ y : Tor d L, (extSegMat hL hd hN β P ω s_src (2 * d * R) y x -
              extSegBox hL hd hN β P ω x₀ A s_src (2 * d * R) y x) :=
              Finset.sum_le_univ_sum_of_nonneg (fun y => sub_nonneg.mpr
                (extSegBox_le_extSegMat hL hd hN hβ P ω x₀ A s_src (2 * d * R) y x))
          _ = 1 - ∑ y : Tor d L, extSegBox hL hd hN β P ω x₀ A s_src (2 * d * R) y x := by
              rw [Finset.sum_sub_distrib,
                (extSegMat_doubly_stoch hL hd hN hβ P ω s_src (2 * d * R)).2.2 x]
          _ ≤ exitMass hL hd hN β P ω x₀ A s_src (2 * d * R) x := by
              unfold exitMass
              linarith only [Finset.sum_le_univ_sum_of_nonneg (s := boxT x₀ A)
                (fun y => extSegBox_nonneg hL hd hN hβ P ω x₀ A s_src (2 * d * R) y x)]
      linarith only [hbox_le, hout_le]
    · simp only [hng, not_false_eq_true, ite_true]
      have hcol : ∑ y ∈ Z, extSegMat hL hd hN β P ω s_src (2 * d * R) y x ≤ 1 := by
        calc _ ≤ ∑ y : Tor d L, extSegMat hL hd hN β P ω s_src (2 * d * R) y x :=
              Finset.sum_le_univ_sum_of_nonneg (fun y =>
                (extSegMat_doubly_stoch hL hd hN hβ P ω s_src (2 * d * R)).1 y x)
          _ = 1 := (extSegMat_doubly_stoch hL hd hN hβ P ω s_src (2 * d * R)).2.2 x
      linarith only [hcol, hex_nn, hZ_nn]
  have hexp := cfgExp_mono hβ hN hq0 hq1 hpt
  have hconst_c : cfgExp (L := L) (N := N) (hd := hd) β q
      (fun _ => (Z.card : ℝ) * bt.C_pt * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2)) =
      (Z.card : ℝ) * bt.C_pt * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) := by
    unfold cfgExp; rw [← Finset.sum_mul, sum_cfgMass β q, one_mul]
  rw [cfgExp_add, cfgExp_add, hconst_c, cfgExp_indicator_eq_cfgProb] at hexp
  have hng := cfgProb_not_nashGood_le bt hL hN hβ hq0 hq1 hA_flow hLA hp0 hp_le hBoot_all hSoft x₀ s_src (R := R) (by omega)
  linarith only [hexp, hExit, hng]

/-- Middle-third slice pairing bound for `cfgExp (ipT (extSegMat P s_src (2*d*(R_gap + N)) *ᵥ etaT {x}) g_P)`. -/
private lemma cfgExp_extSegMat_g_le {d L N : ℕ} [NeZero L] (bt : BootToolkit d)
    (hL : Even L) (hN : 0 < N) (hN6 : 6 ∣ N)
    {β q C_D : ℝ} (hβ1 : 1 ≤ β) (hq0 : 0 < q) (hq1 : q < 1)
    (hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ))
    (hp_le : β ^ (-(9 : ℝ) / 10) ≤ bt.fc.p₀_sp) (hCD : 0 < C_D)
    (hBoot_all : ∀ (s : Fin (numLayers d N)) (F : Finset (Tor d L)),
      F.Nonempty → sparseT (3 * (bt.fc.M_sp : ℝ)) F →
      cfgProb (L := L) (N := N) (hd := bt.hd) β q
        (fun ω => F ⊆ blockedEAt hL bt.hd hN s ω) ≤ (β ^ (-(9 : ℝ) / 10)) ^ F.card)
    {P : Finset (VNet d L N)} (hSoft : softPins d L N ⊆ P)
    (s_src s_dst : Fin (numLayers d N)) {R_gap : ℕ} (hR_lt : R_gap < N)
    (hcyc : cycLayer s_src (2 * d * R_gap) = s_dst)
    (x : Tor d L) (hxP : (Sum.inl (s_src, x) : VNet d L N) ∈ P)
    (Z : Finset (Tor d L)) (hZ : Z.Nonempty)
    (hD_le : cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
      dirichletTP hL bt.hd hN β q P s_dst ω
        ((mkKilledDataP hL bt.hd hN (lt_of_lt_of_le zero_lt_one hβ1) hq0 hq1 P s_dst Z hZ ω).f - etaT Z)) ≤
      C_D * β ^ (-(d : ℝ) / 2))
    (hLA2 : 100 * (2 * (max bt.A₀_all bt.C_prop * β) + 1) ≤ (L : ℝ)) :
    let hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
    let A₂ : ℝ := 2 * (max bt.A₀_all bt.C_prop * β)
    let exit₂ : ℝ := 2 * ((2 * Nat.floor A₂ + 1 : ℕ) : ℝ) ^ d * Real.exp (-bt.c_prop * β)
    let p := β ^ (-(9 : ℝ) / 10)
    cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
      ipT (extSegMat hL bt.hd hN β P ω s_src (2 * d * (R_gap + N)) *ᵥ etaT {x})
        ((mkKilledDataP hL bt.hd hN hβpos hq0 hq1 P s_dst Z hZ ω).f - etaT Z)) ≤
    Real.sqrt (12 * bt.fc.C_dual * C_D) * β ^ (-(d : ℝ) / 2) +
      exit₂ +
      11 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
        bt.fc.C_sp * A₂ ^ d * p ^ (2 * d) +
        bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A₂ ^ bt.fc.ξ_sp)) +
      bt.fc.C_dual * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt (C_D * β ^ (-(d : ℝ) / 2) / q) := by
  let hd := bt.hd
  intro hβpos A₂ exit₂ p
  let g : SwCfg d L N hd → Tor d L → ℝ := fun ω =>
    (mkKilledDataP hL hd hN hβpos hq0 hq1 P s_dst Z hZ ω).f - etaT Z
  let A₁ : ℝ := max bt.A₀_all bt.C_prop * β
  let s_b : ℝ := Real.sqrt β
  have hCA1 : 1 ≤ max bt.A₀_all bt.C_prop := le_trans bt.hC_prop (le_max_right _ _)
  have hA₁_prop : bt.C_prop * β ≤ A₁ := mul_le_mul_of_nonneg_right (le_max_right _ _) hβpos.le
  have hA_all : bt.A₀_all ≤ A₂ := by
    have h1 : bt.A₀_all ≤ A₁ := (le_max_left _ _).trans (le_mul_of_one_le_right (by linarith only [hCA1]) hβ1)
    unfold A₂; linarith only [h1, bt.hA₀_all_ge1]
  have hs_ge1 : 1 ≤ s_b := by
    have h1 : (1 : ℝ) = Real.sqrt 1 := by simp
    rw [h1]; exact Real.sqrt_le_sqrt hβ1
  have hs_leA : s_b ≤ A₂ := by
    have hsq : s_b ≤ β := by
      have h1 : s_b ^ 2 ≤ β ^ 2 := by unfold s_b; rw [Real.sq_sqrt hβpos.le]; nlinarith only [hβ1]
      nlinarith only [h1, Real.sqrt_nonneg β, hβ1]
    have h2 : β ≤ A₁ := by unfold A₁; nlinarith only [hCA1, hβ1]
    unfold A₂; linarith only [hsq, h2, hβ1]
  have hp0 : 0 ≤ p := Real.rpow_nonneg hβpos.le _
  obtain ⟨k6, hk6⟩ := hN6
  set M3 : ℕ := N / 3
  have hM3_ge2 : 2 ≤ M3 := by omega
  have hM3_pos : 0 < M3 := by omega
  have hM3_cast : (M3 : ℝ) = (N : ℝ) / 3 := by
    have h3 : 3 * M3 = N := by omega
    have hcast : 3 * (M3 : ℝ) = (N : ℝ) := by exact_mod_cast h3
    linarith only [hcast]
  have hg_bd : ∀ ω v, |g ω v| ≤ 1 := by
    intro ω v
    have hf := (mkKilledDataP hL hd hN hβpos hq0 hq1 P s_dst Z hZ ω).hf_bounds v
    simp only [g, Pi.sub_apply, etaT]; rw [abs_le]; split_ifs <;> constructor <;> linarith only [hf.1, hf.2]
  have hN_norm_le : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => normSqT (g ω)) ≤
      C_D * β ^ (-(d : ℝ) / 2) / q := by
    rw [le_div_iff₀ hq0, mul_comm, ← cfgExp_const_mul]
    refine (cfgExp_mono hβpos hN hq0.le hq1.le (fun ω => ?_)).trans hD_le
    have hsq : normSqT (g ω) = ipT (g ω) (g ω) := by unfold normSqT ipT; simp_rw [sq]
    rw [hsq]
    exact (mkKilledDataP hL hd hN hβpos hq0 hq1 P s_dst Z hZ ω).hD_coercive (g ω)
  let tail : ℝ := cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
    ipT (extSegMat hL hd hN β P ω s_src (2 * d * (R_gap + N)) *ᵥ etaT {x}) (g ω))
  let E_raw : Fin M3 → ℝ := fun u =>
    let r_bwd := M3 + u.val
    cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
      if JumpFreeRound hL hd hN P ω (cycLayer s_dst (2 * d * (N - 1 - r_bwd))) then
        dirAll (blockedAtLayer hL hd hN P (cycLayer s_dst (2 * d * (N - 1 - r_bwd))) ω)
          ((extSegMat hL hd hN β P ω (cycLayer s_dst (2 * d * (N - r_bwd))) (2 * d * r_bwd))ᵀ *ᵥ g ω)
      else 0)
  have hE_nn : ∀ u : Fin M3, 0 ≤ E_raw u := fun u =>
    cfgExp_nonneg hβpos hN hq0.le hq1.le (fun ω => by split_ifs <;> [exact dirAll_nonneg _ _; exact le_rfl])
  have hslice : ∀ u : Fin M3,
      tail ≤ exit₂ +
        11 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
          bt.fc.C_sp * A₂ ^ d * p ^ (2 * d) +
          bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A₂ ^ bt.fc.ξ_sp)) +
        Real.sqrt (bt.fc.C_dual * s_b ^ ((2 : ℝ) - (d : ℝ)) * E_raw u) +
        bt.fc.C_dual * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt (C_D * β ^ (-(d : ℝ) / 2) / q) := by
    intro u
    let r_bwd := M3 + u.val
    let R_fwd := R_gap + N - r_bwd
    have hr_bwd_lt : r_bwd < N := by omega
    have hR_ge : M3 ≤ R_fwd := by dsimp only [R_fwd, r_bwd]; omega
    have hR_ge2 : 2 ≤ R_fwd := by omega
    have hR_le : R_fwd ≤ 2 * N := by dsimp only [R_fwd]; omega
    let s_mid := cycLayer s_src (2 * d * R_fwd)
    let s_blk := cycLayer s_dst (2 * d * (N - 1 - r_bwd))
    have hs_mid_eq : s_mid = cycLayer s_dst (2 * d * (N - r_bwd)) := by
      dsimp only [s_mid]; rw [← hcyc, cycLayer_add_val]
      congr 1
      have : R_fwd = R_gap + (N - r_bwd) := by dsimp only [R_fwd]; omega
      rw [this]; ring
    let Y_raw : SwCfg d L N hd → Tor d L → ℝ := fun ω =>
      (extSegMat hL hd hN β P ω s_mid (2 * d * r_bwd))ᵀ *ᵥ g ω
    have hY_bd : ∀ ω v, |Y_raw ω v| ≤ 1 := by
      intro ω v; simp only [Y_raw, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      calc |∑ w : Tor d L, extSegMat hL hd hN β P ω s_mid (2 * d * r_bwd) w v * g ω w|
          ≤ ∑ w : Tor d L, |extSegMat hL hd hN β P ω s_mid (2 * d * r_bwd) w v * g ω w| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ w : Tor d L, extSegMat hL hd hN β P ω s_mid (2 * d * r_bwd) w v := by
            apply Finset.sum_le_sum; intro w _
            rw [abs_mul, abs_of_nonneg ((extSegMat_doubly_stoch hL hd hN hβpos P ω _ _).1 w v)]
            exact mul_le_of_le_one_right ((extSegMat_doubly_stoch hL hd hN hβpos P ω _ _).1 w v) (hg_bd ω w)
        _ = 1 := (extSegMat_doubly_stoch hL hd hN hβpos P ω _ _).2.2 v
    have hY_norm : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => normSqT (Y_raw ω)) ≤
        C_D * β ^ (-(d : ℝ) / 2) / q :=
      (cfgExp_mono hβpos hN hq0.le hq1.le
        (fun ω => extSegMat_transpose_normSq_le hL hd hN hβpos P ω _ _ (g ω))).trans hN_norm_le
    have hScale : ((R_fwd : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) ≤
        (3 : ℝ) ^ ((d : ℝ) / 2) * s_b ^ (-(d : ℝ)) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hR_cast : (N : ℝ) / 3 ≤ (R_fwd : ℝ) := by rw [← hM3_cast]; exact_mod_cast hR_ge
      have hratio : β / 3 ≤ (R_fwd : ℝ) * β / (N : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hNpos]; nlinarith only [hR_cast, hβpos]
      have hR_pos : (0 : ℝ) < (R_fwd : ℝ) := Nat.cast_pos.mpr (by omega)
      have hneg : -(d : ℝ) / 2 < 0 := by have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd; linarith only [this]
      have h1 : ((R_fwd : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) ≤ (β / 3) ^ (-(d : ℝ) / 2) :=
        (Real.rpow_le_rpow_iff_of_neg (div_pos (mul_pos hR_pos hβpos) hNpos)
          (div_pos hβpos (by norm_num)) hneg).mpr hratio
      have h2 : (β / 3) ^ (-(d : ℝ) / 2) = (3 : ℝ) ^ ((d : ℝ) / 2) * s_b ^ (-(d : ℝ)) := by
        unfold s_b
        rw [Real.div_rpow hβpos.le (by norm_num : (0 : ℝ) ≤ 3), neg_div,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), div_inv_eq_mul, mul_comm,
          Real.sqrt_eq_rpow, ← Real.rpow_mul hβpos.le]
        congr 2; ring
      linarith only [h1, h2]
    have hBlkEq : ∀ ω, JumpFreeRound hL hd hN P ω s_blk →
        blockedAtLayer hL hd hN P s_blk ω = blockedAtLayer hL hd hN P s_mid ω := by
      intro ω hjf
      have hstep := blockedAtLayer_const_of_jumpFreeRound_of hL hd hN hSoft ω s_blk hjf (2 * d) le_rfl
      have hcyc' : cycLayer s_blk (2 * d) = s_mid := by
        rw [hs_mid_eq]; dsimp only [s_blk]; rw [cycLayer_add_val]; congr 1
        have : N - 1 - r_bwd + 1 = N - r_bwd := by omega
        calc 2 * d * (N - 1 - r_bwd) + 2 * d = 2 * d * (N - 1 - r_bwd + 1) := by ring
          _ = 2 * d * (N - r_bwd) := by rw [this]
      rw [hcyc'] at hstep; exact hstep.symm
    have hpair := (cfgExp_slice_pairing bt hL hN hβpos hq0.le hq1.le hN_big hA_all hs_ge1 hs_leA hLA2
      hp0 hp_le hBoot_all hSoft {x} false s_src s_blk hR_ge2 hScale hBlkEq
      (fun ω v hv => by
        rw [Finset.mem_singleton.mp hv]
        simp only [Bool.false_eq_true, ite_false, blockedAtLayer, Finset.mem_filter, Finset.mem_univ, true_and]
        exact blockedSet_disjoint_P hL hd hN P ω hxP)
      (fun x₀ => by
        simpa [A₂, A₁, exit₂] using
          (bt.hExitMulti hL hN hβ1 hq0.le hq1.le P x₀ hA₁_prop s_src 2 hR_le).1)
      Y_raw hY_bd).1
    simp only [Bool.false_eq_true, ite_false, Finset.card_singleton, Nat.cast_one, one_mul,
      one_pow, mul_one] at hpair
    have hE_eq : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        if JumpFreeRound hL hd hN P ω s_blk then
          dirAll (blockedAtLayer hL hd hN P s_blk ω) (Y_raw ω)
        else 0) = E_raw u := by
      dsimp only [E_raw, Y_raw]; rw [hs_mid_eq]
    have htail_eq : tail = cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        ipT (extSegMat hL hd hN β P ω s_src (2 * d * R_fwd) *ᵥ etaT {x}) (Y_raw ω)) := by
      unfold tail cfgExp; apply Finset.sum_congr rfl; intro ω _; congr 1
      dsimp only [Y_raw]
      have hseg : extSegMat hL hd hN β P ω s_src (2 * d * (R_gap + N)) =
          extSegMat hL hd hN β P ω s_mid (2 * d * r_bwd) *
            extSegMat hL hd hN β P ω s_src (2 * d * R_fwd) := by
        rw [extSegMat_add]; congr 1
        have : R_fwd + r_bwd = R_gap + N := by dsimp only [R_fwd]; omega
        calc 2 * d * (R_gap + N) = 2 * d * (R_fwd + r_bwd) := by rw [this]
          _ = 2 * d * R_fwd + 2 * d * r_bwd := by ring
      rw [hseg, ipT_mul_left]
    have hex_eq : (2 : ℝ) * (2 * (Nat.floor (2 * (max bt.A₀_all bt.C_prop * β)) : ℝ) + 1) ^ d *
        Real.exp (-(bt.c_prop * β)) = exit₂ := by
      unfold exit₂ A₂; push_cast; rw [neg_mul]
    rw [hE_eq, hex_eq] at hpair
    rw [htail_eq]
    have hterm3 : bt.fc.C_dual * (L : ℝ) ^ (-(d : ℝ) / 2) *
        Real.sqrt (cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => normSqT (Y_raw ω))) ≤
        bt.fc.C_dual * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt (C_D * β ^ (-(d : ℝ) / 2) / q) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hY_norm)
        (mul_nonneg bt.fc.hC_dual.le (Real.rpow_nonneg (Nat.cast_nonneg L) _))
    linarith only [hpair, hterm3]
  have hsum_E : (β / (N : ℝ)) * ∑ u : Fin M3, E_raw u ≤ 4 * C_D * β ^ (-(d : ℝ) / 2) := by
    let emb : Fin M3 → Fin N := fun u => ⟨M3 + u.val, by omega⟩
    have hemb_inj : Function.Injective emb := fun a b h => by
      have := congrArg Fin.val h; dsimp only [emb] at this; exact Fin.ext (by omega)
    have hpt : ∀ ω : SwCfg d L N hd,
        (β / (N : ℝ)) * ∑ u : Fin M3,
          (if JumpFreeRound hL hd hN P ω (cycLayer s_dst (2 * d * (N - 1 - (M3 + u.val)))) then
            dirAll (blockedAtLayer hL hd hN P (cycLayer s_dst (2 * d * (N - 1 - (M3 + u.val)))) ω)
              ((extSegMat hL hd hN β P ω (cycLayer s_dst (2 * d * (N - (M3 + u.val)))) (2 * d * (M3 + u.val)))ᵀ *ᵥ g ω)
          else 0) ≤ 4 * dirichletTP hL hd hN β q P s_dst ω (g ω) := by
      intro ω
      refine le_trans ?_ (sum_jumpFree_dirAll_bwd_le_dirichletTP hL hd hN hβpos hq0.le hq1.le hN_big hSoft s_dst ω (g ω))
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hsub_eq : ∑ u : Fin M3,
          (if JumpFreeRound hL hd hN P ω (cycLayer s_dst (2 * d * (N - 1 - (M3 + u.val)))) then
            dirAll (blockedAtLayer hL hd hN P (cycLayer s_dst (2 * d * (N - 1 - (M3 + u.val)))) ω)
              ((extSegMat hL hd hN β P ω (cycLayer s_dst (2 * d * (N - (M3 + u.val)))) (2 * d * (M3 + u.val)))ᵀ *ᵥ g ω)
          else 0) =
          ∑ r ∈ Finset.univ.image emb,
          (if JumpFreeRound hL hd hN P ω (cycLayer s_dst (2 * d * (N - 1 - r.val))) then
            dirAll (blockedAtLayer hL hd hN P (cycLayer s_dst (2 * d * (N - 1 - r.val))) ω)
              ((extSegMat hL hd hN β P ω (cycLayer s_dst (2 * d * (N - r.val))) (2 * d * r.val))ᵀ *ᵥ g ω)
          else 0) :=
        (Finset.sum_image (f := fun r : Fin N =>
          if JumpFreeRound hL hd hN P ω (cycLayer s_dst (2 * d * (N - 1 - r.val))) then
            dirAll (blockedAtLayer hL hd hN P (cycLayer s_dst (2 * d * (N - 1 - r.val))) ω)
              ((extSegMat hL hd hN β P ω (cycLayer s_dst (2 * d * (N - r.val))) (2 * d * r.val))ᵀ *ᵥ g ω)
          else 0) (fun a _ b _ h => hemb_inj h)).symm
      rw [hsub_eq]
      exact Finset.sum_le_univ_sum_of_nonneg (fun r => by split_ifs <;> [exact dirAll_nonneg _ _; exact le_rfl])
    have hExp := cfgExp_mono hβpos hN hq0.le hq1.le hpt
    rw [cfgExp_const_mul, cfgExp_const_mul, cfgExp_sum_fin] at hExp
    have h4 : 4 * cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => dirichletTP hL hd hN β q P s_dst ω (g ω)) ≤
        4 * (C_D * β ^ (-(d : ℝ) / 2)) := mul_le_mul_of_nonneg_left hD_le (by norm_num)
    have hE_eq' : (∑ u : Fin M3, E_raw u) =
        ∑ i : Fin M3, cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
          if JumpFreeRound hL hd hN P ω (cycLayer s_dst (2 * d * (N - 1 - (M3 + i.val)))) then
            dirAll (blockedAtLayer hL hd hN P (cycLayer s_dst (2 * d * (N - 1 - (M3 + i.val)))) ω)
              ((extSegMat hL hd hN β P ω (cycLayer s_dst (2 * d * (N - (M3 + i.val)))) (2 * d * (M3 + i.val)))ᵀ *ᵥ g ω)
          else 0) := rfl
    rw [hE_eq']; nlinarith only [hExp, h4]
  have hM3_posR : (0 : ℝ) < (M3 : ℝ) := Nat.cast_pos.mpr hM3_pos
  have havg_E : (∑ u : Fin M3, E_raw u) / (M3 : ℝ) ≤ 12 * C_D * β ^ (-(d : ℝ) / 2) / β := by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [hM3_cast, div_div_eq_mul_div, div_le_div_iff₀ hNpos hβpos]
    have hmul := (mul_le_mul_iff_right₀ hNpos).mpr hsum_E
    have h1 : (β / (N : ℝ)) * (∑ u : Fin M3, E_raw u) * (N : ℝ) = β * ∑ u : Fin M3, E_raw u := by field_simp
    nlinarith only [hmul, h1]
  let a_c : ℝ := bt.fc.C_dual * s_b ^ ((2 : ℝ) - (d : ℝ))
  have ha_nn : 0 ≤ a_c := mul_nonneg bt.fc.hC_dual.le (Real.rpow_nonneg (by linarith only [hs_ge1]) _)
  have havg_sqrt : (∑ u : Fin M3, Real.sqrt (a_c * E_raw u)) / (M3 : ℝ) ≤
      Real.sqrt (12 * bt.fc.C_dual * C_D) * β ^ (-(d : ℝ) / 2) := by
    have hcs : (∑ u : Fin M3, (1 : ℝ) * Real.sqrt (a_c * E_raw u)) ^ 2 ≤
        (∑ _u : Fin M3, (1 : ℝ) ^ 2) * ∑ u : Fin M3, (Real.sqrt (a_c * E_raw u)) ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    have hsq_eq : ∑ u : Fin M3, (Real.sqrt (a_c * E_raw u)) ^ 2 = a_c * ∑ u : Fin M3, E_raw u := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _
      exact Real.sq_sqrt (mul_nonneg ha_nn (hE_nn u))
    rw [hsq_eq] at hcs
    have hdiv_sq : ((∑ u : Fin M3, Real.sqrt (a_c * E_raw u)) / (M3 : ℝ)) ^ 2 ≤
        a_c * ((∑ u : Fin M3, E_raw u) / (M3 : ℝ)) := by
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos hM3_posR)]
      have h1 : a_c * ((∑ u : Fin M3, E_raw u) / (M3 : ℝ)) * (M3 : ℝ) ^ 2 =
          (M3 : ℝ) * (a_c * ∑ u : Fin M3, E_raw u) := by field_simp
      linarith only [hcs, h1]
    have hprod_le : a_c * ((∑ u : Fin M3, E_raw u) / (M3 : ℝ)) ≤
        (Real.sqrt (12 * bt.fc.C_dual * C_D) * β ^ (-(d : ℝ) / 2)) ^ 2 := by
      have h1 : a_c * ((∑ u : Fin M3, E_raw u) / (M3 : ℝ)) ≤
          a_c * (12 * C_D * β ^ (-(d : ℝ) / 2) / β) := mul_le_mul_of_nonneg_left havg_E ha_nn
      have h2 : a_c * (12 * C_D * β ^ (-(d : ℝ) / 2) / β) =
          (Real.sqrt (12 * bt.fc.C_dual * C_D) * β ^ (-(d : ℝ) / 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by have := bt.fc.hC_dual; positivity)]
        unfold a_c s_b
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hβpos.le]
        have hβ_sq : (β ^ (-(d : ℝ) / 2)) ^ 2 = β ^ (-(d : ℝ)) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hβpos.le]; congr 1; push_cast; ring
        have hβ_comb : β ^ ((1 / 2 : ℝ) * (2 - (d : ℝ))) * (β ^ (-(d : ℝ) / 2) / β) = β ^ (-(d : ℝ)) := by
          rw [div_eq_mul_inv (β ^ (-(d : ℝ) / 2)) β, ← Real.rpow_neg_one β,
            ← Real.rpow_add hβpos, ← Real.rpow_add hβpos]
          congr 1; ring
        rw [hβ_sq]
        calc bt.fc.C_dual * β ^ ((1 / 2 : ℝ) * (2 - (d : ℝ))) * (12 * C_D * β ^ (-(d : ℝ) / 2) / β)
            = 12 * bt.fc.C_dual * C_D * (β ^ ((1 / 2 : ℝ) * (2 - (d : ℝ))) * (β ^ (-(d : ℝ) / 2) / β)) := by ring
          _ = 12 * bt.fc.C_dual * C_D * β ^ (-(d : ℝ)) := by rw [hβ_comb]
      linarith only [h1, h2]
    have hRHS_nn : 0 ≤ Real.sqrt (12 * bt.fc.C_dual * C_D) * β ^ (-(d : ℝ) / 2) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hβpos.le _)
    have hsq_le : ((∑ u : Fin M3, Real.sqrt (a_c * E_raw u)) / (M3 : ℝ)) ^ 2 ≤
        (Real.sqrt (12 * bt.fc.C_dual * C_D) * β ^ (-(d : ℝ) / 2)) ^ 2 :=
      hdiv_sq.trans hprod_le
    have hLHS_nn : 0 ≤ (∑ u : Fin M3, Real.sqrt (a_c * E_raw u)) / (M3 : ℝ) :=
      div_nonneg (Finset.sum_nonneg (fun u _ => Real.sqrt_nonneg (a_c * E_raw u))) hM3_posR.le
    nlinarith only [hsq_le, hRHS_nn, hLHS_nn]
  have hsum_slice := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M3))) (fun u _ => hslice u)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum_slice
  have hdiv := div_le_div_of_nonneg_right hsum_slice hM3_posR.le
  have hdiv_lhs : (M3 : ℝ) * tail / (M3 : ℝ) = tail := mul_div_cancel_left₀ tail hM3_posR.ne'
  have hdiv_rhs : ((M3 : ℝ) * exit₂ +
      (M3 : ℝ) * (11 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
        bt.fc.C_sp * A₂ ^ d * p ^ (2 * d) +
        bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A₂ ^ bt.fc.ξ_sp))) +
      ∑ u : Fin M3, Real.sqrt (a_c * E_raw u) +
      (M3 : ℝ) * (bt.fc.C_dual * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt (C_D * β ^ (-(d : ℝ) / 2) / q))) /
      (M3 : ℝ) =
      exit₂ +
      11 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
        bt.fc.C_sp * A₂ ^ d * p ^ (2 * d) +
        bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A₂ ^ bt.fc.ξ_sp)) +
      (∑ u : Fin M3, Real.sqrt (a_c * E_raw u)) / (M3 : ℝ) +
      bt.fc.C_dual * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt (C_D * β ^ (-(d : ℝ) / 2) / q) := by
    have hne := hM3_posR.ne'; field_simp
  rw [hdiv_lhs, hdiv_rhs] at hdiv
  linarith only [hdiv, havg_sqrt]

/-- Cross-slice single-pin hitting probability bound:
If `s_src ≠ s_dst` with forward round distance `R_gap` satisfying `h / 2 ≤ R_gap * β / N`,
then `P(nextPinV P (s_src, x) ∈ testPins s_dst Z) ≤ C_cross * h ^ (-d / 2)`. -/
theorem cross_slice_hit_bound {d : ℕ} (hd3 : 3 ≤ d) (m : ℕ) (bt : BootToolkit d)
    {C₁ : ℝ} (hC₁ : 0 < C₁) :
    ∃ C_cross : ℝ, 0 < C_cross ∧
      ∀ {L N : ℕ} [NeZero L] (hL : Even L) (hN : 0 < N), 6 ∣ N →
        ∀ {β h q : ℝ} (hβ1 : 1 ≤ β) (hh1 : 1 ≤ h) (hhβ : h ≤ β)
        (hq0 : 0 < q) (hq1 : q < 1),
        max (8 * (d : ℝ) * β) ((d : ℝ) * (L : ℝ) ^ d * β * β ^ d) ≤ (N : ℝ) →
        β ^ (-(9 : ℝ) / 10) ≤ bt.fc.p₀_sp →
        100 * (2 * (max bt.A₀_all bt.C_prop * β) + 1) ≤ (L : ℝ) →
        β ^ d / q ≤ (L : ℝ) →
        (∀ (s : Fin (numLayers d N)) (F : Finset (Tor d L)),
          F.Nonempty → sparseT (3 * (bt.fc.M_sp : ℝ)) F →
          cfgProb (L := L) (N := N) (hd := bt.hd) β q
            (fun ω => F ⊆ blockedEAt hL bt.hd hN s ω) ≤ (β ^ (-(9 : ℝ) / 10)) ^ F.card) →
        ∀ {P : Finset (VNet d L N)} (hSoft : softPins d L N ⊆ P)
          (s_src s_dst : Fin (numLayers d N)) (hne : s_src ≠ s_dst)
          {R_gap : ℕ} (hR2 : 2 ≤ R_gap) (hR_lt : R_gap < N)
          (hcyc : cycLayer s_src (2 * d * R_gap) = s_dst)
          (hR_h : h / 2 ≤ (R_gap : ℝ) * β / (N : ℝ))
          (x : Tor d L) (hxP : (Sum.inl (s_src, x) : VNet d L N) ∈ P)
          (Z : Finset (Tor d L)) (hZ : Z.Nonempty) (hZm : Z.card ≤ m + 2)
          (hZP : testPins s_dst Z ⊆ P),
        cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
          dirichletTP hL bt.hd hN β q P s_dst ω
            ((mkKilledDataP hL bt.hd hN (lt_of_lt_of_le zero_lt_one hβ1) hq0 hq1 P s_dst Z hZ ω).f - etaT Z)) ≤
          2 * C₁ * ((m + 2 : ℝ) ^ 2) * β ^ (-(d : ℝ) / 2) →
        cfgProb (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
          nextPinV hL bt.hd hN P ω (Sum.inl (s_src, x)) ∈ testPins s_dst Z) ≤
          C_cross * h ^ (-(d : ℝ) / 2) := by
  let hd := bt.hd
  let C_A : ℝ := max bt.A₀_all bt.C_prop
  have hCA1 : 1 ≤ C_A := le_trans bt.hC_prop (le_max_right _ _)
  let C_D : ℝ := 2 * C₁ * ((m + 2 : ℝ) ^ 2)
  have hCD_pos : 0 < C_D := by unfold C_D; positivity
  obtain ⟨C_e1, hCe1, he1⟩ := exists_C_exp_neg_rpow_le bt.hc_prop zero_lt_one (show 0 ≤ (d : ℝ) / 2 by positivity)
  obtain ⟨C_e2, hCe2, he2⟩ := exists_C_exp_neg_rpow_le bt.hc_prop zero_lt_one (show 0 ≤ (3 * (d : ℝ)) / 2 by positivity)
  have hc_sp2 : 0 < bt.fc.c_sp * (2 * C_A) ^ bt.fc.ξ_sp :=
    mul_pos bt.fc.hc_sp (Real.rpow_pos_of_pos (by linarith only [hCA1]) _)
  obtain ⟨C_sp_e, hCspe, hspe⟩ := exists_C_exp_neg_rpow_le hc_sp2 bt.fc.hξ_sp (show 0 ≤ (d : ℝ) / 2 by positivity)
  let C_err : ℝ := 1 + bt.fc.C_sp * (2 * C_A) ^ d + bt.fc.C_sp * C_sp_e
  let C_exit2 : ℝ := 2 * (5 * C_A) ^ d * C_e2
  let C_cross : ℝ :=
    ((m + 2 : ℝ) * bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2) + C_e1 + 10 * C_err) +
    ((m + 2 : ℝ) * bt.C_pt + C_exit2 + 10 * C_err) +
    (Real.sqrt (12 * bt.fc.C_dual * C_D) + C_exit2 + 11 * C_err + bt.fc.C_dual * Real.sqrt C_D)
  have hCcross_pos : 0 < C_cross := by
    have h1 := bt.hC_pt; have h2 := bt.fc.hC_sp; have h3 := bt.fc.hC_dual
    unfold C_cross C_err C_exit2; positivity
  refine ⟨C_cross, hCcross_pos, ?_⟩
  intro L N _ hL hN hN6 β h q hβ1 hh1 hhβ hq0 hq1 hN_ge hp_le hLA2 hLq hBoot_all P hSoft
    s_src s_dst hne R_gap hR2 hR_lt hcyc hR_h x hxP Z hZ hZm hZP hD_le
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hhpos : 0 < h := lt_of_lt_of_le zero_lt_one hh1
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  have hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ) := (le_max_left _ _).trans hN_ge
  have hN_huge : (d : ℝ) * (L : ℝ) ^ d * β * β ^ d ≤ (N : ℝ) := (le_max_right _ _).trans hN_ge
  have hβ_le_h : β ^ (-(d : ℝ) / 2) ≤ h ^ (-(d : ℝ) / 2) :=
    (Real.rpow_le_rpow_iff_of_neg hβpos hhpos (by linarith only [hdR] : -(d : ℝ) / 2 < 0)).mpr hhβ
  let A₁ : ℝ := C_A * β
  let A₂ : ℝ := 2 * A₁
  have hA₁_all : bt.A₀_all ≤ A₁ :=
    (le_max_left _ _).trans (le_mul_of_one_le_right (by linarith only [hCA1]) hβ1)
  have hA₂_all : bt.A₀_all ≤ A₂ := by
    have := bt.hA₀_all_ge1; unfold A₂; linarith only [hA₁_all, this]
  have hA₁_prop : bt.C_prop * β ≤ A₁ := mul_le_mul_of_nonneg_right (le_max_right _ _) hβpos.le
  have hLA1 : 100 * (A₁ + 1) ≤ (L : ℝ) := by
    have hA1_nn : 0 ≤ A₁ := by unfold A₁; positivity
    have : A₁ ≤ A₂ := by unfold A₂; linarith only [hA1_nn]
    linarith only [hLA2, this]
  let p := β ^ (-(9 : ℝ) / 10)
  have hp0 : 0 ≤ p := Real.rpow_nonneg hβpos.le _
  -- Step 1: Schur upper bound + `wLayerOfP ≤ ipT (R_gap δ_x) kd.f`:
  have h1 := single_hit_le_cfgExp_wLayerP hL hd hN hβpos hq0 hq1 hSoft s_dst Z hZP hZ s_src x hxP hne
  let kd := fun ω => mkKilledDataP hL hd hN hβpos hq0 hq1 P s_dst Z hZ ω
  let g := fun ω => (kd ω).f - etaT Z
  have h2 : cfgExp (L := L) (N := N) (hd := hd) β q
      (fun ω => wLayerOfP hL hd hN β q P ω s_dst (kd ω).f s_src x) ≤
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        ipT (extSegMat hL hd hN β P ω s_src (2 * d * R_gap) *ᵥ etaT {x}) (etaT Z) +
        ipT (extSegMat hL hd hN β P ω s_src (2 * d * (R_gap + N)) *ᵥ etaT {x}) (etaT Z) +
        ipT (extSegMat hL hd hN β P ω s_src (2 * d * (R_gap + N)) *ᵥ etaT {x}) (g ω)) := by
    apply cfgExp_mono hβpos hN hq0.le hq1.le; intro ω
    have hw := wLayerOfP_le_ipT_extSegMat hL hd hN hβpos hq0.le hq1.le P ω s_src s_dst
      (by omega) hR_lt hcyc (fun z => ((kd ω).hf_bounds z).1) x
    have hf_split : (kd ω).f = etaT Z + g ω := by funext z; simp [g]
    have hip_split : ∀ v : Tor d L → ℝ, ipT v (kd ω).f = ipT v (etaT Z) + ipT v (g ω) := fun v => by
      rw [hf_split]; unfold ipT; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    have hg_le : ∀ z : Tor d L, g ω z ≤ ((KextP hL hd hN β P s_dst ω)ᵀ *ᵥ (kd ω).f) z := by
      intro z
      have hK_nn : 0 ≤ ((KextP hL hd hN β P s_dst ω)ᵀ *ᵥ (kd ω).f) z := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        exact Finset.sum_nonneg (fun y _ =>
          mul_nonneg ((KextP_doubly_stoch hL hd hN hβpos P s_dst ω).1 y z) ((kd ω).hf_bounds y).1)
      by_cases hz : z ∈ Z
      · have : g ω z = 0 := by simp [g, etaT, hz, (kd ω).hf_on_T z hz]
        linarith only [this, hK_nn]
      · have hgz : g ω z = ((UextP hL hd hN β q P s_dst ω)ᵀ *ᵥ (kd ω).f) z := by
          simp only [g, Pi.sub_apply, etaT, hz, ite_false, sub_zero]
          exact (kd ω).hf_off_T z hz
        rw [hgz]
        have hUeq : ((UextP hL hd hN β q P s_dst ω)ᵀ *ᵥ (kd ω).f) z =
            (1 - q) * ((KextP hL hd hN β P s_dst ω)ᵀ *ᵥ (kd ω).f) z := by
          unfold UextP; simp [Matrix.transpose_smul, Matrix.smul_mulVec]
        rw [hUeq]; nlinarith only [hq0, hq1, hK_nn]
    have hv_nn : ∀ z : Tor d L, 0 ≤ (extSegMat hL hd hN β P ω s_src (2 * d * R_gap) *ᵥ etaT {x}) z := by
      intro z; simp only [Matrix.mulVec, dotProduct, etaT]
      exact Finset.sum_nonneg (fun y _ => mul_nonneg
        ((extSegMat_doubly_stoch hL hd hN hβpos P ω s_src (2 * d * R_gap)).1 z y)
        (by split_ifs <;> norm_num))
    have hstep_g : ipT (extSegMat hL hd hN β P ω s_src (2 * d * R_gap) *ᵥ etaT {x}) (g ω) ≤
        ipT (extSegMat hL hd hN β P ω s_src (2 * d * (R_gap + N)) *ᵥ etaT {x}) (kd ω).f := by
      have h1' : ipT (extSegMat hL hd hN β P ω s_src (2 * d * R_gap) *ᵥ etaT {x}) (g ω) ≤
          ipT (extSegMat hL hd hN β P ω s_src (2 * d * R_gap) *ᵥ etaT {x})
            ((KextP hL hd hN β P s_dst ω)ᵀ *ᵥ (kd ω).f) :=
        Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (hg_le z) (hv_nn z))
      have h2' : ipT (extSegMat hL hd hN β P ω s_src (2 * d * R_gap) *ᵥ etaT {x})
            ((KextP hL hd hN β P s_dst ω)ᵀ *ᵥ (kd ω).f) =
          ipT (extSegMat hL hd hN β P ω s_src (2 * d * (R_gap + N)) *ᵥ etaT {x}) (kd ω).f := by
        rw [← ipT_mul_left]; congr 2
        unfold KextP; rw [← hcyc, extSegMat_add]; congr 1
        unfold numLayers; ring
      linarith only [h1', h2']
    rw [hip_split] at hw hstep_g
    linarith only [hw, hstep_g]
  -- Step 2: Error bounds for `C_err`, `exit₂`, and `L^(-d/2) / √q` (all using `A₂`):
  have herr_le : (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
      bt.fc.C_sp * A₂ ^ d * p ^ (2 * d) +
      bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A₂ ^ bt.fc.ξ_sp) ≤
      C_err * β ^ (-(d : ℝ) / 2) := by
    have h1' : (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) ≤ 1 * β ^ (-(d : ℝ) / 2) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hdiv : (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) ≤ β ^ (-(d : ℝ)) := by
        rw [div_le_iff₀ hNpos, Real.rpow_neg hβpos.le, Real.rpow_natCast,
          mul_comm ((β ^ d)⁻¹), ← div_eq_mul_inv, le_div_iff₀ (pow_pos hβpos d)]
        exact hN_huge
      have hpow : β ^ (-(d : ℝ)) ≤ β ^ (-(d : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hdR])
      linarith only [hdiv, hpow]
    have h2' : bt.fc.C_sp * A₂ ^ d * p ^ (2 * d) ≤ bt.fc.C_sp * (2 * C_A) ^ d * β ^ (-(d : ℝ) / 2) := by
      have hA_pow : A₂ ^ d = (2 * C_A) ^ d * β ^ (d : ℝ) := by
        unfold A₂ A₁; rw [← mul_assoc, mul_pow, Real.rpow_natCast]
      have hp2d : p ^ (2 * d) = β ^ (-9 * (d : ℝ) / 5) := by
        unfold p; rw [← Real.rpow_natCast _ (2 * d), ← Real.rpow_mul hβpos.le]; congr 1; push_cast; ring
      have hcomb : β ^ (d : ℝ) * β ^ (-9 * (d : ℝ) / 5) ≤ β ^ (-(d : ℝ) / 2) := by
        rw [← Real.rpow_add hβpos]
        exact Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hdR])
      rw [hA_pow, hp2d]
      calc bt.fc.C_sp * ((2 * C_A) ^ d * β ^ (d : ℝ)) * β ^ (-9 * (d : ℝ) / 5)
          = bt.fc.C_sp * (2 * C_A) ^ d * (β ^ (d : ℝ) * β ^ (-9 * (d : ℝ) / 5)) := by ring
        _ ≤ bt.fc.C_sp * (2 * C_A) ^ d * β ^ (-(d : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left hcomb (by have := bt.fc.hC_sp.le; positivity)
    have h3' : bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A₂ ^ bt.fc.ξ_sp) ≤
        bt.fc.C_sp * C_sp_e * β ^ (-(d : ℝ) / 2) := by
      have hmul : -bt.fc.c_sp * A₂ ^ bt.fc.ξ_sp =
          -(bt.fc.c_sp * (2 * C_A) ^ bt.fc.ξ_sp) * β ^ bt.fc.ξ_sp := by
        unfold A₂ A₁; rw [← mul_assoc, Real.mul_rpow (by linarith only [hCA1]) hβpos.le]; ring
      rw [hmul]
      have hsp := hspe β hβ1
      rw [← neg_div] at hsp
      calc bt.fc.C_sp * Real.exp (-(bt.fc.c_sp * (2 * C_A) ^ bt.fc.ξ_sp) * β ^ bt.fc.ξ_sp)
          ≤ bt.fc.C_sp * (C_sp_e * β ^ (-(d : ℝ) / 2)) := mul_le_mul_of_nonneg_left hsp bt.fc.hC_sp.le
        _ = bt.fc.C_sp * C_sp_e * β ^ (-(d : ℝ) / 2) := by ring
    unfold C_err; linarith only [h1', h2', h3']
  have hexit1_le : Real.exp (-bt.c_prop * β) ≤ C_e1 * β ^ (-(d : ℝ) / 2) := by
    have h' := he1 β hβ1; simpa [Real.rpow_one, neg_div, neg_mul] using h'
  have hexit2_le : 2 * ((2 * Nat.floor A₂ + 1 : ℕ) : ℝ) ^ d * Real.exp (-bt.c_prop * β) ≤
      C_exit2 * β ^ (-(d : ℝ) / 2) := by
    have hfl : ((2 * Nat.floor A₂ + 1 : ℕ) : ℝ) ≤ 5 * C_A * β := by
      have hA2_nn : 0 ≤ A₂ := by unfold A₂ A₁; positivity
      have h1' : (Nat.floor A₂ : ℝ) ≤ A₂ := Nat.floor_le hA2_nn
      push_cast; unfold A₂ A₁ at h1' ⊢
      have : (1 : ℝ) ≤ C_A * β := by nlinarith only [hCA1, hβ1]
      linarith only [h1', this]
    have hpow : ((2 * Nat.floor A₂ + 1 : ℕ) : ℝ) ^ d ≤ (5 * C_A) ^ d * β ^ (d : ℝ) := by
      calc ((2 * Nat.floor A₂ + 1 : ℕ) : ℝ) ^ d ≤ (5 * C_A * β) ^ d :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hfl d
        _ = (5 * C_A) ^ d * β ^ (d : ℝ) := by rw [mul_pow, Real.rpow_natCast]
    have hex' : Real.exp (-bt.c_prop * β) ≤ C_e2 * β ^ (-(3 * (d : ℝ) / 2)) := by
      have h' := he2 β hβ1; simpa [Real.rpow_one, neg_mul] using h'
    have hcomb : β ^ (d : ℝ) * β ^ (-(3 * (d : ℝ) / 2)) = β ^ (-(d : ℝ) / 2) := by
      rw [← Real.rpow_add hβpos]; congr 1; ring
    calc 2 * ((2 * Nat.floor A₂ + 1 : ℕ) : ℝ) ^ d * Real.exp (-bt.c_prop * β)
        ≤ 2 * ((5 * C_A) ^ d * β ^ (d : ℝ)) * (C_e2 * β ^ (-(3 * (d : ℝ) / 2))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow (by norm_num)) hex'
            (Real.exp_pos _).le (by positivity)
      _ = C_exit2 * (β ^ (d : ℝ) * β ^ (-(3 * (d : ℝ) / 2))) := by unfold C_exit2; ring
      _ = C_exit2 * β ^ (-(d : ℝ) / 2) := by rw [hcomb]
  have hLq_term : bt.fc.C_dual * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt (C_D * β ^ (-(d : ℝ) / 2) / q) ≤
      bt.fc.C_dual * Real.sqrt C_D * β ^ (-(d : ℝ) / 2) := by
    have hLpos : (0 : ℝ) < (L : ℝ) := by
      have : 1 ≤ max bt.A₀_all bt.C_prop := hCA1
      nlinarith only [hLA2, this, hβ1]
    have h1' : (L : ℝ) ^ (-(d : ℝ) / 2) / Real.sqrt q ≤ β ^ (-(d : ℝ) / 2) := by
      have hLge : β ^ (d : ℝ) / q ≤ (L : ℝ) := by rwa [Real.rpow_natCast]
      have hL_ge_βq : β ^ d ≤ (L : ℝ) * q := (div_le_iff₀ hq0).mp hLq
      have hL_d_ge : β ^ d * q ≤ (L : ℝ) ^ d * q := by
        have hβL : β ≤ (L : ℝ) := by
          have h1'' : β ^ d ≤ β ^ d / q := le_div_self (pow_pos hβpos d).le hq0 hq1.le
          have h2'' : β ≤ β ^ d := le_self_pow₀ hβ1 (by omega)
          linarith only [h1'', h2'', hLq]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hβpos.le hβL d) hq0.le
      -- Actually `L ≥ β^d / q` implies `L^d * q ≥ (β^d / q)^d * q = β^(d^2) * q^(1-d) ≥ β^d` (since `q < 1`, `d ≥ 3`)!
      have hLd_q : β ^ d ≤ (L : ℝ) ^ d * q := by
        have hpow_q : (β ^ d / q) ^ d ≤ (L : ℝ) ^ d := pow_le_pow_left₀ (by positivity) hLq d
        have hq_le1 : q ^ (d - 1) ≤ 1 := pow_le_one₀ hq0.le hq1.le
        have hβ_pow : β ^ d ≤ (β ^ d) ^ d := le_self_pow₀ (one_le_pow₀ hβ1) (by omega)
        have hmul_q : (β ^ d / q) ^ d * q = (β ^ d) ^ d / q ^ (d - 1) := by
          rw [div_pow, div_mul_eq_mul_div]
          have hqd : q ^ d = q ^ (d - 1) * q := by
            conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
          rw [hqd, mul_div_mul_right _ _ hq0.ne']
        have hdiv_ge : (β ^ d) ^ d ≤ (β ^ d) ^ d / q ^ (d - 1) :=
          le_div_self (pow_nonneg (pow_nonneg hβpos.le d) d) (pow_pos hq0 _) hq_le1
        have hmul_L := mul_le_mul_of_nonneg_right hpow_q hq0.le
        rw [hmul_q] at hmul_L
        linarith only [hβ_pow, hdiv_ge, hmul_L]
      have hsq_le : ((L : ℝ) ^ (-(d : ℝ) / 2) / Real.sqrt q) ^ 2 ≤ (β ^ (-(d : ℝ) / 2)) ^ 2 := by
        rw [div_pow, Real.sq_sqrt hq0.le, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hLpos.le,
          ← Real.rpow_natCast _ 2, ← Real.rpow_mul hβpos.le]
        have hnegL : (-(d : ℝ) / 2) * (2 : ℕ) = -(d : ℝ) := by push_cast; ring
        rw [hnegL, Real.rpow_neg hLpos.le, Real.rpow_neg hβpos.le, Real.rpow_natCast,
          Real.rpow_natCast, div_eq_mul_inv, ← mul_inv, inv_eq_one_div, inv_eq_one_div,
          div_le_div_iff₀ (mul_pos (pow_pos hLpos d) hq0) (pow_pos hβpos d), one_mul, one_mul]
        exact hLd_q
      have hLHS_nn : 0 ≤ (L : ℝ) ^ (-(d : ℝ) / 2) / Real.sqrt q :=
        div_nonneg (Real.rpow_nonneg hLpos.le _) (Real.sqrt_nonneg _)
      have hRHS_nn : 0 ≤ β ^ (-(d : ℝ) / 2) := Real.rpow_nonneg hβpos.le _
      nlinarith only [hsq_le, hLHS_nn, hRHS_nn]
    have hsqrt_split : Real.sqrt (C_D * β ^ (-(d : ℝ) / 2) / q) =
        Real.sqrt C_D * Real.sqrt (β ^ (-(d : ℝ) / 2)) / Real.sqrt q := by
      rw [Real.sqrt_div (mul_nonneg hCD_pos.le (Real.rpow_nonneg hβpos.le _)),
        Real.sqrt_mul hCD_pos.le]
    have hβ_sqrt_le1 : Real.sqrt (β ^ (-(d : ℝ) / 2)) ≤ 1 := by
      have hle1 : β ^ (-(d : ℝ) / 2) ≤ 1 :=
        (Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hdR] : -(d : ℝ) / 2 ≤ 0)).trans (by simp)
      simpa using Real.sqrt_le_sqrt hle1
    rw [hsqrt_split]
    calc bt.fc.C_dual * (L : ℝ) ^ (-(d : ℝ) / 2) * (Real.sqrt C_D * Real.sqrt (β ^ (-(d : ℝ) / 2)) / Real.sqrt q)
        = bt.fc.C_dual * Real.sqrt C_D * Real.sqrt (β ^ (-(d : ℝ) / 2)) *
            ((L : ℝ) ^ (-(d : ℝ) / 2) / Real.sqrt q) := by ring
      _ ≤ bt.fc.C_dual * Real.sqrt C_D * 1 * β ^ (-(d : ℝ) / 2) := by
          apply mul_le_mul _ h1' (div_nonneg (Real.rpow_nonneg hLpos.le _) (Real.sqrt_nonneg _))
            (by have := bt.fc.hC_dual.le; positivity)
          exact mul_le_mul_of_nonneg_left hβ_sqrt_le1 (by have := bt.fc.hC_dual.le; positivity)
      _ = bt.fc.C_dual * Real.sqrt C_D * β ^ (-(d : ℝ) / 2) := by ring
  -- Step 3: Bound the three terms using `cfgExp_extSegMat_eta_le` (twice) and `cfgExp_extSegMat_g_le`:
  have hZcard : (Z.card : ℝ) ≤ (m + 2 : ℝ) := by exact_mod_cast hZm
  have hA₂_prop : bt.C_prop * β ≤ A₂ := by
    have : 0 ≤ A₁ := by unfold A₁; positivity
    unfold A₂; linarith only [hA₁_prop, this]
  have hTerm1 : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
      ipT (extSegMat hL hd hN β P ω s_src (2 * d * R_gap) *ᵥ etaT {x}) (etaT Z)) ≤
      ((m + 2 : ℝ) * bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2) + C_e1 + 10 * C_err) * h ^ (-(d : ℝ) / 2) := by
    have hT := cfgExp_extSegMat_eta_le bt hL hN hβpos hq0.le hq1.le hN_big hA₂_all hLA2 hp0 hp_le
      hBoot_all hSoft s_src s_dst hR2 hcyc x hxP Z hZP
      (by simpa [redT_liftT] using (bt.hExitOne hL hN hβ1 hq0.le hq1.le P (liftT (L := L) 0 x) hA₂_prop s_src hR_lt.le).1)
    have hRpow : ((R_gap : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) ≤
        (2 : ℝ) ^ ((d : ℝ) / 2) * h ^ (-(d : ℝ) / 2) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hRpos : (0 : ℝ) < (R_gap : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1' : ((R_gap : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) ≤ (h / 2) ^ (-(d : ℝ) / 2) :=
        (Real.rpow_le_rpow_iff_of_neg (div_pos (mul_pos hRpos hβpos) hNpos)
          (div_pos hhpos (by norm_num)) (by linarith only [hdR] : -(d : ℝ) / 2 < 0)).mpr hR_h
      have h2' : (h / 2) ^ (-(d : ℝ) / 2) = (2 : ℝ) ^ ((d : ℝ) / 2) * h ^ (-(d : ℝ) / 2) := by
        rw [Real.div_rpow hhpos.le (by norm_num : (0 : ℝ) ≤ 2), neg_div,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
      linarith only [h1', h2']
    have hmain1 : (Z.card : ℝ) * bt.C_pt * ((R_gap : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) ≤
        (m + 2 : ℝ) * bt.C_pt * (2 : ℝ) ^ ((d : ℝ) / 2) * h ^ (-(d : ℝ) / 2) := by
      calc (Z.card : ℝ) * bt.C_pt * ((R_gap : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2)
          ≤ (m + 2 : ℝ) * bt.C_pt * ((2 : ℝ) ^ ((d : ℝ) / 2) * h ^ (-(d : ℝ) / 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hZcard bt.hC_pt.le) hRpow
              (Real.rpow_nonneg (by positivity) _) (by have := bt.hC_pt.le; positivity)
        _ = _ := by ring
    have he1_h : Real.exp (-bt.c_prop * β) ≤ C_e1 * h ^ (-(d : ℝ) / 2) :=
      hexit1_le.trans (mul_le_mul_of_nonneg_left hβ_le_h hCe1.le)
    have herr_h : (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
        bt.fc.C_sp * A₂ ^ d * p ^ (2 * d) +
        bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A₂ ^ bt.fc.ξ_sp) ≤ C_err * h ^ (-(d : ℝ) / 2) :=
      herr_le.trans (mul_le_mul_of_nonneg_left hβ_le_h (by unfold C_err; have := bt.fc.hC_sp.le; positivity))
    rw [← neg_mul] at hT
    linarith only [hT, hmain1, he1_h, herr_h]
  have hcyc2 : cycLayer s_src (2 * d * (R_gap + N)) = s_dst := by
    rw [show 2 * d * (R_gap + N) = 2 * d * R_gap + numLayers d N by unfold numLayers; ring,
      ← cycLayer_add_val, cycLayer_numLayers, hcyc]
  have hTerm2 : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
      ipT (extSegMat hL hd hN β P ω s_src (2 * d * (R_gap + N)) *ᵥ etaT {x}) (etaT Z)) ≤
      ((m + 2 : ℝ) * bt.C_pt + C_exit2 + 10 * C_err) * h ^ (-(d : ℝ) / 2) := by
    have hT := cfgExp_extSegMat_eta_le bt hL hN hβpos hq0.le hq1.le hN_big hA₂_all hLA2 hp0 hp_le
      hBoot_all hSoft s_src s_dst (by omega) hcyc2 x hxP Z hZP
      (by
        simpa [A₂, A₁, redT_liftT] using
          (bt.hExitMulti hL hN hβ1 hq0.le hq1.le P (liftT (L := L) 0 x) hA₁_prop s_src 2 (by omega : R_gap + N ≤ 2 * N)).1)
    have hRpow : (((R_gap + N : ℕ) : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) ≤ β ^ (-(d : ℝ) / 2) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hratio : β ≤ ((R_gap + N : ℕ) : ℝ) * β / (N : ℝ) := by
        rw [le_div_iff₀ hNpos]
        have hRN : (N : ℝ) ≤ ((R_gap + N : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N R_gap
        nlinarith only [hRN, hβpos]
      exact (Real.rpow_le_rpow_iff_of_neg (by positivity) hβpos (by linarith only [hdR] : -(d : ℝ) / 2 < 0)).mpr hratio
    have hmain2 : (Z.card : ℝ) * bt.C_pt * (((R_gap + N : ℕ) : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) ≤
        (m + 2 : ℝ) * bt.C_pt * h ^ (-(d : ℝ) / 2) := by
      calc _ ≤ (m + 2 : ℝ) * bt.C_pt * β ^ (-(d : ℝ) / 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hZcard bt.hC_pt.le) hRpow
              (Real.rpow_nonneg (by positivity) _) (by have := bt.hC_pt.le; positivity)
        _ ≤ (m + 2 : ℝ) * bt.C_pt * h ^ (-(d : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left hβ_le_h (by have := bt.hC_pt.le; positivity)
    have hex2_eq : (2 : ℝ) * (2 * (Nat.floor A₂ : ℝ) + 1) ^ d * Real.exp (-(bt.c_prop * β)) =
        2 * ((2 * Nat.floor A₂ + 1 : ℕ) : ℝ) ^ d * Real.exp (-bt.c_prop * β) := by push_cast; rw [neg_mul]
    have hex2_h : (2 : ℝ) * (2 * (Nat.floor A₂ : ℝ) + 1) ^ d * Real.exp (-(bt.c_prop * β)) ≤
        C_exit2 * h ^ (-(d : ℝ) / 2) := by
      rw [hex2_eq]; exact hexit2_le.trans (mul_le_mul_of_nonneg_left hβ_le_h (by unfold C_exit2; positivity))
    have herr_h : (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
        bt.fc.C_sp * A₂ ^ d * p ^ (2 * d) +
        bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A₂ ^ bt.fc.ξ_sp) ≤ C_err * h ^ (-(d : ℝ) / 2) :=
      herr_le.trans (mul_le_mul_of_nonneg_left hβ_le_h (by unfold C_err; have := bt.fc.hC_sp.le; positivity))
    linarith only [hT, hmain2, hex2_h, herr_h]
  have hTerm3 : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
      ipT (extSegMat hL hd hN β P ω s_src (2 * d * (R_gap + N)) *ᵥ etaT {x}) (g ω)) ≤
      (Real.sqrt (12 * bt.fc.C_dual * C_D) + C_exit2 + 11 * C_err + bt.fc.C_dual * Real.sqrt C_D) *
        h ^ (-(d : ℝ) / 2) := by
    have hT := cfgExp_extSegMat_g_le bt hL hN hN6 hβ1 hq0 hq1 hN_big hp_le hCD_pos hBoot_all
      hSoft s_src s_dst hR_lt hcyc x hxP Z hZ hD_le hLA2
    have hmain3 : Real.sqrt (12 * bt.fc.C_dual * C_D) * β ^ (-(d : ℝ) / 2) ≤
        Real.sqrt (12 * bt.fc.C_dual * C_D) * h ^ (-(d : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left hβ_le_h (Real.sqrt_nonneg _)
    have hex2_h : 2 * ((2 * Nat.floor A₂ + 1 : ℕ) : ℝ) ^ d * Real.exp (-bt.c_prop * β) ≤
        C_exit2 * h ^ (-(d : ℝ) / 2) :=
      hexit2_le.trans (mul_le_mul_of_nonneg_left hβ_le_h (by unfold C_exit2; positivity))
    have herr_h : (d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
        bt.fc.C_sp * A₂ ^ d * p ^ (2 * d) +
        bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A₂ ^ bt.fc.ξ_sp) ≤ C_err * h ^ (-(d : ℝ) / 2) :=
      herr_le.trans (mul_le_mul_of_nonneg_left hβ_le_h (by unfold C_err; have := bt.fc.hC_sp.le; positivity))
    have hLq_h : bt.fc.C_dual * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt (C_D * β ^ (-(d : ℝ) / 2) / q) ≤
        bt.fc.C_dual * Real.sqrt C_D * h ^ (-(d : ℝ) / 2) :=
      hLq_term.trans (mul_le_mul_of_nonneg_left hβ_le_h (by have := bt.fc.hC_dual.le; positivity))
    dsimp only [A₂, A₁, C_A, p, g, kd] at hT hmain3 hex2_h herr_h hLq_h ⊢
    linarith only [hT, hmain3, hex2_h, herr_h, hLq_h]
  rw [cfgExp_add, cfgExp_add] at h2
  unfold C_cross
  linarith only [h1, h2, hTerm1, hTerm2, hTerm3]

/-- Helper: extract `|Z| * returnRate s Z ≤ C₁ * |Z|^2 * β^(-d/2)` from `hEq18` with zero whnf overhead. -/
private lemma card_mul_returnRate_le_of_eq18 {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β q C₁ : ℝ} (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    (s : Fin (numLayers d N)) (Z : Finset (Tor d L)) (hZ : Z.Nonempty)
    (h1 : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        ipT (UextP hL hd hN β q (softPins d L N ∪ testPins s Z) s ω *ᵥ etaT Z)
          (mkKilledDataP hL hd hN hβ hq0 hq1 (softPins d L N ∪ testPins s Z) s Z hZ ω).f) / (Z.card : ℝ) +
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        dirichletTP hL hd hN β q (softPins d L N ∪ testPins s Z) s ω
          ((mkKilledDataP hL hd hN hβ hq0 hq1 (softPins d L N ∪ testPins s Z) s Z hZ ω).f - etaT Z)) /
        (2 * (Z.card : ℝ)) ≤
      C₁ * (Z.card : ℝ) * β ^ (-(d : ℝ) / 2)) :
    (Z.card : ℝ) * returnRate hL hd hN β q s Z ≤ C₁ * ((Z.card : ℝ) ^ 2) * β ^ (-(d : ℝ) / 2) := by
  have hrate_eq : (Z.card : ℝ) * returnRate hL hd hN β q s Z =
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        ipT (UextP hL hd hN β q (softPins d L N ∪ testPins s Z) s ω *ᵥ etaT Z)
          (mkKilledDataP hL hd hN hβ hq0 hq1 (softPins d L N ∪ testPins s Z) s Z hZ ω).f) :=
    card_mul_returnRate_eq_cfgExp_ip_Uf hL hd hN hβ hq0 hq1 s Z hZ
  have hcard_pos : (0 : ℝ) < (Z.card : ℝ) := Nat.cast_pos.mpr hZ.card_pos
  rw [← hrate_eq, mul_div_cancel_left₀ _ hcard_pos.ne'] at h1
  have hD_nn : 0 ≤ cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
      dirichletTP hL hd hN β q (softPins d L N ∪ testPins s Z) s ω
        ((mkKilledDataP hL hd hN hβ hq0 hq1 (softPins d L N ∪ testPins s Z) s Z hZ ω).f - etaT Z)) /
      (2 * (Z.card : ℝ)) := by
    apply div_nonneg _ (by positivity)
    apply cfgExp_nonneg hβ hN hq0.le hq1.le; intro ω
    have hsq : normSqT ((mkKilledDataP hL hd hN hβ hq0 hq1 (softPins d L N ∪ testPins s Z) s Z hZ ω).f - etaT Z) =
        ipT ((mkKilledDataP hL hd hN hβ hq0 hq1 (softPins d L N ∪ testPins s Z) s Z hZ ω).f - etaT Z)
          ((mkKilledDataP hL hd hN hβ hq0 hq1 (softPins d L N ∪ testPins s Z) s Z hZ ω).f - etaT Z) := by
      unfold normSqT ipT; simp_rw [sq]
    exact le_trans (mul_nonneg hq0.le (hsq ▸ normSqT_nonneg _))
      ((mkKilledDataP hL hd hN hβ hq0 hq1 (softPins d L N ∪ testPins s Z) s Z hZ ω).hD_coercive _)
  have hr_le : returnRate hL hd hN β q s Z ≤ C₁ * (Z.card : ℝ) * β ^ (-(d : ℝ) / 2) := by
    linarith only [h1, hD_nn]
  calc (Z.card : ℝ) * returnRate hL hd hN β q s Z
      ≤ (Z.card : ℝ) * (C₁ * (Z.card : ℝ) * β ^ (-(d : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hr_le hcard_pos.le
    _ = C₁ * ((Z.card : ℝ) ^ 2) * β ^ (-(d : ℝ) / 2) := by ring

/-- Helper: single-site return probability bounded by `|Z| * returnRate s Z` without unfolding `nextPinV`. -/
private lemma single_return_le_card_mul_returnRate {d L N : ℕ} [NeZero L]
    (hL : Even L) (hd : 0 < d) (hN : 0 < N) {β q : ℝ} (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (s : Fin (numLayers d N)) (Z : Finset (Tor d L)) (hZ : Z.Nonempty)
    {x : Tor d L} (hx : x ∈ Z) :
    cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
      nextPinV hL hd hN (softPins d L N ∪ testPins s Z) ω (Sum.inl (s, x)) ∈ testPins s Z) ≤
    (Z.card : ℝ) * returnRate hL hd hN β q s Z := by
  have hcard_pos : (0 : ℝ) < (Z.card : ℝ) := Nat.cast_pos.mpr hZ.card_pos
  have hret : (Z.card : ℝ) * returnRate hL hd hN β q s Z =
      ∑ z ∈ Z, cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
        nextPinV hL hd hN (softPins d L N ∪ testPins s Z) ω (Sum.inl (s, z)) ∈ testPins s Z) := by
    unfold returnRate; exact mul_div_cancel₀ _ hcard_pos.ne'
  rw [hret]
  exact Finset.single_le_sum
    (f := fun z => cfgProb (L := L) (N := N) (hd := hd) β q (fun ω =>
      nextPinV hL hd hN (softPins d L N ∪ testPins s Z) ω (Sum.inl (s, z)) ∈ testPins s Z))
    (fun z _ => cfgProb_nonneg hβ hN hq0 hq1 _) hx

private lemma finset_prod_le_prod_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f g : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hga := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hih hfs (hfa.trans hga)

/-- `(D5)` at seam `0`: inserting `F₀` (`|F₀| ≤ 2`, disjoint from `T₀`) at the same slice `s₀`. -/
theorem same_slice_new_pins_D5 {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β q C₁ : ℝ} (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1) (hC₁ : 0 < C₁)
    (hEq18 : ∀ (P : Finset (VNet d L N)) (_hSoft : softPins d L N ⊆ P)
      (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (_hTest : testPins s₀ T₀ ⊆ P)
      (hT₀ : T₀.Nonempty),
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        ipT (UextP hL hd hN β q P s₀ ω *ᵥ etaT T₀)
          (mkKilledDataP hL hd hN hβ hq0 hq1 P s₀ T₀ hT₀ ω).f) / (T₀.card : ℝ) +
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        dirichletTP hL hd hN β q P s₀ ω
          ((mkKilledDataP hL hd hN hβ hq0 hq1 P s₀ T₀ hT₀ ω).f - etaT T₀)) / (2 * (T₀.card : ℝ)) ≤
      C₁ * (T₀.card : ℝ) * β ^ (-(d : ℝ) / 2))
    (m : ℕ) (s₀ : Fin (numLayers d N)) (T₀ A₀ F₀ : Finset (Tor d L))
    (hTm : T₀.card ≤ m) (hAT : A₀ ⊆ T₀) (hAne : A₀.Nonempty)
    (hF2 : F₀.card ≤ 2) (hdisj : Disjoint F₀ T₀) :
    let P := softPins d L N ∪ testPins s₀ (T₀ ∪ F₀)
    let T_start := testPins s₀ (A₀ ∪ F₀)
    let Y := testPins s₀ (T₀ ∪ F₀)
    cfgProb (L := L) (N := N) (hd := hd) β q
      (fun ω => ∀ v ∈ T_start, nextPinV hL hd hN P ω v ∈ Y) ≤
    (max 1 (C₁ * ((m + 2 : ℝ) ^ 2))) ^ (m + 2) *
      β ^ (-(((A₀.card : ℝ) + F₀.card) * ((d : ℝ) / 2))) := by
  intro P T_start Y
  have hsub : T_start ⊆ P :=
    (Finset.image_subset_image (Finset.union_subset_union_left hAT)).trans Finset.subset_union_right
  have hfac := cfgProb_all_hit_le_prod hL hd hN hβ hq0.le hq1.le P T_start Y hsub
  have hTFne : (T₀ ∪ F₀).Nonempty := hAne.mono (hAT.trans Finset.subset_union_left)
  have hTF_card : (T₀ ∪ F₀).card ≤ m + 2 :=
    (Finset.card_union_le T₀ F₀).trans (by omega)
  have hret_bound : ((T₀ ∪ F₀).card : ℝ) * returnRate hL hd hN β q s₀ (T₀ ∪ F₀) ≤
      C₁ * ((m + 2 : ℝ) ^ 2) * β ^ (-(d : ℝ) / 2) := by
    have hcard_pos : (0 : ℝ) < ((T₀ ∪ F₀).card : ℝ) := Nat.cast_pos.mpr hTFne.card_pos
    have hcard_le : ((T₀ ∪ F₀).card : ℝ) ≤ (m + 2 : ℝ) := by exact_mod_cast hTF_card
    have hbase := card_mul_returnRate_le_of_eq18 hL hd hN hβ hq0 hq1 s₀ (T₀ ∪ F₀) hTFne
      (hEq18 P Finset.subset_union_left s₀ (T₀ ∪ F₀) Finset.subset_union_right hTFne)
    exact hbase.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hcard_pos.le hcard_le 2) hC₁.le)
      (Real.rpow_nonneg hβ.le _))
  let M : ℝ := max 1 (C₁ * ((m + 2 : ℝ) ^ 2))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hfactor : ∀ v ∈ T_start,
      cfgProb (L := L) (N := N) (hd := hd) β q (fun ω => nextPinV hL hd hN P ω v ∈ Y) ≤
      M * β ^ (-(d : ℝ) / 2) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
    have hxTF : x ∈ T₀ ∪ F₀ := (Finset.union_subset_union_left hAT) hx
    have hsingle : cfgProb (L := L) (N := N) (hd := hd) β q
        (fun ω => nextPinV hL hd hN P ω (Sum.inl (s₀, x)) ∈ Y) ≤
        ((T₀ ∪ F₀).card : ℝ) * returnRate hL hd hN β q s₀ (T₀ ∪ F₀) :=
      single_return_le_card_mul_returnRate hL hd hN hβ hq0.le hq1.le s₀ (T₀ ∪ F₀) hTFne hxTF
    exact hsingle.trans (hret_bound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg hβ.le _)))
  have hcard_Tstart : T_start.card = A₀.card + F₀.card := by
    have hinj : Function.Injective (fun x : Tor d L => (Sum.inl (s₀, x) : VNet d L N)) := by
      intro x y h; injection h with h'; exact (Prod.mk.inj h').2
    dsimp only [T_start]; unfold testPins
    rw [Finset.card_image_of_injective _ hinj,
      Finset.card_union_of_disjoint (Disjoint.mono_left hAT hdisj.symm)]
  have hcard_le : A₀.card + F₀.card ≤ m + 2 := by
    have : A₀.card ≤ T₀.card := Finset.card_le_card hAT
    omega
  calc cfgProb (L := L) (N := N) (hd := hd) β q
        (fun ω => ∀ v ∈ T_start, nextPinV hL hd hN P ω v ∈ Y)
      ≤ ∏ v ∈ T_start, cfgProb (L := L) (N := N) (hd := hd) β q (fun ω => nextPinV hL hd hN P ω v ∈ Y) := hfac
    _ ≤ ∏ _v ∈ T_start, (M * β ^ (-(d : ℝ) / 2)) :=
        finset_prod_le_prod_nonneg T_start _ _ (fun v _ => cfgProb_nonneg hβ hN hq0.le hq1.le _) hfactor
    _ = (M * β ^ (-(d : ℝ) / 2)) ^ (A₀.card + F₀.card) := by
        rw [Finset.prod_const, hcard_Tstart]
    _ = M ^ (A₀.card + F₀.card) * (β ^ (-(d : ℝ) / 2)) ^ (A₀.card + F₀.card) := mul_pow _ _ _
    _ ≤ M ^ (m + 2) * β ^ (-(((A₀.card : ℝ) + F₀.card) * ((d : ℝ) / 2))) := by
        have hpow_eq : (β ^ (-(d : ℝ) / 2)) ^ (A₀.card + F₀.card) =
            β ^ (-(((A₀.card : ℝ) + F₀.card) * ((d : ℝ) / 2))) := by
          rw [← Real.rpow_natCast _ (A₀.card + F₀.card), ← Real.rpow_mul hβ.le]
          congr 1; push_cast; ring
        rw [hpow_eq]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM1 hcard_le) (Real.rpow_nonneg hβ.le _)

/-- `(D5)` at intermediate slice `s_t = 2*d*r_t`: inserting `F₀` (`|F₀| ≤ 2`) at forward and
backward distance `≥ h / 2` from seam `0`. -/
theorem inter_slice_new_pins_D5 {d : ℕ} (hd3 : 3 ≤ d) (m : ℕ) (bt : BootToolkit d)
    {C₁ : ℝ} (hC₁ : 0 < C₁) :
    ∃ C_inter : ℝ, 0 < C_inter ∧
      ∀ {L N : ℕ} [NeZero L] (hL : Even L) (hN : 0 < N), 6 ∣ N →
        ∀ {β h q : ℝ} (hβ1 : 1 ≤ β) (hh1 : 1 ≤ h) (hhβ : h ≤ β)
        (hq0 : 0 < q) (hq1 : q < 1),
        max (8 * (d : ℝ) * β) ((d : ℝ) * (L : ℝ) ^ d * β * β ^ d) ≤ (N : ℝ) →
        β ^ (-(9 : ℝ) / 10) ≤ bt.fc.p₀_sp →
        100 * (2 * (max bt.A₀_all bt.C_prop * β) + 1) ≤ (L : ℝ) →
        β ^ d / q ≤ (L : ℝ) →
        (∀ (s : Fin (numLayers d N)) (F : Finset (Tor d L)),
          F.Nonempty → sparseT (3 * (bt.fc.M_sp : ℝ)) F →
          cfgProb (L := L) (N := N) (hd := bt.hd) β q
            (fun ω => F ⊆ blockedEAt hL bt.hd hN s ω) ≤ (β ^ (-(9 : ℝ) / 10)) ^ F.card) →
        (∀ (P : Finset (VNet d L N)) (_hSoft : softPins d L N ⊆ P)
          (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (_hTest : testPins s₀ T₀ ⊆ P)
          (hT₀ : T₀.Nonempty),
          cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
            ipT (UextP hL bt.hd hN β q P s₀ ω *ᵥ etaT T₀)
              (mkKilledDataP hL bt.hd hN (lt_of_lt_of_le zero_lt_one hβ1) hq0 hq1 P s₀ T₀ hT₀ ω).f) /
            (T₀.card : ℝ) +
          cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
            dirichletTP hL bt.hd hN β q P s₀ ω
              ((mkKilledDataP hL bt.hd hN (lt_of_lt_of_le zero_lt_one hβ1) hq0 hq1 P s₀ T₀ hT₀ ω).f - etaT T₀)) /
            (2 * (T₀.card : ℝ)) ≤
          C₁ * (T₀.card : ℝ) * β ^ (-(d : ℝ) / 2)) →
        ∀ {r_t : ℕ} (hr1 : 2 ≤ r_t) (hr2 : 2 ≤ N - r_t)
          (hh_fwd : h / 2 ≤ (r_t : ℝ) * β / (N : ℝ))
          (hh_bwd : h / 2 ≤ ((N - r_t : ℕ) : ℝ) * β / (N : ℝ))
          (T₀ A₀ F₀ : Finset (Tor d L)),
        T₀.card ≤ m → A₀ ⊆ T₀ → A₀.Nonempty → F₀.card ≤ 2 →
        let s₀ : Fin (numLayers d N) := ⟨0, numLayers_pos bt.hd hN⟩
        let s_t : Fin (numLayers d N) := ⟨2 * d * r_t, by
          unfold numLayers; exact Nat.mul_lt_mul_of_pos_left (by omega) (by have := bt.hd; positivity)⟩
        let P := softPins d L N ∪ testPins s₀ T₀ ∪ testPins s_t F₀
        let T_start := testPins s₀ A₀ ∪ testPins s_t F₀
        let Y := testPins s₀ T₀ ∪ testPins s_t F₀
        cfgProb (L := L) (N := N) (hd := bt.hd) β q
          (fun ω => ∀ v ∈ T_start, nextPinV hL bt.hd hN P ω v ∈ Y) ≤
        C_inter * h ^ (-(((A₀.card : ℝ) + F₀.card) * ((d : ℝ) / 2))) := by
  let hd := bt.hd
  obtain ⟨C_cross, hCcross, hCross⟩ := cross_slice_hit_bound hd3 m bt hC₁
  let M : ℝ := max 1 (C₁ * ((m + 2 : ℝ) ^ 2) + C_cross)
  have hM1 : 1 ≤ M := le_max_left _ _
  refine ⟨M ^ (m + 2), by positivity, ?_⟩
  intro L N _ hL hN hN6 β h q hβ1 hh1 hhβ hq0 hq1 hN_ge hp_le hLA2 hLq hBoot_all hEq18
    r_t hr1 hr2 hh_fwd hh_bwd T₀ A₀ F₀ hTm hAT hAne hF2 s₀ s_t P T_start Y
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hhpos : 0 < h := lt_of_lt_of_le zero_lt_one hh1
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  have hβ_le_h : β ^ (-(d : ℝ) / 2) ≤ h ^ (-(d : ℝ) / 2) :=
    (Real.rpow_le_rpow_iff_of_neg hβpos hhpos (by linarith only [hdR] : -(d : ℝ) / 2 < 0)).mpr hhβ
  have hs_ne : s₀ ≠ s_t := by
    intro heq
    have hv := congrArg Fin.val heq
    dsimp only [s₀, s_t] at hv
    have : 0 < 2 * d * r_t := by positivity
    omega
  have hSoft : softPins d L N ⊆ P := Finset.subset_union_left.trans Finset.subset_union_left
  have hT_sub : testPins s₀ T₀ ⊆ P := Finset.subset_union_right.trans Finset.subset_union_left
  have hF_sub : testPins s_t F₀ ⊆ P := Finset.subset_union_right
  have hTstart_sub : T_start ⊆ P :=
    Finset.union_subset ((Finset.image_subset_image hAT).trans hT_sub) hF_sub
  have hfac := cfgProb_all_hit_le_prod hL hd hN hβpos hq0.le hq1.le P T_start Y hTstart_sub
  -- Helper: same-slice 1-slice hitting bound `≤ C₁ * (m + 2)^2 * β^(-d/2)`
  have hsame : ∀ (s : Fin (numLayers d N)) (Z : Finset (Tor d L)) (hZ : Z.Nonempty)
      (hZm : Z.card ≤ m + 2) (hZP : testPins s Z ⊆ P) {x : Tor d L} (hx : x ∈ Z),
      cfgProb (L := L) (N := N) (hd := hd) β q
        (fun ω => nextPinV hL hd hN P ω (Sum.inl (s, x)) ∈ testPins s Z) ≤
      C₁ * ((m + 2 : ℝ) ^ 2) * h ^ (-(d : ℝ) / 2) := by
    intro s Z hZ hZm hZP x hx
    let P_s := softPins d L N ∪ testPins s Z
    have hPs_sub : P_s ⊆ P := Finset.union_subset hSoft hZP
    have hmono := cfgProb_mono hβpos hN hq0.le hq1.le (fun ω hnext =>
      nextPinV_mem_of_subset hL hd hN hPs_sub Finset.subset_union_right ω
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)) hnext)
    have hbase := card_mul_returnRate_le_of_eq18 hL hd hN hβpos hq0 hq1 s Z hZ
      (hEq18 P_s Finset.subset_union_left s Z Finset.subset_union_right hZ)
    have hcard_pos : (0 : ℝ) < (Z.card : ℝ) := Nat.cast_pos.mpr hZ.card_pos
    have hsingle : cfgProb (L := L) (N := N) (hd := hd) β q
        (fun ω => nextPinV hL hd hN P_s ω (Sum.inl (s, x)) ∈ testPins s Z) ≤
        (Z.card : ℝ) * returnRate hL hd hN β q s Z :=
      single_return_le_card_mul_returnRate hL hd hN hβpos hq0.le hq1.le s Z hZ hx
    have hZ_le : (Z.card : ℝ) ≤ (m + 2 : ℝ) := by exact_mod_cast hZm
    refine hmono.trans (hsingle.trans (hbase.trans ?_))
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hcard_pos.le hZ_le 2) hC₁.le)
      hβ_le_h (Real.rpow_nonneg hβpos.le _) (by positivity)
  -- Helper: extract Dirichlet bound `D_P ≤ 2 * C₁ * (m + 2)^2 * β ^ (-d / 2)` from `hEq18`:
  have hDirP : ∀ (s : Fin (numLayers d N)) (Z : Finset (Tor d L)) (hZ : Z.Nonempty)
      (hZm : Z.card ≤ m + 2) (hZP : testPins s Z ⊆ P),
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        dirichletTP hL hd hN β q P s ω
          ((mkKilledDataP hL hd hN hβpos hq0 hq1 P s Z hZ ω).f - etaT Z)) ≤
      2 * C₁ * ((m + 2 : ℝ) ^ 2) * β ^ (-(d : ℝ) / 2) := by
    intro s Z hZ hZm hZP
    have h1 := hEq18 P hSoft s Z hZP hZ
    have hrate_nn : 0 ≤ cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        ipT (UextP hL hd hN β q P s ω *ᵥ etaT Z)
          (mkKilledDataP hL hd hN hβpos hq0 hq1 P s Z hZ ω).f) / (Z.card : ℝ) := by
      apply div_nonneg _ (Nat.cast_nonneg _)
      apply cfgExp_nonneg hβpos hN hq0.le hq1.le; intro ω
      apply Finset.sum_nonneg; intro z _
      apply mul_nonneg _ ((mkKilledDataP hL hd hN hβpos hq0 hq1 P s Z hZ ω).hf_bounds z).1
      simp only [Matrix.mulVec, dotProduct, UextP, Matrix.smul_apply, smul_eq_mul, etaT]
      exact Finset.sum_nonneg (fun w _ => mul_nonneg
        (mul_nonneg (sub_nonneg.mpr hq1.le) ((KextP_doubly_stoch hL hd hN hβpos P s ω).1 z w))
        (by split_ifs <;> norm_num))
    have hD_div : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        dirichletTP hL hd hN β q P s ω
          ((mkKilledDataP hL hd hN hβpos hq0 hq1 P s Z hZ ω).f - etaT Z)) / (2 * (Z.card : ℝ)) ≤
        C₁ * (Z.card : ℝ) * β ^ (-(d : ℝ) / 2) := by linarith only [h1, hrate_nn]
    have hcard_pos : (0 : ℝ) < (Z.card : ℝ) := Nat.cast_pos.mpr hZ.card_pos
    have hD_le := (div_le_iff₀ (show (0 : ℝ) < 2 * (Z.card : ℝ) by positivity)).mp hD_div
    have hZ_le : (Z.card : ℝ) ≤ (m + 2 : ℝ) := by exact_mod_cast hZm
    calc _ ≤ C₁ * (Z.card : ℝ) * β ^ (-(d : ℝ) / 2) * (2 * (Z.card : ℝ)) := hD_le
      _ = 2 * C₁ * ((Z.card : ℝ) ^ 2) * β ^ (-(d : ℝ) / 2) := by ring
      _ ≤ 2 * C₁ * ((m + 2 : ℝ) ^ 2) * β ^ (-(d : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hcard_pos.le hZ_le 2) (by positivity))
            (Real.rpow_nonneg hβpos.le _)
  -- Now bound every single factor `v ∈ T_start` by `M * h^(-d/2)`!
  have hfactor : ∀ v ∈ T_start,
      cfgProb (L := L) (N := N) (hd := hd) β q (fun ω => nextPinV hL hd hN P ω v ∈ Y) ≤
      M * h ^ (-(d : ℝ) / 2) := by
    intro v hv
    have hor : cfgProb (L := L) (N := N) (hd := hd) β q (fun ω => nextPinV hL hd hN P ω v ∈ Y) ≤
        cfgProb (L := L) (N := N) (hd := hd) β q (fun ω => nextPinV hL hd hN P ω v ∈ testPins s₀ T₀) +
        cfgProb (L := L) (N := N) (hd := hd) β q (fun ω => nextPinV hL hd hN P ω v ∈ testPins s_t F₀) :=
      (cfgProb_mono hβpos hN hq0.le hq1.le (fun ω hmem => Finset.mem_union.mp hmem)).trans
        (cfgProb_or_le hβpos hN hq0.le hq1.le _ _)
    have hM_ge : C₁ * ((m + 2 : ℝ) ^ 2) + C_cross ≤ M := le_max_right _ _
    rcases Finset.mem_union.mp hv with hv0 | hvt
    · rcases Finset.mem_image.mp hv0 with ⟨x, hxA, rfl⟩
      have h1 := hsame s₀ T₀ (hAne.mono hAT) (by omega) hT_sub (hAT hxA)
      have h2 : cfgProb (L := L) (N := N) (hd := hd) β q
          (fun ω => nextPinV hL hd hN P ω (Sum.inl (s₀, x)) ∈ testPins s_t F₀) ≤
          C_cross * h ^ (-(d : ℝ) / 2) := by
        rcases F₀.eq_empty_or_nonempty with rfl | hFne
        · have hzero : cfgProb (L := L) (N := N) (hd := hd) β q
              (fun ω => nextPinV hL hd hN P ω (Sum.inl (s₀, x)) ∈ testPins s_t ∅) = 0 := by
            unfold cfgProb; exact Finset.sum_eq_zero (fun ω _ => by simp [testPins])
          rw [hzero]; exact mul_nonneg hCcross.le (Real.rpow_nonneg hhpos.le _)
        · have hcyc_fwd : cycLayer s₀ (2 * d * r_t) = s_t := by
            apply Fin.ext; dsimp only [cycLayer, s₀, s_t]
            rw [Nat.zero_add, Nat.mod_eq_of_lt]
            unfold numLayers; exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
          exact hCross hL hN hN6 hβ1 hh1 hhβ hq0 hq1 hN_ge hp_le hLA2 hLq hBoot_all hSoft
            s₀ s_t hs_ne hr1 (by omega) hcyc_fwd hh_fwd x
            (hT_sub (Finset.mem_image.mpr ⟨x, hAT hxA, rfl⟩)) F₀ hFne (by omega) hF_sub
            (hDirP s_t F₀ hFne (by omega) hF_sub)
      have hsum := add_le_add h1 h2
      have hcomb : (C₁ * ((m + 2 : ℝ) ^ 2) + C_cross) * h ^ (-(d : ℝ) / 2) ≤ M * h ^ (-(d : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hM_ge (Real.rpow_nonneg hhpos.le _)
      linarith only [hor, hsum, hcomb]
    · rcases Finset.mem_image.mp hvt with ⟨x, hxF, rfl⟩
      have hFne : F₀.Nonempty := ⟨x, hxF⟩
      have h2 := hsame s_t F₀ hFne (by omega) hF_sub hxF
      have hcyc_bwd : cycLayer s_t (2 * d * (N - r_t)) = s₀ := by
        apply Fin.ext; dsimp only [cycLayer, s₀, s_t]
        have hadd : 2 * d * r_t + 2 * d * (N - r_t) = numLayers d N := by
          unfold numLayers
          have : r_t + (N - r_t) = N := by omega
          calc 2 * d * r_t + 2 * d * (N - r_t) = 2 * d * (r_t + (N - r_t)) := by ring
            _ = 2 * d * N := by rw [this]
        rw [hadd, Nat.mod_self]
      have h1 := hCross hL hN hN6 hβ1 hh1 hhβ hq0 hq1 hN_ge hp_le hLA2 hLq hBoot_all hSoft
        s_t s₀ hs_ne.symm hr2 (by omega) hcyc_bwd hh_bwd x
        (hF_sub (Finset.mem_image.mpr ⟨x, hxF, rfl⟩)) T₀ (hAne.mono hAT) (by omega) hT_sub
        (hDirP s₀ T₀ (hAne.mono hAT) (by omega) hT_sub)
      have hsum := add_le_add h1 h2
      have hcomb : (C₁ * ((m + 2 : ℝ) ^ 2) + C_cross) * h ^ (-(d : ℝ) / 2) ≤ M * h ^ (-(d : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hM_ge (Real.rpow_nonneg hhpos.le _)
      linarith only [hor, hsum, hcomb]
  have hdisj_Tstart : Disjoint (testPins s₀ A₀) (testPins s_t F₀) := by
    rw [Finset.disjoint_left]; intro v hv0 hvt
    rcases Finset.mem_image.mp hv0 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hvt with ⟨b, _, h⟩
    injection h with h'; exact hs_ne (Prod.mk.inj h').1.symm
  have hcard_Tstart : T_start.card = A₀.card + F₀.card := by
    have hinj0 : Function.Injective (fun x : Tor d L => (Sum.inl (s₀, x) : VNet d L N)) := by
      intro x y h; injection h with h'; exact (Prod.mk.inj h').2
    have hinjt : Function.Injective (fun x : Tor d L => (Sum.inl (s_t, x) : VNet d L N)) := by
      intro x y h; injection h with h'; exact (Prod.mk.inj h').2
    dsimp only [T_start]
    rw [Finset.card_union_of_disjoint hdisj_Tstart]
    unfold testPins
    rw [Finset.card_image_of_injective _ hinj0, Finset.card_image_of_injective _ hinjt]
  have hcard_le : A₀.card + F₀.card ≤ m + 2 := by
    have : A₀.card ≤ T₀.card := Finset.card_le_card hAT
    omega
  calc cfgProb (L := L) (N := N) (hd := hd) β q
        (fun ω => ∀ v ∈ T_start, nextPinV hL hd hN P ω v ∈ Y)
      ≤ ∏ v ∈ T_start, cfgProb (L := L) (N := N) (hd := hd) β q (fun ω => nextPinV hL hd hN P ω v ∈ Y) := hfac
    _ ≤ ∏ _v ∈ T_start, (M * h ^ (-(d : ℝ) / 2)) :=
        finset_prod_le_prod_nonneg T_start _ _ (fun v _ => cfgProb_nonneg hβpos hN hq0.le hq1.le _) hfactor
    _ = (M * h ^ (-(d : ℝ) / 2)) ^ (A₀.card + F₀.card) := by
        rw [Finset.prod_const, hcard_Tstart]
    _ = M ^ (A₀.card + F₀.card) * (h ^ (-(d : ℝ) / 2)) ^ (A₀.card + F₀.card) := mul_pow _ _ _
    _ ≤ M ^ (m + 2) * h ^ (-(((A₀.card : ℝ) + F₀.card) * ((d : ℝ) / 2))) := by
        have hpow_eq : (h ^ (-(d : ℝ) / 2)) ^ (A₀.card + F₀.card) =
            h ^ (-(((A₀.card : ℝ) + F₀.card) * ((d : ℝ) / 2))) := by
          rw [← Real.rpow_natCast _ (A₀.card + F₀.card), ← Real.rpow_mul hhpos.le]
          congr 1; push_cast; ring
        rw [hpow_eq]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM1 hcard_le) (Real.rpow_nonneg hhpos.le _)

end
end TothPRG

