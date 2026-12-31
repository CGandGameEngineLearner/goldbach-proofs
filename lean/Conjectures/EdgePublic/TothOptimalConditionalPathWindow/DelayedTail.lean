import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.LayeredNetwork
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.ExposureKernel
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.ExposureSchur
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.DiscreteHeat
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.NashDecay
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.ConfinedExit
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.SliceFlows
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.TorusBootstrap

/-!
# Section 7.1 Delayed-Return Bound, Section 7.2 RW Comparison, and Finite-Torus Truncation

This module proves:
1. Exact `n`-step killed-return decomposition of `returnRate s₀ {0}` with overcount and survival
   stripping (`returnRate_nstep_decomp`).
2. Section 7.1 delayed-return tail bound (`delayed_return_tail_bound`, Eq. 21) via `cfgExp_slice_pairing`,
   Cauchy-Schwarz averaging over `u : Fin (N / 3)`, and Eq. (18).
3. Section 7.2 exposed-jump `L¹` comparison (`cfgExp_l1_extSeg_rwSeg_le`, Eq. 22) via
   `cfgProb_exposed_jump_le` and deterministic telescoping for both `extSegMat` and `(extSegMat)ᵀ`.
4. Midpoint-splitting pointwise comparison (`cfgExp_Kext_pow_sub_rwPeriodMat_le`, Eq. 23),
   overcount bound, and the unified finite-torus truncation theorem `finite_torus_truncation_bound`.
-/

namespace TothOCW

open scoped Matrix
open Classical

noncomputable section

/-! ## Section 0: Matrix, inner-product, and `rwSegMat` / `rwPeriodMat` helpers -/

/-- Ordinary (unexposed) RW segment matrix over `k` consecutive layers starting at `s`. -/
def rwSegMat {d L N : ℕ} [NeZero L] (hd : 0 < d) (β : ℝ)
    (s : Fin (numLayers d N)) : ℕ → Matrix (Tor d L) (Tor d L) ℝ
  | 0 => 1
  | k + 1 => rwLayerMat hd β (cycLayer s k) * rwSegMat hd β s k

/-- One-period ordinary RW transition matrix on `Tor d L`. -/
def rwPeriodMat {d L N : ℕ} [NeZero L] (hd : 0 < d) (hN : 0 < N) (β : ℝ) :
    Matrix (Tor d L) (Tor d L) ℝ :=
  rwSegMat hd β ⟨0, numLayers_pos hd hN⟩ (numLayers d N)

lemma cycLayer_mul_numLayers {d N : ℕ} (s : Fin (numLayers d N)) (k : ℕ) :
    cycLayer s (k * numLayers d N) = s := by
  apply Fin.ext; simp only [cycLayer]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s.isLt]

lemma extSegMat_univ_eq_rwSegMat {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (ω : SwCfg d L N hd) (s : Fin (numLayers d N)) (k : ℕ) :
    extSegMat hL hd hN β Finset.univ ω s k = rwSegMat hd β s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change extLayerMat hL hd hN β Finset.univ ω (cycLayer s k) *
        extSegMat hL hd hN β Finset.univ ω s k =
      rwLayerMat hd β (cycLayer s k) * rwSegMat hd β s k
    rw [extLayerMat_univ_eq_rwLayerMat, ih]

lemma rwSegMat_add {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (s : Fin (numLayers d N)) (k₁ k₂ : ℕ) :
    rwSegMat (L := L) hd β (cycLayer s k₁) k₂ * rwSegMat (L := L) hd β s k₁ =
      rwSegMat (L := L) hd β s (k₁ + k₂) := by
  let ω₀ : SwCfg d L N hd := fun _ => false
  rw [← extSegMat_univ_eq_rwSegMat hL hd hN β ω₀,
      ← extSegMat_univ_eq_rwSegMat hL hd hN β ω₀,
      ← extSegMat_univ_eq_rwSegMat hL hd hN β ω₀]
  exact extSegMat_add hL hd hN β Finset.univ ω₀ s k₁ k₂

lemma rwSegMat_doubly_stoch {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβ : 0 < β) (s : Fin (numLayers d N)) (k : ℕ) :
    (∀ y x, 0 ≤ rwSegMat (L := L) hd β s k y x) ∧
    (∀ y, ∑ x : Tor d L, rwSegMat (L := L) hd β s k y x = 1) ∧
    (∀ x, ∑ y : Tor d L, rwSegMat (L := L) hd β s k y x = 1) := by
  let ω₀ : SwCfg d L N hd := fun _ => false
  rw [← extSegMat_univ_eq_rwSegMat hL hd hN β ω₀]
  exact extSegMat_doubly_stoch hL hd hN hβ Finset.univ ω₀ s k

lemma Kext_pow_eq_extSegMat {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (ω : SwCfg d L N hd) (k : ℕ) :
    (Kext hL hd hN β s₀ T₀ ω) ^ k =
      extSegMat hL hd hN β (softPins d L N ∪ testPins s₀ T₀) ω s₀ (2 * d * (k * N)) := by
  induction k with
  | zero => simp [extSegMat]
  | succ k ih =>
    rw [pow_succ', ih]
    unfold Kext
    have hmul : 2 * d * ((k + 1) * N) = 2 * d * (k * N) + numLayers d N := by
      unfold numLayers; ring
    have hcyc : cycLayer s₀ (2 * d * (k * N)) = s₀ := by
      have h : 2 * d * (k * N) = k * numLayers d N := by unfold numLayers; ring
      rw [h, cycLayer_mul_numLayers]
    rw [hmul, ← extSegMat_add, hcyc]

lemma rwPeriodMat_pow_eq_rwSegMat {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (k : ℕ) :
    (rwPeriodMat (L := L) hd hN β) ^ k = rwSegMat (L := L) hd β ⟨0, numLayers_pos hd hN⟩ (2 * d * (k * N)) := by
  induction k with
  | zero => simp [rwSegMat]
  | succ k ih =>
    rw [pow_succ', ih]
    unfold rwPeriodMat
    have hmul : 2 * d * ((k + 1) * N) = 2 * d * (k * N) + numLayers d N := by
      unfold numLayers; ring
    have hcyc : cycLayer (⟨0, numLayers_pos hd hN⟩ : Fin (numLayers d N)) (2 * d * (k * N)) =
        ⟨0, numLayers_pos hd hN⟩ := by
      have h : 2 * d * (k * N) = k * numLayers d N := by unfold numLayers; ring
      rw [h, cycLayer_mul_numLayers]
    rw [hmul, ← rwSegMat_add hL hd hN, hcyc]

lemma Uext_pow_eq_smul_Kext_pow {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β q : ℝ) (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (ω : SwCfg d L N hd) (k : ℕ) :
    (Uext hL hd hN β q s₀ T₀ ω) ^ k = (1 - q) ^ k • (Kext hL hd hN β s₀ T₀ ω) ^ k := by
  unfold Uext; rw [smul_pow]

lemma extLayerMat_transpose {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd) (s : Fin (numLayers d N)) :
    (extLayerMat hL hd hN β P ω s)ᵀ = extLayerMat hL hd hN β P ω s := by
  ext y x
  simp only [Matrix.transpose_apply, extLayerMat]
  set B := blockedAtLayer hL hd hN P s ω
  set m := layerM hd s
  by_cases hyx : y = x
  · subst hyx; rfl
  · by_cases hymx : y = mate m x
    · subst hymx
      have hinv : mate m (mate m x) = x := mate_invol hL m x
      have hne : x ≠ mate m x := (mate_ne hL m x).symm
      have hc : (mate m x ∉ B ∧ mate m (mate m x) ∉ B) ↔ (x ∉ B ∧ mate m x ∉ B) := by
        rw [hinv, and_comm]
      by_cases h : x ∉ B ∧ mate m x ∉ B
      · simp [h, hne, hne.symm, hinv]
      · have h' : ¬ (mate m x ∉ B ∧ mate m (mate m x) ∉ B) := mt hc.mp h
        simp only [h, h', ite_false]
        have h1 : layerPerm hL hd ω s (mate m x) =
            if ω (Sum.inl (edgeSwOf hL hd s x)) then x else mate m x := by
          unfold layerPerm; dsimp only [Equiv.coe_fn_mk]
          rw [edgeSwOf_mate hL hd s x, hinv]
        have h2 : layerPerm hL hd ω s x =
            if ω (Sum.inl (edgeSwOf hL hd s x)) then mate m x else x := rfl
        rw [h1, h2]
        cases ω (Sum.inl (edgeSwOf hL hd s x)) <;> simp [hne, hne.symm]
    · have hxmy : x ≠ mate m y := by
        intro h; exact hymx (by rw [h, mate_invol hL])
      have hlp1 : x ≠ layerPerm hL hd ω s y := by
        unfold layerPerm; dsimp only [Equiv.coe_fn_mk]
        split_ifs <;> [exact hxmy; exact Ne.symm hyx]
      have hlp2 : y ≠ layerPerm hL hd ω s x := by
        unfold layerPerm; dsimp only [Equiv.coe_fn_mk]
        split_ifs <;> [exact hymx; exact hyx]
      split_ifs <;> simp_all

lemma rwLayerMat_transpose {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (s : Fin (numLayers d N)) :
    (rwLayerMat (L := L) hd β s)ᵀ = rwLayerMat (L := L) hd β s := by
  let ω₀ : SwCfg d L N hd := fun _ => false
  rw [← extLayerMat_univ_eq_rwLayerMat hL hd hN β ω₀]
  exact extLayerMat_transpose hL hd hN β Finset.univ ω₀ s

lemma ipT_mul_mulVec_l {d L : ℕ} [NeZero L] (A B : Matrix (Tor d L) (Tor d L) ℝ)
    (u v : Tor d L → ℝ) :
    ipT ((B * A) *ᵥ u) v = ipT (A *ᵥ u) (Bᵀ *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec]; exact ipT_mulVec B (A *ᵥ u) v

lemma ipT_eta_singleton_right {d L : ℕ} [NeZero L] (v : Tor d L → ℝ) (x : Tor d L) :
    ipT v (etaT ({x} : Finset (Tor d L))) = v x := by
  unfold ipT etaT; simp

lemma mulVec_eta_singleton {d L : ℕ} [NeZero L] (M : Matrix (Tor d L) (Tor d L) ℝ)
    (x y : Tor d L) :
    (M *ᵥ etaT ({x} : Finset (Tor d L))) y = M y x := by
  simp [Matrix.mulVec, dotProduct, etaT]

private lemma ipT_pow_transpose_eq {d L : ℕ} [NeZero L] (U : Matrix (Tor d L) (Tor d L) ℝ)
    (v w : Tor d L → ℝ) (m : ℕ) :
    ipT (U *ᵥ v) ((Uᵀ ^ m) *ᵥ w) = ipT ((U ^ (m + 1)) *ᵥ v) w := by
  induction m generalizing v with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ← ipT_mulVec U, Matrix.mulVec_mulVec]
    have h := ih (U *ᵥ v)
    rw [Matrix.mulVec_mulVec] at h
    rw [← Matrix.mulVec_mulVec]
    simpa [pow_succ, Matrix.mul_assoc] using h

private lemma matrix_pow_sub_pow {α : Type*} [Fintype α] [DecidableEq α]
    (B A : Matrix α α ℝ) (m : ℕ) :
    B ^ m - A ^ m = ∑ r ∈ Finset.range m, B ^ r * (B - A) * A ^ (m - 1 - r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have hstep : B ^ (m + 1) - A ^ (m + 1) =
        B * (B ^ m - A ^ m) + (B - A) * A ^ m := by
      simp only [pow_succ', Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [hstep, ih, Matrix.mul_sum, pow_zero, Matrix.one_mul, Nat.add_sub_cancel, Nat.sub_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    simp only [pow_succ', Matrix.mul_assoc]
    have hidx : m - 1 - r = m - (r + 1) := by omega
    rw [hidx]

private lemma bernoulli_sub_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) :
    1 - (1 - q) ^ k ≤ (k : ℝ) * q := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    have h1q0 : 0 ≤ 1 - q := by linarith
    have hpow1 : (1 - q) ^ k ≤ 1 := pow_le_one₀ h1q0 (by linarith)
    rw [pow_succ]
    nlinarith

/-! ## Section 1: Exact `n`-step Decomposition of `returnRate s₀ {0}` -/

/-- Exact `n`-step decomposition of `returnRate s₀ {0}` into the first `n` powers of `Kext`,
with delayed-return tail `ipT (K^n *ᵥ etaT {0}) g`, survival-factor error `n^2 * q`,
and first-return overcount `∑_{j=1}^n ∑_{i=1}^{j-1} (K^i) 0 0 * (K^(j-i)) 0 0`. -/
theorem returnRate_nstep_decomp {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β q : ℝ} (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) (hn : 1 ≤ n) :
    let s₀ : Fin (numLayers d N) := ⟨0, numLayers_pos hd hN⟩
    let T₀ : Finset (Tor d L) := {0}
    let hT₀ : T₀.Nonempty := Finset.singleton_nonempty 0
    let K := fun ω => Kext hL hd hN β s₀ T₀ ω
    let g := fun ω => (mkKilledData hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω).f - etaT T₀
    |returnRate hL hd hN β q s₀ T₀ -
      ∑ j ∈ Finset.Icc 1 n, cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => ((K ω) ^ j) 0 0)| ≤
    cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => ipT (((K ω) ^ n) *ᵥ etaT T₀) (g ω)) +
      (n : ℝ) ^ 2 * q +
      ∑ j ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 (j - 1),
        cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => ((K ω) ^ i) 0 0 * ((K ω) ^ (j - i)) 0 0) := by
  intro s₀ T₀ hT₀ K g
  have hret := card_mul_returnRate_eq_cfgExp_ip_Uf hL hd hN hβ hq0 hq1 s₀ T₀ hT₀
  simp only [T₀, Finset.card_singleton, Nat.cast_one, one_mul] at hret
  -- Pointwise bound for every `ω`:
  have hpt : ∀ ω : SwCfg d L N hd,
      |ipT (Uext hL hd hN β q s₀ T₀ ω *ᵥ etaT T₀)
          (mkKilledData hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω).f -
        ∑ j ∈ Finset.Icc 1 n, ((K ω) ^ j) 0 0| ≤
      ipT (((K ω) ^ n) *ᵥ etaT T₀) (g ω) + (n : ℝ) ^ 2 * q +
        ∑ j ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 (j - 1), ((K ω) ^ i) 0 0 * ((K ω) ^ (j - i)) 0 0 := by
    intro ω
    let kd := mkKilledData hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω
    let U := Uext hL hd hN β q s₀ T₀ ω
    have hKds := Kext_doubly_stoch hL hd hN hβ s₀ T₀ ω
    have hK_pow_nn : ∀ k y x, 0 ≤ ((K ω) ^ k) y x := by
      intro k; induction k with
      | zero => intro y x; by_cases h : y = x <;> simp [h]
      | succ k ih =>
        intro y x; rw [pow_succ', Matrix.mul_apply]
        exact Finset.sum_nonneg (fun z _ => mul_nonneg (hKds.1 y z) (ih z x))
    have hK_pow_col : ∀ k x, ∑ y : Tor d L, ((K ω) ^ k) y x = 1 := by
      intro k; induction k with
      | zero => intro x; simp [Matrix.one_apply]
      | succ k ih =>
        intro x; simp_rw [pow_succ', Matrix.mul_apply]
        rw [Finset.sum_comm]
        calc ∑ z : Tor d L, ∑ y : Tor d L, K ω y z * ((K ω) ^ k) z x
            = ∑ z : Tor d L, (∑ y : Tor d L, K ω y z) * ((K ω) ^ k) z x := by
              apply Finset.sum_congr rfl; intro z _; rw [Finset.sum_mul]
          _ = ∑ z : Tor d L, ((K ω) ^ k) z x := by
              apply Finset.sum_congr rfl; intro z _; rw [hKds.2.2 z, one_mul]
          _ = 1 := ih x
    have hK_pow_le1 : ∀ k y x, ((K ω) ^ k) y x ≤ 1 := fun k y x => by
      have h1 : ((K ω) ^ k) y x ≤ ∑ z : Tor d L, ((K ω) ^ k) z x :=
        Finset.single_le_sum (fun z _ => hK_pow_nn k z x) (Finset.mem_univ y)
      rw [hK_pow_col k x] at h1; exact h1
    have hU_nn : ∀ y x, 0 ≤ U y x := fun y x => by
      unfold U Uext; simp only [Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg (by linarith only [hq1]) (hKds.1 y x)
    have hU_pow_le_K : ∀ k y x, 0 ≤ (U ^ k) y x ∧ (U ^ k) y x ≤ ((K ω) ^ k) y x := by
      intro k y x
      have hpow : (U ^ k) y x = (1 - q) ^ k * ((K ω) ^ k) y x := by
        show (Uext hL hd hN β q s₀ T₀ ω ^ k) y x = _
        rw [Uext_pow_eq_smul_Kext_pow]; rfl
      rw [hpow]
      have h1q : 0 ≤ (1 - q) ^ k := pow_nonneg (by linarith only [hq1]) k
      have h1q1 : (1 - q) ^ k ≤ 1 := pow_le_one₀ (by linarith only [hq1]) (by linarith only [hq0])
      exact ⟨mul_nonneg h1q (hK_pow_nn k y x), mul_le_of_le_one_left (hK_pow_nn k y x) h1q1⟩
    have hA_bounds : ∀ y x, 0 ≤ kd.A y x ∧ kd.A y x ≤ Uᵀ y x := by
      intro y x; rw [kd.hA_def]; dsimp only
      split_ifs
      · exact ⟨le_rfl, hU_nn x y⟩
      · exact ⟨hU_nn x y, le_rfl⟩
    have hApow_le : ∀ (k : ℕ) (v : Tor d L → ℝ), (∀ z, 0 ≤ v z) →
        ∀ x, 0 ≤ ((kd.A ^ k) *ᵥ v) x ∧ ((kd.A ^ k) *ᵥ v) x ≤ ((Uᵀ ^ k) *ᵥ v) x := by
      intro k v hv
      induction k with
      | zero => intro x; simp [hv x]
      | succ k ih =>
        intro x
        rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ', ← Matrix.mulVec_mulVec]
        simp only [Matrix.mulVec, dotProduct]
        refine ⟨Finset.sum_nonneg (fun z _ => mul_nonneg (hA_bounds x z).1 (ih z).1),
          Finset.sum_le_sum (fun z _ => mul_le_mul (hA_bounds x z).2 (ih z).2 (ih z).1 (hU_nn z x))⟩
    -- (1) `kd.A *ᵥ kd.f = g ω`:
    have hAf_eq_g : kd.A *ᵥ kd.f = g ω := by
      funext x
      by_cases hx : x ∈ T₀
      · simp only [Matrix.mulVec, dotProduct, kd.hA_def]
        have hzero : ∑ y : Tor d L, (if x ∈ T₀ then (0 : ℝ) else Uext hL hd hN β q s₀ T₀ ω y x) * kd.f y = 0 := by
          simp [hx]
        rw [hzero]
        have hg0 : g ω x = 0 := by
          show kd.f x - etaT T₀ x = 0
          simp only [etaT, hx, ite_true, kd.hf_on_T x hx, sub_self]
        rw [hg0]
      · simp only [Matrix.mulVec, dotProduct, kd.hA_def]
        have hoff := kd.hf_off_T x hx
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hoff
        have hgx : g ω x = kd.f x := by
          show kd.f x - etaT T₀ x = kd.f x
          simp only [etaT, hx, ite_false, sub_zero]
        rw [hgx, hoff]
        apply Finset.sum_congr rfl; intro y _; simp [hx]
    have hg_nn : ∀ x, 0 ≤ g ω x := by
      intro x
      by_cases hx : x ∈ T₀
      · have : g ω x = 0 := by
          show kd.f x - etaT T₀ x = 0
          simp only [etaT, hx, ite_true, kd.hf_on_T x hx, sub_self]
        rw [this]
      · have : g ω x = kd.f x := by
          show kd.f x - etaT T₀ x = kd.f x
          simp only [etaT, hx, ite_false, sub_zero]
        rw [this]; exact (kd.hf_bounds x).1
    -- (2) Split `kd.f = (∑ k ∈ range n, A^k *ᵥ etaT) + A^n *ᵥ f`:
    have hf_split : kd.f = (∑ k ∈ Finset.range n, (kd.A ^ k) *ᵥ etaT T₀) + (kd.A ^ n) *ᵥ kd.f := by
      have hshift : HasSum (fun k : ℕ => (kd.A ^ (k + n)) *ᵥ etaT T₀)
          (kd.f - ∑ k ∈ Finset.range n, (kd.A ^ k) *ᵥ etaT T₀) :=
        (hasSum_nat_add_iff' n).mpr kd.hf_sum
      let Lmap : (Tor d L → ℝ) →ₗ[ℝ] (Tor d L → ℝ) := Matrix.mulVecLin (kd.A ^ n)
      have hcont : Continuous Lmap := LinearMap.continuous_of_finiteDimensional Lmap
      have hmap : HasSum (fun k : ℕ => (kd.A ^ n) *ᵥ ((kd.A ^ k) *ᵥ etaT T₀))
          ((kd.A ^ n) *ᵥ kd.f) :=
        kd.hf_sum.map Lmap.toAddMonoidHom hcont
      have hmap' : HasSum (fun k : ℕ => (kd.A ^ (k + n)) *ᵥ etaT T₀) ((kd.A ^ n) *ᵥ kd.f) :=
        hmap.congr_fun (fun k => by rw [Matrix.mulVec_mulVec, ← pow_add, add_comm])
      have heq := hshift.unique hmap'
      exact eq_add_of_sub_eq' heq
    -- (3) Expand `ipT (U *ᵥ etaT) f`:
    let F : ℕ → ℝ := fun j => ipT (U *ᵥ etaT T₀) ((kd.A ^ (j - 1)) *ᵥ etaT T₀)
    have hip_split : ipT (U *ᵥ etaT T₀) kd.f =
        (∑ j ∈ Finset.Icc 1 n, F j) + ipT (U *ᵥ etaT T₀) ((kd.A ^ n) *ᵥ kd.f) := by
      conv_lhs => rw [hf_split]
      unfold ipT
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, Finset.sum_apply, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_nbij' (fun k => k + 1) (fun j => j - 1) ?_ ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      · intro k _; omega
      · intro j hj; rw [Finset.mem_Icc] at hj; omega
      · intro k _; simp [F, ipT]
    -- (4) Tail bound `0 ≤ ipT (U *ᵥ etaT) (A^n *ᵥ f) ≤ ipT (K^n *ᵥ etaT) g`:
    have htail_nn : 0 ≤ ipT (U *ᵥ etaT T₀) ((kd.A ^ n) *ᵥ kd.f) := by
      unfold ipT
      apply Finset.sum_nonneg; intro x _
      apply mul_nonneg
      · rw [mulVec_eta_singleton]; exact hU_nn x 0
      · exact (hApow_le n kd.f (fun z => (kd.hf_bounds z).1) x).1
    have htail_le : ipT (U *ᵥ etaT T₀) ((kd.A ^ n) *ᵥ kd.f) ≤ ipT (((K ω) ^ n) *ᵥ etaT T₀) (g ω) := by
      have hAnf : (kd.A ^ n) *ᵥ kd.f = (kd.A ^ (n - 1)) *ᵥ (g ω) := by
        have h1 : n = (n - 1) + 1 := by omega
        conv_lhs => rw [h1, pow_succ, ← Matrix.mulVec_mulVec, hAf_eq_g]
      rw [hAnf]
      have hle1 : ipT (U *ᵥ etaT T₀) ((kd.A ^ (n - 1)) *ᵥ g ω) ≤
          ipT (U *ᵥ etaT T₀) ((Uᵀ ^ (n - 1)) *ᵥ g ω) := by
        unfold ipT
        apply Finset.sum_le_sum; intro x _
        apply mul_le_mul_of_nonneg_left (hApow_le (n - 1) (g ω) hg_nn x).2
        rw [mulVec_eta_singleton]; exact hU_nn x 0
      have heq2 : ipT (U *ᵥ etaT T₀) ((Uᵀ ^ (n - 1)) *ᵥ g ω) = ipT ((U ^ n) *ᵥ etaT T₀) (g ω) := by
        rw [ipT_pow_transpose_eq, show n - 1 + 1 = n by omega]
      have hle3 : ipT ((U ^ n) *ᵥ etaT T₀) (g ω) ≤ ipT (((K ω) ^ n) *ᵥ etaT T₀) (g ω) := by
        unfold ipT
        apply Finset.sum_le_sum; intro x _
        rw [mulVec_eta_singleton, mulVec_eta_singleton]
        exact mul_le_mul_of_nonneg_right (hU_pow_le_K n x 0).2 (hg_nn x)
      exact hle1.trans (heq2.le.trans hle3)
    -- (5) Overcount bound for each `1 ≤ j ≤ n`:
    have hover : ∀ j ∈ Finset.Icc 1 n,
        0 ≤ (U ^ j) 0 0 - F j ∧
        (U ^ j) 0 0 - F j ≤ ∑ i ∈ Finset.Icc 1 (j - 1), ((K ω) ^ i) 0 0 * ((K ω) ^ (j - i)) 0 0 := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hUj_eq : (U ^ j) 0 0 = ipT (U *ᵥ etaT T₀) ((Uᵀ ^ (j - 1)) *ᵥ etaT T₀) := by
        rw [ipT_pow_transpose_eq, show j - 1 + 1 = j by omega, ipT_eta_singleton_right,
          mulVec_eta_singleton]
      have heta_nn : ∀ z, 0 ≤ etaT T₀ z := fun z => by unfold etaT; split_ifs <;> norm_num
      constructor
      · rw [hUj_eq]; unfold F ipT
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_nonneg; intro x _
        rw [← mul_sub]
        apply mul_nonneg
        · rw [mulVec_eta_singleton]; exact hU_nn x 0
        · linarith only [(hApow_le (j - 1) (etaT T₀) heta_nn x).2]
      · rw [hUj_eq]; unfold F
        have hdiff_ip : ipT (U *ᵥ etaT T₀) ((Uᵀ ^ (j - 1)) *ᵥ etaT T₀) -
            ipT (U *ᵥ etaT T₀) ((kd.A ^ (j - 1)) *ᵥ etaT T₀) =
            ipT (U *ᵥ etaT T₀) (((Uᵀ ^ (j - 1) - kd.A ^ (j - 1)) *ᵥ etaT T₀)) := by
          unfold ipT; rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro x _
          rw [Matrix.sub_mulVec, Pi.sub_apply, mul_sub]
        rw [hdiff_ip, matrix_pow_sub_pow Uᵀ kd.A (j - 1)]
        have hsum_ip : ipT (U *ᵥ etaT T₀)
            ((∑ r ∈ Finset.range (j - 1), Uᵀ ^ r * (Uᵀ - kd.A) * kd.A ^ (j - 1 - 1 - r)) *ᵥ etaT T₀) =
            ∑ r ∈ Finset.range (j - 1),
              ipT (U *ᵥ etaT T₀) ((Uᵀ ^ r * (Uᵀ - kd.A) * kd.A ^ (j - 1 - 1 - r)) *ᵥ etaT T₀) := by
          unfold ipT
          simp only [Matrix.sum_mulVec, Finset.sum_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
        rw [hsum_ip]
        have hrank1 : ∀ w : Tor d L → ℝ, (Uᵀ - kd.A) *ᵥ w = ((Uᵀ *ᵥ w) 0) • etaT T₀ := by
          intro w; funext y
          simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.transpose_apply,
            Pi.smul_apply, smul_eq_mul, etaT, T₀]
          by_cases hy : y = 0
          · subst hy
            simp only [Finset.mem_singleton, ite_true, mul_one]
            apply Finset.sum_congr rfl; intro z _
            have hA0 : kd.A 0 z = 0 := by rw [kd.hA_def]; simp [T₀]
            rw [hA0, sub_zero]
          · simp only [Finset.mem_singleton, hy, ite_false, mul_zero]
            apply Finset.sum_eq_zero; intro z _
            have hAy : kd.A y z = U z y := by rw [kd.hA_def]; simp [T₀, hy, U]
            rw [hAy, sub_self, zero_mul]
        have hterm_le : ∀ r ∈ Finset.range (j - 1),
            ipT (U *ᵥ etaT T₀) ((Uᵀ ^ r * (Uᵀ - kd.A) * kd.A ^ (j - 1 - 1 - r)) *ᵥ etaT T₀) ≤
              ((K ω) ^ (r + 1)) 0 0 * ((K ω) ^ (j - (r + 1))) 0 0 := by
          intro r hr
          rw [Finset.mem_range] at hr
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hrank1,
            ipT_pow_transpose_eq]
          have hsmul : ipT ((U ^ (r + 1)) *ᵥ etaT T₀)
              (((Uᵀ *ᵥ ((kd.A ^ (j - 1 - 1 - r)) *ᵥ etaT T₀)) 0) • etaT T₀) =
              ((U ^ (r + 1)) 0 0) * ((Uᵀ *ᵥ ((kd.A ^ (j - 1 - 1 - r)) *ᵥ etaT T₀)) 0) := by
            unfold ipT; simp only [Pi.smul_apply, smul_eq_mul, etaT, T₀]
            simp only [Finset.mem_singleton, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
              Finset.mem_univ, ite_true, mulVec_eta_singleton]
          rw [hsmul]
          have h2nd_nn : 0 ≤ (Uᵀ *ᵥ ((kd.A ^ (j - 1 - 1 - r)) *ᵥ etaT T₀)) 0 := by
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
            exact Finset.sum_nonneg (fun z _ =>
              mul_nonneg (hU_nn z 0) (hApow_le (j - 1 - 1 - r) (etaT T₀) heta_nn z).1)
          have h2nd_le : (Uᵀ *ᵥ ((kd.A ^ (j - 1 - 1 - r)) *ᵥ etaT T₀)) 0 ≤
              ((K ω) ^ (j - (r + 1))) 0 0 := by
            have h1 : (Uᵀ *ᵥ ((kd.A ^ (j - 1 - 1 - r)) *ᵥ etaT T₀)) 0 ≤
                (Uᵀ *ᵥ ((Uᵀ ^ (j - 1 - 1 - r)) *ᵥ etaT T₀)) 0 := by
              simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
              exact Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left
                (hApow_le (j - 1 - 1 - r) (etaT T₀) heta_nn z).2 (hU_nn z 0))
            have h2 : (Uᵀ *ᵥ ((Uᵀ ^ (j - 1 - 1 - r)) *ᵥ etaT T₀)) 0 = (U ^ (j - (r + 1))) 0 0 := by
              rw [Matrix.mulVec_mulVec, ← pow_succ', show j - 1 - 1 - r + 1 = j - (r + 1) by omega,
                mulVec_eta_singleton, ← Matrix.transpose_pow, Matrix.transpose_apply]
            exact h1.trans (h2.le.trans (hU_pow_le_K (j - (r + 1)) 0 0).2)
          exact mul_le_mul (hU_pow_le_K (r + 1) 0 0).2 h2nd_le h2nd_nn (hK_pow_nn (r + 1) 0 0)
        calc ∑ r ∈ Finset.range (j - 1),
              ipT (U *ᵥ etaT T₀) ((Uᵀ ^ r * (Uᵀ - kd.A) * kd.A ^ (j - 1 - 1 - r)) *ᵥ etaT T₀)
            ≤ ∑ r ∈ Finset.range (j - 1), ((K ω) ^ (r + 1)) 0 0 * ((K ω) ^ (j - (r + 1))) 0 0 :=
              Finset.sum_le_sum hterm_le
          _ = ∑ i ∈ Finset.Icc 1 (j - 1), ((K ω) ^ i) 0 0 * ((K ω) ^ (j - i)) 0 0 := by
              refine Finset.sum_nbij' (fun r => r + 1) (fun i => i - 1) ?_ ?_ ?_ ?_ ?_
              · intro r hr; rw [Finset.mem_range] at hr; rw [Finset.mem_Icc]; omega
              · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
              · intro r _; omega
              · intro i hi; rw [Finset.mem_Icc] at hi; omega
              · intro r _; rfl
    -- (6) Survival factor stripping `0 ≤ (K^j) 0 0 - (U^j) 0 0 ≤ n * q`:
    have hsurv : ∀ j ∈ Finset.Icc 1 n,
        0 ≤ ((K ω) ^ j) 0 0 - (U ^ j) 0 0 ∧ ((K ω) ^ j) 0 0 - (U ^ j) 0 0 ≤ (n : ℝ) * q := by
      intro j hj
      have hj_le : j ≤ n := (Finset.mem_Icc.mp hj).2
      have hpow : (U ^ j) 0 0 = (1 - q) ^ j * ((K ω) ^ j) 0 0 := by
        show (Uext hL hd hN β q s₀ T₀ ω ^ j) 0 0 = _
        rw [Uext_pow_eq_smul_Kext_pow]; rfl
      rw [hpow]
      have h1 : ((K ω) ^ j) 0 0 - (1 - q) ^ j * ((K ω) ^ j) 0 0 =
          (1 - (1 - q) ^ j) * ((K ω) ^ j) 0 0 := by ring
      rw [h1]
      have h1q1 : (1 - q) ^ j ≤ 1 := pow_le_one₀ (by linarith only [hq1]) (by linarith only [hq0])
      constructor
      · exact mul_nonneg (by linarith only [h1q1]) (hK_pow_nn j 0 0)
      · calc (1 - (1 - q) ^ j) * ((K ω) ^ j) 0 0
            ≤ (1 - (1 - q) ^ j) * 1 := mul_le_mul_of_nonneg_left (hK_pow_le1 j 0 0) (by linarith only [h1q1])
          _ = 1 - (1 - q) ^ j := mul_one _
          _ ≤ (j : ℝ) * q := bernoulli_sub_le hq0.le hq1.le j
          _ ≤ (n : ℝ) * q := mul_le_mul_of_nonneg_right (by exact_mod_cast hj_le) hq0.le
    -- (7) Combine (3)-(6) by triangle inequality:
    rw [hip_split]
    have hdiff_eq : (∑ j ∈ Finset.Icc 1 n, F j) + ipT (U *ᵥ etaT T₀) ((kd.A ^ n) *ᵥ kd.f) -
        ∑ j ∈ Finset.Icc 1 n, ((K ω) ^ j) 0 0 =
        ipT (U *ᵥ etaT T₀) ((kd.A ^ n) *ᵥ kd.f) -
          ∑ j ∈ Finset.Icc 1 n, (((K ω) ^ j) 0 0 - (U ^ j) 0 0) -
          ∑ j ∈ Finset.Icc 1 n, ((U ^ j) 0 0 - F j) := by
      simp only [Finset.sum_sub_distrib]; ring
    rw [hdiff_eq]
    have hs1_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 n, (((K ω) ^ j) 0 0 - (U ^ j) 0 0) :=
      Finset.sum_nonneg (fun j hj => (hsurv j hj).1)
    have hs2_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 n, ((U ^ j) 0 0 - F j) :=
      Finset.sum_nonneg (fun j hj => (hover j hj).1)
    have hs1_le : ∑ j ∈ Finset.Icc 1 n, (((K ω) ^ j) 0 0 - (U ^ j) 0 0) ≤ (n : ℝ) ^ 2 * q := by
      calc _ ≤ ∑ _j ∈ Finset.Icc 1 n, ((n : ℝ) * q) := Finset.sum_le_sum (fun j hj => (hsurv j hj).2)
        _ = (n : ℝ) * ((n : ℝ) * q) := by simp [Nat.card_Icc]
        _ = (n : ℝ) ^ 2 * q := by ring
    have hs2_le : ∑ j ∈ Finset.Icc 1 n, ((U ^ j) 0 0 - F j) ≤
        ∑ j ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 (j - 1), ((K ω) ^ i) 0 0 * ((K ω) ^ (j - i)) 0 0 :=
      Finset.sum_le_sum (fun j hj => (hover j hj).2)
    rw [abs_le]
    constructor <;> linarith only [htail_nn, htail_le, hs1_nn, hs2_nn, hs1_le, hs2_le]
  -- Take `cfgExp` of `hpt`:
  rw [hret]
  have hsum_exp : ∑ j ∈ Finset.Icc 1 n,
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => ((K ω) ^ j) 0 0) =
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => ∑ j ∈ Finset.Icc 1 n, ((K ω) ^ j) 0 0) := by
    unfold cfgExp; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  rw [hsum_exp]
  have habs_exp : |cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        ipT (Uext hL hd hN β q s₀ T₀ ω *ᵥ etaT T₀)
          (mkKilledData hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω).f) -
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => ∑ j ∈ Finset.Icc 1 n, ((K ω) ^ j) 0 0)| ≤
      cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        |ipT (Uext hL hd hN β q s₀ T₀ ω *ᵥ etaT T₀)
            (mkKilledData hL hd hN hβ hq0 hq1 s₀ T₀ hT₀ ω).f -
          ∑ j ∈ Finset.Icc 1 n, ((K ω) ^ j) 0 0|) := by
    unfold cfgExp; rw [← Finset.sum_sub_distrib]
    calc |∑ ω : SwCfg d L N hd, (cfgMass β q ω * _ - cfgMass β q ω * _)|
        ≤ ∑ ω : SwCfg d L N hd, |cfgMass β q ω * _ - cfgMass β q ω * _| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ ω : SwCfg d L N hd, cfgMass β q ω * |_ - _| := by
          apply Finset.sum_congr rfl; intro ω _
          rw [← mul_sub, abs_mul, abs_of_nonneg (cfgMass_nonneg hβ hN hq0.le hq1.le ω)]
  refine habs_exp.trans ((cfgExp_mono hβ hN hq0.le hq1.le hpt).trans ?_)
  rw [cfgExp_add, cfgExp_add]
  have hconst : cfgExp (L := L) (N := N) (hd := hd) β q (fun _ => (n : ℝ) ^ 2 * q) = (n : ℝ) ^ 2 * q := by
    unfold cfgExp; rw [← Finset.sum_mul, sum_cfgMass, one_mul]
  have hsum2 : cfgExp (L := L) (N := N) (hd := hd) β q
      (fun ω => ∑ j ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 (j - 1),
        ((K ω) ^ i) 0 0 * ((K ω) ^ (j - i)) 0 0) =
      ∑ j ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 (j - 1),
        cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => ((K ω) ^ i) 0 0 * ((K ω) ^ (j - i)) 0 0) := by
    unfold cfgExp
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_comm]
  rw [hconst, hsum2]

/-! ## Section 2: Section 7.1 Delayed-Return Tail Bound (Eq. 21) -/

/-- Section 7.1 Eq. `(21)` delayed-return tail bound for any `n ≥ 1`. -/
theorem delayed_return_tail_bound {d L N : ℕ} [NeZero L] (bt : BootToolkit d)
    (hL : Even L) (hN : 0 < N) (hN6 : 6 ∣ N)
    {β q C₁ : ℝ} (hβ1 : 1 ≤ β) (hq0 : 0 < q) (hq1 : q < 1)
    (hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ))
    (hp_le : β ^ (-(9 : ℝ) / 10) ≤ bt.fc.p₀_sp)
    (hC₁ : 0 < C₁)
    (hBoot_all : ∀ (s : Fin (numLayers d N)) (F : Finset (Tor d L)),
      F.Nonempty → sparseT (3 * (bt.fc.M_sp : ℝ)) F →
      cfgProb (L := L) (N := N) (hd := bt.hd) β q
        (fun ω => F ⊆ blockedEAt hL bt.hd hN s ω) ≤ (β ^ (-(9 : ℝ) / 10)) ^ F.card)
    (hD_le : cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
      dirichletT hL bt.hd hN β q ⟨0, numLayers_pos bt.hd hN⟩ {0} ω
        ((mkKilledData hL bt.hd hN (lt_of_lt_of_le zero_lt_one hβ1) hq0 hq1
            ⟨0, numLayers_pos bt.hd hN⟩ {0} (Finset.singleton_nonempty 0) ω).f - etaT {0})) ≤
      C₁ * β ^ (-(d : ℝ) / 2))
    (n : ℕ) (hn : 1 ≤ n)
    (hLA_n : 100 * ((n : ℝ) * (max bt.A₀_all bt.C_prop * β) + 1) ≤ (L : ℝ)) :
    let s₀ : Fin (numLayers d N) := ⟨0, numLayers_pos bt.hd hN⟩
    let hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
    let A_n : ℝ := (n : ℝ) * (max bt.A₀_all bt.C_prop * β)
    let exit_n : ℝ := (n : ℝ) * ((2 * Nat.floor A_n + 1 : ℕ) : ℝ) ^ d * Real.exp (-bt.c_prop * β)
    let p := β ^ (-(9 : ℝ) / 10)
    cfgExp (L := L) (N := N) (hd := bt.hd) β q (fun ω =>
      ipT (((Kext hL bt.hd hN β s₀ {0} ω) ^ n) *ᵥ etaT {0})
        ((mkKilledData hL bt.hd hN hβpos hq0 hq1 s₀ {0} (Finset.singleton_nonempty 0) ω).f - etaT {0})) ≤
    Real.sqrt (12 * bt.fc.C_dual * C₁) * (n : ℝ) ^ ((2 - (d : ℝ)) / 4) * β ^ (-(d : ℝ) / 2) +
      exit_n +
      11 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
        bt.fc.C_sp * A_n ^ d * p ^ (2 * d) +
        bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A_n ^ bt.fc.ξ_sp)) +
      bt.fc.C_dual * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt (C₁ * β ^ (-(d : ℝ) / 2) / q) := by
  let hd := bt.hd
  intro s₀ hβpos A_n exit_n p
  let T₀ : Finset (Tor d L) := {0}
  let hT₀ : T₀.Nonempty := Finset.singleton_nonempty 0
  let P := softPins d L N ∪ testPins s₀ T₀
  let g : SwCfg d L N hd → Tor d L → ℝ := fun ω =>
    (mkKilledData hL hd hN hβpos hq0 hq1 s₀ T₀ hT₀ ω).f - etaT T₀
  let A₁ : ℝ := max bt.A₀_all bt.C_prop * β
  let s_n : ℝ := Real.sqrt ((n : ℝ) * β)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hCA1 : 1 ≤ max bt.A₀_all bt.C_prop := le_trans bt.hC_prop (le_max_right _ _)
  have hA₁_prop : bt.C_prop * β ≤ A₁ := mul_le_mul_of_nonneg_right (le_max_right _ _) hβpos.le
  have hA_all : bt.A₀_all ≤ A_n := by
    have h1 : bt.A₀_all ≤ max bt.A₀_all bt.C_prop := le_max_left _ _
    have h2 : max bt.A₀_all bt.C_prop ≤ A₁ := by
      unfold A₁; exact le_mul_of_one_le_right (by linarith only [hCA1]) hβ1
    exact h1.trans (h2.trans (le_mul_of_one_le_left (by unfold A₁; positivity) hn_ge1))
  have hs_ge1 : 1 ≤ s_n := by
    unfold s_n
    have h1 : (1 : ℝ) ≤ (n : ℝ) * β := by nlinarith only [hn_ge1, hβ1]
    simpa using Real.sqrt_le_sqrt h1
  have hs_leA : s_n ≤ A_n := by
    have hnb : (1 : ℝ) ≤ (n : ℝ) * β := by nlinarith only [hn_ge1, hβ1]
    have hsq : s_n ≤ (n : ℝ) * β := by
      have h1 : s_n ^ 2 ≤ ((n : ℝ) * β) ^ 2 := by
        unfold s_n; rw [Real.sq_sqrt (by positivity)]; nlinarith only [hnb]
      have hsn0 : 0 ≤ s_n := Real.sqrt_nonneg _
      nlinarith only [h1, hsn0, hnb]
    have h2 : (n : ℝ) * β ≤ A_n := by
      unfold A_n
      calc (n : ℝ) * β = (n : ℝ) * (1 * β) := by ring
        _ ≤ (n : ℝ) * (max bt.A₀_all bt.C_prop * β) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCA1 hβpos.le) hn_pos.le
    linarith only [hsq, h2]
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
    have hf := (mkKilledData hL hd hN hβpos hq0 hq1 s₀ T₀ hT₀ ω).hf_bounds v
    simp only [g, Pi.sub_apply, etaT]; rw [abs_le]; split_ifs <;> constructor <;> linarith only [hf.1, hf.2]
  have hN_norm_le : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => normSqT (g ω)) ≤
      C₁ * β ^ (-(d : ℝ) / 2) / q := by
    rw [le_div_iff₀ hq0, mul_comm, ← cfgExp_const_mul]
    refine (cfgExp_mono hβpos hN hq0.le hq1.le (fun ω => ?_)).trans hD_le
    have hsq : normSqT (g ω) = ipT (g ω) (g ω) := by unfold normSqT ipT; simp_rw [sq]
    rw [hsq]
    exact (mkKilledData hL hd hN hβpos hq0 hq1 s₀ T₀ hT₀ ω).hD_coercive (g ω)
  let tail : ℝ := cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
    ipT (((Kext hL hd hN β s₀ T₀ ω) ^ n) *ᵥ etaT T₀) (g ω))
  let E_raw : Fin M3 → ℝ := fun u =>
    let r_bwd := M3 + u.val
    cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
      if JumpFreeRound hL hd hN P ω (cycLayer s₀ (2 * d * (N - 1 - r_bwd))) then
        dirAll (blockedAtLayer hL hd hN P (cycLayer s₀ (2 * d * (N - 1 - r_bwd))) ω)
          ((extSegMat hL hd hN β P ω (cycLayer s₀ (2 * d * (N - r_bwd))) (2 * d * r_bwd))ᵀ *ᵥ g ω)
      else 0)
  have hE_nn : ∀ u : Fin M3, 0 ≤ E_raw u := fun u =>
    cfgExp_nonneg hβpos hN hq0.le hq1.le (fun ω => by split_ifs <;> [exact dirAll_nonneg _ _; exact le_rfl])
  -- Bound `tail` for every slice `u : Fin M3` using `cfgExp_slice_pairing`:
  have hslice : ∀ u : Fin M3,
      tail ≤ exit_n +
        11 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
          bt.fc.C_sp * A_n ^ d * p ^ (2 * d) +
          bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A_n ^ bt.fc.ξ_sp)) +
        Real.sqrt (bt.fc.C_dual * s_n ^ ((2 : ℝ) - (d : ℝ)) * E_raw u) +
        bt.fc.C_dual * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt (C₁ * β ^ (-(d : ℝ) / 2) / q) := by
    intro u
    let r_bwd := M3 + u.val
    let R_fwd := n * N - r_bwd
    have hr_bwd_lt : r_bwd < N := by omega
    have hR_ge : n * M3 ≤ R_fwd := by
      have h1 : r_bwd < 2 * M3 := by omega
      have h3 : 3 * M3 = N := by omega
      have h4 : 3 * (n * M3) = n * N := by rw [← h3]; ring
      have h5 : 2 * M3 ≤ 2 * (n * M3) := by
        have : M3 ≤ n * M3 := Nat.le_mul_of_pos_left M3 (by omega)
        omega
      dsimp only [R_fwd]; omega
    have hR_ge2 : 2 ≤ R_fwd := by
      have : M3 ≤ n * M3 := Nat.le_mul_of_pos_left M3 (by omega)
      omega
    have hR_le : R_fwd ≤ n * N := Nat.sub_le _ _
    let s_mid := cycLayer s₀ (2 * d * R_fwd)
    let s_blk := cycLayer s₀ (2 * d * (N - 1 - r_bwd))
    have hs_mid_eq : s_mid = cycLayer s₀ (2 * d * (N - r_bwd)) := by
      dsimp only [s_mid]
      have hsplit : 2 * d * R_fwd = (n - 1) * numLayers d N + 2 * d * (N - r_bwd) := by
        unfold numLayers
        have : R_fwd = (n - 1) * N + (N - r_bwd) := by
          have : n * N = (n - 1) * N + N := by
            cases n with
            | zero => omega
            | succ k => simp [Nat.add_mul]
          omega
        rw [this]; ring
      rw [hsplit, ← cycLayer_add_val, cycLayer_mul_numLayers]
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
        C₁ * β ^ (-(d : ℝ) / 2) / q :=
      (cfgExp_mono hβpos hN hq0.le hq1.le
        (fun ω => extSegMat_transpose_normSq_le hL hd hN hβpos P ω _ _ (g ω))).trans hN_norm_le
    have hScale : ((R_fwd : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) ≤
        (3 : ℝ) ^ ((d : ℝ) / 2) * s_n ^ (-(d : ℝ)) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hR_cast : (n : ℝ) * ((N : ℝ) / 3) ≤ (R_fwd : ℝ) := by
        rw [← hM3_cast]; exact_mod_cast hR_ge
      have hratio : (n : ℝ) * β / 3 ≤ (R_fwd : ℝ) * β / (N : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hNpos]; nlinarith only [hR_cast, hβpos]
      have hR_pos : (0 : ℝ) < (R_fwd : ℝ) := Nat.cast_pos.mpr (by omega)
      have hneg : -(d : ℝ) / 2 < 0 := by
        have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
        linarith only [this]
      have h1 : ((R_fwd : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) ≤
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
      linarith only [h1, h2]
    have hBlkEq : ∀ ω, JumpFreeRound hL hd hN P ω s_blk →
        blockedAtLayer hL hd hN P s_blk ω = blockedAtLayer hL hd hN P s_mid ω := by
      intro ω hjf
      have hstep := blockedAtLayer_const_of_jumpFreeRound hL hd hN s₀ T₀ ω s_blk hjf (2 * d) le_rfl
      have hcyc : cycLayer s_blk (2 * d) = s_mid := by
        rw [hs_mid_eq]; dsimp only [s_blk]; rw [cycLayer_add_val]; congr 1
        have : N - 1 - r_bwd + 1 = N - r_bwd := by omega
        calc 2 * d * (N - 1 - r_bwd) + 2 * d = 2 * d * (N - 1 - r_bwd + 1) := by ring
          _ = 2 * d * (N - r_bwd) := by rw [this]
      rw [hcyc] at hstep; exact hstep.symm
    have hpair := (cfgExp_slice_pairing bt hL hN hβpos hq0.le hq1.le hN_big hA_all hs_ge1 hs_leA hLA_n
      hp0 hp_le hBoot_all s₀ T₀ T₀ false s₀ s_blk hR_ge2 hScale hBlkEq
      (fun ω v hv => testPin_not_mem_blockedAtLayer hL hd hN s₀ T₀ ω hv)
      (fun x₀ => by
        simpa [A_n, A₁, exit_n] using
          (bt.hExitMulti hL hN hβ1 hq0.le hq1.le P x₀ hA₁_prop s₀ n hR_le).1)
      Y_raw hY_bd).1
    simp only [Bool.false_eq_true, ite_false, T₀, Finset.card_singleton, Nat.cast_one, one_mul,
      one_pow, mul_one] at hpair
    have hE_eq : cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        if JumpFreeRound hL hd hN (softPins d L N ∪ testPins s₀ {0}) ω s_blk then
          dirAll (blockedAtLayer hL hd hN (softPins d L N ∪ testPins s₀ {0}) s_blk ω) (Y_raw ω)
        else 0) = E_raw u := by
      dsimp only [E_raw, Y_raw, P, T₀]; rw [hs_mid_eq]
    have htail_eq : tail = cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
        ipT (extSegMat hL hd hN β (softPins d L N ∪ testPins s₀ {0}) ω s₀ (2 * d * R_fwd) *ᵥ etaT {0})
          (Y_raw ω)) := by
      unfold tail cfgExp; apply Finset.sum_congr rfl; intro ω _; congr 1
      dsimp only [Y_raw, P, T₀]
      rw [Kext_pow_eq_extSegMat]
      have hseg : extSegMat hL hd hN β (softPins d L N ∪ testPins s₀ {0}) ω s₀ (2 * d * (n * N)) =
          extSegMat hL hd hN β (softPins d L N ∪ testPins s₀ {0}) ω s_mid (2 * d * r_bwd) *
            extSegMat hL hd hN β (softPins d L N ∪ testPins s₀ {0}) ω s₀ (2 * d * R_fwd) := by
        rw [extSegMat_add]; congr 1
        have : R_fwd + r_bwd = n * N := by omega
        calc 2 * d * (n * N) = 2 * d * (R_fwd + r_bwd) := by rw [this]
          _ = 2 * d * R_fwd + 2 * d * r_bwd := by ring
      rw [hseg, ipT_mul_mulVec_l]
    have hex_eq : (n : ℝ) * (2 * (Nat.floor ((n : ℝ) * (max bt.A₀_all bt.C_prop * β)) : ℝ) + 1) ^ d *
        Real.exp (-(bt.c_prop * β)) = exit_n := by
      unfold exit_n A_n; push_cast; rw [neg_mul]
    rw [hE_eq, hex_eq] at hpair
    rw [htail_eq]
    have hterm3 : bt.fc.C_dual * (L : ℝ) ^ (-(d : ℝ) / 2) *
        Real.sqrt (cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => normSqT (Y_raw ω))) ≤
        bt.fc.C_dual * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt (C₁ * β ^ (-(d : ℝ) / 2) / q) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hY_norm)
        (mul_nonneg bt.fc.hC_dual.le (Real.rpow_nonneg (Nat.cast_nonneg L) _))
    linarith only [hpair, hterm3]
  -- Average `hslice` over `u : Fin M3` and apply Cauchy-Schwarz to `∑ √(a * E_raw u)`:
  have hsum_E : (β / (N : ℝ)) * ∑ u : Fin M3, E_raw u ≤ 4 * C₁ * β ^ (-(d : ℝ) / 2) := by
    let emb : Fin M3 → Fin N := fun u => ⟨M3 + u.val, by omega⟩
    have hemb_inj : Function.Injective emb := fun a b h => by
      have := congrArg Fin.val h; dsimp only [emb] at this; exact Fin.ext (by omega)
    have hpt : ∀ ω : SwCfg d L N hd,
        (β / (N : ℝ)) * ∑ u : Fin M3,
          (if JumpFreeRound hL hd hN P ω (cycLayer s₀ (2 * d * (N - 1 - (M3 + u.val)))) then
            dirAll (blockedAtLayer hL hd hN P (cycLayer s₀ (2 * d * (N - 1 - (M3 + u.val)))) ω)
              ((extSegMat hL hd hN β P ω (cycLayer s₀ (2 * d * (N - (M3 + u.val)))) (2 * d * (M3 + u.val)))ᵀ *ᵥ g ω)
          else 0) ≤ 4 * dirichletT hL hd hN β q s₀ T₀ ω (g ω) := by
      intro ω
      refine le_trans ?_ (sum_jumpFree_dirAll_bwd_le_dirichletT hL hd hN hβpos hq0.le hq1.le hN_big s₀ T₀ ω (g ω))
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hsub_eq : ∑ u : Fin M3,
          (if JumpFreeRound hL hd hN P ω (cycLayer s₀ (2 * d * (N - 1 - (M3 + u.val)))) then
            dirAll (blockedAtLayer hL hd hN P (cycLayer s₀ (2 * d * (N - 1 - (M3 + u.val)))) ω)
              ((extSegMat hL hd hN β P ω (cycLayer s₀ (2 * d * (N - (M3 + u.val)))) (2 * d * (M3 + u.val)))ᵀ *ᵥ g ω)
          else 0) =
          ∑ r ∈ Finset.univ.image emb,
          (if JumpFreeRound hL hd hN P ω (cycLayer s₀ (2 * d * (N - 1 - r.val))) then
            dirAll (blockedAtLayer hL hd hN P (cycLayer s₀ (2 * d * (N - 1 - r.val))) ω)
              ((extSegMat hL hd hN β P ω (cycLayer s₀ (2 * d * (N - r.val))) (2 * d * r.val))ᵀ *ᵥ g ω)
          else 0) :=
        (Finset.sum_image (f := fun r : Fin N =>
          if JumpFreeRound hL hd hN P ω (cycLayer s₀ (2 * d * (N - 1 - r.val))) then
            dirAll (blockedAtLayer hL hd hN P (cycLayer s₀ (2 * d * (N - 1 - r.val))) ω)
              ((extSegMat hL hd hN β P ω (cycLayer s₀ (2 * d * (N - r.val))) (2 * d * r.val))ᵀ *ᵥ g ω)
          else 0) (fun a _ b _ h => hemb_inj h)).symm
      rw [hsub_eq]
      exact Finset.sum_le_univ_sum_of_nonneg (fun r => by split_ifs <;> [exact dirAll_nonneg _ _; exact le_rfl])
    have hExp := cfgExp_mono hβpos hN hq0.le hq1.le hpt
    rw [cfgExp_const_mul, cfgExp_const_mul, cfgExp_sum_fin] at hExp
    have h4 : 4 * cfgExp (L := L) (N := N) (hd := hd) β q (fun ω => dirichletT hL hd hN β q s₀ T₀ ω (g ω)) ≤
        4 * (C₁ * β ^ (-(d : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left hD_le (by norm_num)
    have hE_eq' : (∑ u : Fin M3, E_raw u) =
        ∑ i : Fin M3, cfgExp (L := L) (N := N) (hd := hd) β q (fun ω =>
          if JumpFreeRound hL hd hN P ω (cycLayer s₀ (2 * d * (N - 1 - (M3 + i.val)))) then
            dirAll (blockedAtLayer hL hd hN P (cycLayer s₀ (2 * d * (N - 1 - (M3 + i.val)))) ω)
              ((extSegMat hL hd hN β P ω (cycLayer s₀ (2 * d * (N - (M3 + i.val)))) (2 * d * (M3 + i.val)))ᵀ *ᵥ g ω)
          else 0) := rfl
    rw [hE_eq']; nlinarith only [hExp, h4]
  have hM3_posR : (0 : ℝ) < (M3 : ℝ) := Nat.cast_pos.mpr hM3_pos
  have havg_E : (∑ u : Fin M3, E_raw u) / (M3 : ℝ) ≤ 12 * C₁ * β ^ (-(d : ℝ) / 2) / β := by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [hM3_cast, div_div_eq_mul_div, div_le_div_iff₀ hNpos hβpos]
    have hmul := (mul_le_mul_iff_right₀ hNpos).mpr hsum_E
    have h1 : (β / (N : ℝ)) * (∑ u : Fin M3, E_raw u) * (N : ℝ) = β * ∑ u : Fin M3, E_raw u := by
      field_simp
    nlinarith only [hmul, h1]
  let a_c : ℝ := bt.fc.C_dual * s_n ^ ((2 : ℝ) - (d : ℝ))
  have ha_nn : 0 ≤ a_c := mul_nonneg bt.fc.hC_dual.le (Real.rpow_nonneg (by linarith only [hs_ge1]) _)
  have havg_sqrt : (∑ u : Fin M3, Real.sqrt (a_c * E_raw u)) / (M3 : ℝ) ≤
      Real.sqrt (12 * bt.fc.C_dual * C₁) * (n : ℝ) ^ ((2 - (d : ℝ)) / 4) * β ^ (-(d : ℝ) / 2) := by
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
        (Real.sqrt (12 * bt.fc.C_dual * C₁) * (n : ℝ) ^ ((2 - (d : ℝ)) / 4) * β ^ (-(d : ℝ) / 2)) ^ 2 := by
      have h1 : a_c * ((∑ u : Fin M3, E_raw u) / (M3 : ℝ)) ≤
          a_c * (12 * C₁ * β ^ (-(d : ℝ) / 2) / β) := mul_le_mul_of_nonneg_left havg_E ha_nn
      have h2 : a_c * (12 * C₁ * β ^ (-(d : ℝ) / 2) / β) =
          (Real.sqrt (12 * bt.fc.C_dual * C₁) * (n : ℝ) ^ ((2 - (d : ℝ)) / 4) * β ^ (-(d : ℝ) / 2)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by have := bt.fc.hC_dual; positivity)]
        unfold a_c s_n
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_nonneg hn_pos.le hβpos.le),
          Real.mul_rpow hn_pos.le hβpos.le]
        have hn_sq : ((n : ℝ) ^ ((2 - (d : ℝ)) / 4)) ^ 2 = (n : ℝ) ^ ((1 / 2 : ℝ) * (2 - (d : ℝ))) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]; congr 1; push_cast; ring
        have hβ_sq : (β ^ (-(d : ℝ) / 2)) ^ 2 = β ^ (-(d : ℝ)) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hβpos.le]; congr 1; push_cast; ring
        have hβ_comb : β ^ ((1 / 2 : ℝ) * (2 - (d : ℝ))) * (β ^ (-(d : ℝ) / 2) / β) = β ^ (-(d : ℝ)) := by
          rw [div_eq_mul_inv (β ^ (-(d : ℝ) / 2)) β, ← Real.rpow_neg_one β,
            ← Real.rpow_add hβpos, ← Real.rpow_add hβpos]
          congr 1; ring
        rw [hn_sq, hβ_sq]
        calc bt.fc.C_dual * ((n : ℝ) ^ ((1 / 2 : ℝ) * (2 - (d : ℝ))) * β ^ ((1 / 2 : ℝ) * (2 - (d : ℝ)))) *
              (12 * C₁ * β ^ (-(d : ℝ) / 2) / β)
            = 12 * bt.fc.C_dual * C₁ * (n : ℝ) ^ ((1 / 2 : ℝ) * (2 - (d : ℝ))) *
                (β ^ ((1 / 2 : ℝ) * (2 - (d : ℝ))) * (β ^ (-(d : ℝ) / 2) / β)) := by ring
          _ = 12 * bt.fc.C_dual * C₁ * (n : ℝ) ^ ((1 / 2 : ℝ) * (2 - (d : ℝ))) * β ^ (-(d : ℝ)) := by
                rw [hβ_comb]
      linarith only [h1, h2]
    have hRHS_nn : 0 ≤ Real.sqrt (12 * bt.fc.C_dual * C₁) * (n : ℝ) ^ ((2 - (d : ℝ)) / 4) * β ^ (-(d : ℝ) / 2) :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hn_pos.le _)) (Real.rpow_nonneg hβpos.le _)
    have hsq_le : ((∑ u : Fin M3, Real.sqrt (a_c * E_raw u)) / (M3 : ℝ)) ^ 2 ≤
        (Real.sqrt (12 * bt.fc.C_dual * C₁) * (n : ℝ) ^ ((2 - (d : ℝ)) / 4) * β ^ (-(d : ℝ) / 2)) ^ 2 :=
      hdiv_sq.trans hprod_le
    have hLHS_nn : 0 ≤ (∑ u : Fin M3, Real.sqrt (a_c * E_raw u)) / (M3 : ℝ) :=
      div_nonneg (Finset.sum_nonneg (fun u _ => Real.sqrt_nonneg (a_c * E_raw u))) hM3_posR.le
    nlinarith only [hsq_le, hRHS_nn, hLHS_nn]
  -- Sum `hslice` over `u : Fin M3` and divide by `M3`:
  have hsum_slice := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M3))) (fun u _ => hslice u)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum_slice
  have hdiv := div_le_div_of_nonneg_right hsum_slice hM3_posR.le
  have hdiv_lhs : (M3 : ℝ) * tail / (M3 : ℝ) = tail := mul_div_cancel_left₀ tail hM3_posR.ne'
  have hdiv_rhs : ((M3 : ℝ) * exit_n +
      (M3 : ℝ) * (11 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
        bt.fc.C_sp * A_n ^ d * p ^ (2 * d) +
        bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A_n ^ bt.fc.ξ_sp))) +
      ∑ u : Fin M3, Real.sqrt (a_c * E_raw u) +
      (M3 : ℝ) * (bt.fc.C_dual * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt (C₁ * β ^ (-(d : ℝ) / 2) / q))) /
      (M3 : ℝ) =
      exit_n +
      11 * ((d : ℝ) * (L : ℝ) ^ d * β / (N : ℝ) +
        bt.fc.C_sp * A_n ^ d * p ^ (2 * d) +
        bt.fc.C_sp * Real.exp (-bt.fc.c_sp * A_n ^ bt.fc.ξ_sp)) +
      (∑ u : Fin M3, Real.sqrt (a_c * E_raw u)) / (M3 : ℝ) +
      bt.fc.C_dual * (L : ℝ) ^ (-(d : ℝ) / 2) * Real.sqrt (C₁ * β ^ (-(d : ℝ) / 2) / q) := by
    have hne := hM3_posR.ne'
    field_simp
  rw [hdiv_lhs, hdiv_rhs] at hdiv
  linarith only [hdiv, havg_sqrt]

end
end TothOCW
