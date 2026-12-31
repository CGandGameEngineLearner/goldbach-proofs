import Mathlib
import Conjectures.EdgePublic.TothPuncturedLatticeNashExtension
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.LayeredNetwork
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.ExposureKernel
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.DiscreteHeat

open scoped BigOperators Matrix Classical

namespace TothOCW
noncomputable section

/-! ## Section 4: Discrete Nash decay and midpoint-splitting pointwise bound -/

/-- Convexity step for discrete Nash decay: `b - a ≥ c * b^(1 + p) → a^(-p) - b^(-p) ≥ p * c`. -/
lemma rpow_neg_step_lower {a b p c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hp : 0 < p)
    (hstep : c * b ^ (1 + p) ≤ b - a) :
    p * c ≤ a ^ (-p) - b ^ (-p) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hcp : c * a ^ (1 + p) ≤ 0 := by linarith
    have hc : c ≤ 0 := nonpos_of_mul_nonpos_left hcp (Real.rpow_pos_of_pos ha _)
    rw [sub_self]
    exact mul_nonpos_of_nonneg_of_nonpos hp.le hc
  · have hcont : ContinuousOn (fun t : ℝ => t ^ (-p)) (Set.Icc a b) :=
      ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl (lt_of_lt_of_le ha ht.1).ne')
    have hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt (fun x : ℝ => x ^ (-p)) ((-p) * t ^ (-p - 1)) t := by
      intro t ht
      have htpos : 0 < t := lt_trans ha ht.1
      simpa using (hasDerivAt_id t).rpow_const (p := -p) (Or.inl htpos.ne')
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (-p))
      (fun t => (-p) * t ^ (-p - 1)) hlt hcont hderiv
    have hξpos : 0 < ξ := lt_trans ha hξ.1
    have hle_pow : b ^ (-p - 1) ≤ ξ ^ (-p - 1) :=
      Real.rpow_le_rpow_of_nonpos hξpos hξ.2.le (by linarith)
    have hdiff : b ^ (-p) - a ^ (-p) = ((-p) * ξ ^ (-p - 1)) * (b - a) := by
      have hba : b - a ≠ 0 := (sub_pos.mpr hlt).ne'
      rw [hslope, div_mul_cancel₀ _ hba]
    have hneg : a ^ (-p) - b ^ (-p) = p * ξ ^ (-p - 1) * (b - a) := by linarith
    rw [hneg]
    calc p * c = p * b ^ (-p - 1) * (c * b ^ (1 + p)) := by
          have hb_inv : b ^ (-p - 1) * b ^ (1 + p) = 1 := by
            rw [← Real.rpow_add hb, show -p - 1 + (1 + p) = 0 by ring, Real.rpow_zero]
          calc p * c = p * c * 1 := (mul_one _).symm
            _ = p * c * (b ^ (-p - 1) * b ^ (1 + p)) := by rw [hb_inv]
            _ = p * b ^ (-p - 1) * (c * b ^ (1 + p)) := by ring
      _ ≤ p * b ^ (-p - 1) * (b - a) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ ≤ p * ξ ^ (-p - 1) * (b - a) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle_pow hp.le) (sub_nonneg.mpr hab)

/-- 1-round dissipation for box-killed forward `extSegBox` on a jump-free round. -/
lemma one_round_dissipation_extSegBox {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβ : 0 < β) (hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ))
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (x₀ : Fin d → ℤ) (A : ℝ) (s : Fin (numLayers d N))
    (hjf : JumpFreeRound hL hd hN P ω s)
    (hBconst : ∀ k ≤ 2 * d,
      blockedAtLayer hL hd hN P (cycLayer s k) ω = blockedAtLayer hL hd hN P s ω)
    (v : Tor d L → ℝ) (hv_supp : ∀ x, x ∉ boxT x₀ A → v x = 0) :
    let B := blockedAtLayer hL hd hN P s ω
    (β / (2 * (N : ℝ))) * dirAll B v ≤
      normSqT v - normSqT (extSegBox hL hd hN β P ω x₀ A s (2 * d) *ᵥ v) := by
  intro B
  let u : Fin (2 * d + 1) → Tor d L → ℝ :=
    fun k => extSegBox hL hd hN β P ω x₀ A s k.val *ᵥ v
  have hu_supp : ∀ k : Fin (2 * d + 1), ∀ x, x ∉ boxT x₀ A → u k x = 0 := by
    intro k
    induction k using Fin.induction with
    | zero => simpa [u, extSegBox] using hv_supp
    | succ k ih =>
      intro x hx
      have hsucc : u k.succ = extLayerBox hL hd hN β P ω x₀ A (cycLayer s k.val) *ᵥ u k.castSucc := by
        change (extLayerBox hL hd hN β P ω x₀ A (cycLayer s k.val) *
          extSegBox hL hd hN β P ω x₀ A s k.val) *ᵥ v = _
        rw [← Matrix.mulVec_mulVec]; rfl
      rw [hsucc, extLayerBox_mulVec_of_supp hL hd hN β P ω x₀ A _ _ ih]
      simp [hx]
  have hres := round_dissipation_abstract hL hd hβ hN_big B (roundLayerEquiv hd hN s) u
    (fun k => by
      have hsucc : u k.succ = extLayerBox hL hd hN β P ω x₀ A (cycLayer s k.val) *ᵥ u k.castSucc := by
        change (extLayerBox hL hd hN β P ω x₀ A (cycLayer s k.val) *
          extSegBox hL hd hN β P ω x₀ A s k.val) *ᵥ v = _
        rw [← Matrix.mulVec_mulVec]; rfl
      rw [hsucc]
      have hle : normSqT (extLayerBox hL hd hN β P ω x₀ A (cycLayer s k.val) *ᵥ u k.castSucc) ≤
          normSqT (extLayerMat hL hd hN β P ω (cycLayer s k.val) *ᵥ u k.castSucc) := by
        unfold normSqT
        apply Finset.sum_le_sum; intro y _
        rw [extLayerBox_mulVec_of_supp hL hd hN β P ω x₀ A _ _ (hu_supp k.castSucc)]
        split_ifs
        · exact le_rfl
        · rw [zero_pow two_ne_zero]; exact sq_nonneg _
      have hdrop := extLayerMat_normSq_drop hL hd hN β P ω (cycLayer s k.val) (u k.castSucc)
      rw [hBconst k.val (by omega)] at hdrop
      change normSqT (u k.castSucc) - normSqT (extLayerBox hL hd hN β P ω x₀ A (cycLayer s k.val) *ᵥ u k.castSucc) ≥
        2 * pEdge β N * (1 - pEdge β N) * dirEdge B (layerM hd (cycLayer s k.val)) (u k.castSucc)
      linarith)
    (fun k => by
      have hsucc : u k.succ = extLayerBox hL hd hN β P ω x₀ A (cycLayer s k.val) *ᵥ u k.castSucc := by
        change (extLayerBox hL hd hN β P ω x₀ A (cycLayer s k.val) *
          extSegBox hL hd hN β P ω x₀ A s k.val) *ᵥ v = _
        rw [← Matrix.mulVec_mulVec]; rfl
      rw [hsucc]
      have hle : normSqT (extLayerBox hL hd hN β P ω x₀ A (cycLayer s k.val) *ᵥ u k.castSucc - u k.castSucc) ≤
          normSqT (extLayerMat hL hd hN β P ω (cycLayer s k.val) *ᵥ u k.castSucc - u k.castSucc) := by
        unfold normSqT
        apply Finset.sum_le_sum; intro y _
        simp only [Pi.sub_apply]
        rw [extLayerBox_mulVec_of_supp hL hd hN β P ω x₀ A _ _ (hu_supp k.castSucc)]
        by_cases hy : y ∈ boxT x₀ A
        · simp [hy]
        · simp [hy, hu_supp k.castSucc y hy]; positivity
      have hst := extLayerMat_step_sq_of_jumpFree hL hd hN β P ω _ (hjf k) (u k.castSucc)
      rw [hBconst k.val (by omega)] at hst
      change normSqT (extLayerBox hL hd hN β P ω x₀ A (cycLayer s k.val) *ᵥ u k.castSucc - u k.castSucc) ≤
        2 * (pEdge β N) ^ 2 * dirEdge B (layerM hd (cycLayer s k.val)) (u k.castSucc)
      linarith)
  simpa [u, extSegBox] using hres.1

/-- 1-round dissipation for box-killed backward `(extSegBox x₀ A s (2*d))ᵀ` on a jump-free round. -/
lemma one_round_dissipation_extSegBox_bwd {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (hN : 0 < N) {β : ℝ} (hβ : 0 < β) (hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ))
    (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (x₀ : Fin d → ℤ) (A : ℝ) (s : Fin (numLayers d N))
    (hjf : JumpFreeRound hL hd hN P ω s)
    (hBconst : ∀ k ≤ 2 * d,
      blockedAtLayer hL hd hN P (cycLayer s k) ω = blockedAtLayer hL hd hN P s ω)
    (v : Tor d L → ℝ) (hv_supp : ∀ x, x ∉ boxT x₀ A → v x = 0) :
    let B := blockedAtLayer hL hd hN P s ω
    (β / (2 * (N : ℝ))) * dirAll B v ≤
      normSqT v - normSqT ((extSegBox hL hd hN β P ω x₀ A s (2 * d))ᵀ *ᵥ v) := by
  intro B
  let u : Fin (2 * d + 1) → Tor d L → ℝ :=
    fun k => (extSegBox hL hd hN β P ω x₀ A (cycLayer s (2 * d - k.val)) k.val)ᵀ *ᵥ v
  have hu_step : ∀ k : Fin (2 * d),
      u k.succ = extLayerBox hL hd hN β P ω x₀ A (cycLayer s (2 * d - 1 - k.val)) *ᵥ u k.castSucc := by
    intro k
    dsimp only [u]
    have hsub : 2 * d - (k.val + 1) = 2 * d - 1 - k.val := by omega
    have hnext : cycLayer (cycLayer s (2 * d - 1 - k.val)) 1 = cycLayer s (2 * d - k.val) := by
      apply Fin.ext; simp only [cycLayer]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
    have hshift : extSegBox hL hd hN β P ω x₀ A (cycLayer s (2 * d - 1 - k.val)) (k.val + 1) =
        extSegBox hL hd hN β P ω x₀ A (cycLayer s (2 * d - k.val)) k.val *
        extLayerBox hL hd hN β P ω x₀ A (cycLayer s (2 * d - 1 - k.val)) := by
      have h1 := extSegBox_add hL hd hN β P ω x₀ A (cycLayer s (2 * d - 1 - k.val)) 1 k.val
      rw [Nat.add_comm 1 k.val] at h1
      rw [h1, hnext]
      simp [extSegBox, cycLayer]
    change (extSegBox hL hd hN β P ω x₀ A (cycLayer s (2 * d - (k.val + 1))) (k.val + 1))ᵀ *ᵥ v = _
    rw [hsub, hshift, Matrix.transpose_mul, extLayerBox_symm, ← Matrix.mulVec_mulVec]; rfl
  have hu_supp : ∀ k : Fin (2 * d + 1), ∀ x, x ∉ boxT x₀ A → u k x = 0 := by
    intro k
    induction k using Fin.induction with
    | zero => simpa [u, extSegBox] using hv_supp
    | succ k ih =>
      intro x hx
      rw [hu_step k, extLayerBox_mulVec_of_supp hL hd hN β P ω x₀ A _ _ ih]
      simp [hx]
  let perm : Fin (2 * d) ≃ Fin (2 * d) := (Equiv.ofBijective (fun k : Fin (2 * d) =>
    (⟨2 * d - 1 - k.val, by omega⟩ : Fin (2 * d))) ⟨fun a b h => by
      have := congrArg Fin.val h; dsimp only at this; exact Fin.ext (by omega),
    fun b => ⟨⟨2 * d - 1 - b.val, by omega⟩, Fin.ext (by dsimp only; omega)⟩⟩).trans
      (roundLayerEquiv hd hN s)
  have hres := round_dissipation_abstract hL hd hβ hN_big B perm u
    (fun k => by
      rw [hu_step k]
      have hle : normSqT (extLayerBox hL hd hN β P ω x₀ A (cycLayer s (2 * d - 1 - k.val)) *ᵥ u k.castSucc) ≤
          normSqT (extLayerMat hL hd hN β P ω (cycLayer s (2 * d - 1 - k.val)) *ᵥ u k.castSucc) := by
        unfold normSqT; apply Finset.sum_le_sum; intro y _
        rw [extLayerBox_mulVec_of_supp hL hd hN β P ω x₀ A _ _ (hu_supp k.castSucc)]
        split_ifs
        · exact le_rfl
        · rw [zero_pow two_ne_zero]; exact sq_nonneg _
      have hdrop := extLayerMat_normSq_drop hL hd hN β P ω (cycLayer s (2 * d - 1 - k.val)) (u k.castSucc)
      rw [hBconst (2 * d - 1 - k.val) (by omega)] at hdrop
      change normSqT (u k.castSucc) - normSqT (extLayerBox hL hd hN β P ω x₀ A (cycLayer s (2 * d - 1 - k.val)) *ᵥ u k.castSucc) ≥
        2 * pEdge β N * (1 - pEdge β N) * dirEdge B (layerM hd (cycLayer s (2 * d - 1 - k.val))) (u k.castSucc)
      linarith)
    (fun k => by
      rw [hu_step k]
      have hle : normSqT (extLayerBox hL hd hN β P ω x₀ A (cycLayer s (2 * d - 1 - k.val)) *ᵥ u k.castSucc - u k.castSucc) ≤
          normSqT (extLayerMat hL hd hN β P ω (cycLayer s (2 * d - 1 - k.val)) *ᵥ u k.castSucc - u k.castSucc) := by
        unfold normSqT; apply Finset.sum_le_sum; intro y _
        simp only [Pi.sub_apply]
        rw [extLayerBox_mulVec_of_supp hL hd hN β P ω x₀ A _ _ (hu_supp k.castSucc)]
        by_cases hy : y ∈ boxT x₀ A
        · simp [hy]
        · simp [hy, hu_supp k.castSucc y hy]; positivity
      have hst := extLayerMat_step_sq_of_jumpFree hL hd hN β P ω _ (hjf ⟨2 * d - 1 - k.val, by omega⟩) (u k.castSucc)
      rw [hBconst (2 * d - 1 - k.val) (by omega)] at hst
      change normSqT (extLayerBox hL hd hN β P ω x₀ A (cycLayer s (2 * d - 1 - k.val)) *ᵥ u k.castSucc - u k.castSucc) ≤
        2 * (pEdge β N) ^ 2 * dirEdge B (layerM hd (cycLayer s (2 * d - 1 - k.val))) (u k.castSucc)
      linarith)
  have hu0 : u 0 = v := by simp [u, extSegBox]
  have hu2d : u ⟨2 * d, by omega⟩ = (extSegBox hL hd hN β P ω x₀ A s (2 * d))ᵀ *ᵥ v := by
    dsimp only [u]; rw [Nat.sub_self, cycLayer_zero]
  rw [hu0, hu2d] at hres
  exact hres.1

lemma extSegBox_normSq_le {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβ : 0 < β) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (x₀ : Fin d → ℤ) (A : ℝ) (s : Fin (numLayers d N)) (k : ℕ) (v : Tor d L → ℝ)
    (hv_supp : ∀ x, x ∉ boxT x₀ A → v x = 0) :
    normSqT (extSegBox hL hd hN β P ω x₀ A s k *ᵥ v) ≤ normSqT v ∧
    (∀ x, x ∉ boxT x₀ A → (extSegBox hL hd hN β P ω x₀ A s k *ᵥ v) x = 0) := by
  induction k with
  | zero => exact ⟨by simp [extSegBox], by simpa [extSegBox] using hv_supp⟩
  | succ k ih =>
    have hstep : extSegBox hL hd hN β P ω x₀ A s (k + 1) *ᵥ v =
        extLayerBox hL hd hN β P ω x₀ A (cycLayer s k) *ᵥ (extSegBox hL hd hN β P ω x₀ A s k *ᵥ v) := by
      change (extLayerBox hL hd hN β P ω x₀ A (cycLayer s k) *
        extSegBox hL hd hN β P ω x₀ A s k) *ᵥ v = _
      rw [← Matrix.mulVec_mulVec]
    rw [hstep]
    refine ⟨?_, fun x hx => by
      rw [extLayerBox_mulVec_of_supp hL hd hN β P ω x₀ A _ _ ih.2]; simp [hx]⟩
    have hle : normSqT (extLayerBox hL hd hN β P ω x₀ A (cycLayer s k) *ᵥ
        (extSegBox hL hd hN β P ω x₀ A s k *ᵥ v)) ≤
        normSqT (extLayerMat hL hd hN β P ω (cycLayer s k) *ᵥ
        (extSegBox hL hd hN β P ω x₀ A s k *ᵥ v)) := by
      unfold normSqT; apply Finset.sum_le_sum; intro y _
      rw [extLayerBox_mulVec_of_supp hL hd hN β P ω x₀ A _ _ ih.2]
      split_ifs
      · exact le_rfl
      · rw [zero_pow two_ne_zero]; exact sq_nonneg _
    have hdrop := extLayerMat_normSq_drop hL hd hN β P ω (cycLayer s k)
      (extSegBox hL hd hN β P ω x₀ A s k *ᵥ v)
    have hnn : 0 ≤ 2 * pEdge β N * (1 - pEdge β N) *
        dirEdge (blockedAtLayer hL hd hN P (cycLayer s k) ω) (layerM hd (cycLayer s k))
          (extSegBox hL hd hN β P ω x₀ A s k *ᵥ v) :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (pEdge_pos hβ hN).le)
        (sub_nonneg.mpr pEdge_lt_one.le)) (dirEdge_nonneg _ _ _)
    linarith [ih.1]

lemma extSegBox_transpose_normSq_le {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβ : 0 < β) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (x₀ : Fin d → ℤ) (A : ℝ) (s : Fin (numLayers d N)) (k : ℕ) (v : Tor d L → ℝ)
    (hv_supp : ∀ x, x ∉ boxT x₀ A → v x = 0) :
    normSqT ((extSegBox hL hd hN β P ω x₀ A s k)ᵀ *ᵥ v) ≤ normSqT v ∧
    (∀ x, x ∉ boxT x₀ A → ((extSegBox hL hd hN β P ω x₀ A s k)ᵀ *ᵥ v) x = 0) := by
  induction k generalizing v with
  | zero => exact ⟨by simp [extSegBox], by simpa [extSegBox] using hv_supp⟩
  | succ k ih =>
    have hstep : (extSegBox hL hd hN β P ω x₀ A s (k + 1))ᵀ *ᵥ v =
        (extSegBox hL hd hN β P ω x₀ A s k)ᵀ *ᵥ
          (extLayerBox hL hd hN β P ω x₀ A (cycLayer s k) *ᵥ v) := by
      change (extLayerBox hL hd hN β P ω x₀ A (cycLayer s k) *
        extSegBox hL hd hN β P ω x₀ A s k)ᵀ *ᵥ v = _
      rw [Matrix.transpose_mul, extLayerBox_symm, ← Matrix.mulVec_mulVec]
    rw [hstep]
    have hw_supp : ∀ x, x ∉ boxT x₀ A →
        (extLayerBox hL hd hN β P ω x₀ A (cycLayer s k) *ᵥ v) x = 0 := by
      intro x hx; rw [extLayerBox_mulVec_of_supp hL hd hN β P ω x₀ A _ _ hv_supp]; simp [hx]
    have hih := ih _ hw_supp
    refine ⟨?_, hih.2⟩
    have hle : normSqT (extLayerBox hL hd hN β P ω x₀ A (cycLayer s k) *ᵥ v) ≤
        normSqT (extLayerMat hL hd hN β P ω (cycLayer s k) *ᵥ v) := by
      unfold normSqT; apply Finset.sum_le_sum; intro y _
      rw [extLayerBox_mulVec_of_supp hL hd hN β P ω x₀ A _ _ hv_supp]
      split_ifs
      · exact le_rfl
      · rw [zero_pow two_ne_zero]; exact sq_nonneg _
    have hdrop := extLayerMat_normSq_drop hL hd hN β P ω (cycLayer s k) v
    have hnn : 0 ≤ 2 * pEdge β N * (1 - pEdge β N) *
        dirEdge (blockedAtLayer hL hd hN P (cycLayer s k) ω) (layerM hd (cycLayer s k)) v :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (pEdge_pos hβ hN).le)
        (sub_nonneg.mpr pEdge_lt_one.le)) (dirEdge_nonneg _ _ _)
    linarith [hih.1]

/-- Local Nash sparsity predicate on a torus blocked set `B` lifted to `cubeZ x₀ R_lift`. -/
def nashSparseT {d L : ℕ} [NeZero L] (B : Finset (Tor d L)) (x₀ : Fin d → ℤ) (A : ℝ) (M R_lift : ℕ) : Prop :=
  let B_lift := (cubeZ x₀ R_lift).filter (fun z => redT z ∈ B)
  ∀ z : Fin d → ℤ, rhoZ z x₀ ≤ 11 * A → (B_lift.filter (fun y => rhoZ y z ≤ (M : ℝ))).card < 2 * d

/-- Box-killed propagation preserves vanishing on `blockedAtLayer` for any block-diagonal `P`. -/
lemma extSegBox_mulVec_zero_on_blocked_of {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (hdiag : ∀ s y x,
      (y ∈ blockedAtLayer hL hd hN P (nextLayer s) ω) ≠ (x ∈ blockedAtLayer hL hd hN P s ω) →
      extLayerMat hL hd hN β P ω s y x = 0)
    (x₀ : Fin d → ℤ) (A : ℝ) (s : Fin (numLayers d N)) (k : ℕ) (v : Tor d L → ℝ)
    (hv_blk : ∀ x ∈ blockedAtLayer hL hd hN P s ω, v x = 0) :
    ∀ y ∈ blockedAtLayer hL hd hN P (cycLayer s k) ω,
      (extSegBox hL hd hN β P ω x₀ A s k *ᵥ v) y = 0 := by
  induction k with
  | zero => rw [cycLayer_zero]; simpa [extSegBox] using hv_blk
  | succ k ih =>
    intro y hy
    change ((extLayerBox hL hd hN β P ω x₀ A (cycLayer s k) *
      extSegBox hL hd hN β P ω x₀ A s k) *ᵥ v) y = 0
    rw [← Matrix.mulVec_mulVec]
    change ∑ x : Tor d L, extLayerBox hL hd hN β P ω x₀ A (cycLayer s k) y x *
      (extSegBox hL hd hN β P ω x₀ A s k *ᵥ v) x = 0
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : x ∈ blockedAtLayer hL hd hN P (cycLayer s k) ω
    · rw [ih x hx, mul_zero]
    · have hnext : cycLayer s (k + 1) = nextLayer (cycLayer s k) := cycLayer_succ s k
      have h0 : extLayerMat hL hd hN β P ω (cycLayer s k) y x = 0 :=
        hdiag (cycLayer s k) y x (by simp [hx, hnext ▸ hy])
      have hbox0 : extLayerBox hL hd hN β P ω x₀ A (cycLayer s k) y x = 0 := by
        unfold extLayerBox; split_ifs <;> [exact h0; rfl]
      rw [hbox0, zero_mul]

lemma extSegBox_transpose_mulVec_zero_on_blocked_of {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (hN : 0 < N) (β : ℝ) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (hdiag : ∀ s y x,
      (y ∈ blockedAtLayer hL hd hN P (nextLayer s) ω) ≠ (x ∈ blockedAtLayer hL hd hN P s ω) →
      extLayerMat hL hd hN β P ω s y x = 0)
    (x₀ : Fin d → ℤ) (A : ℝ) (s : Fin (numLayers d N)) (k : ℕ) (v : Tor d L → ℝ)
    (hv_blk : ∀ y ∈ blockedAtLayer hL hd hN P (cycLayer s k) ω, v y = 0) :
    ∀ x ∈ blockedAtLayer hL hd hN P s ω,
      ((extSegBox hL hd hN β P ω x₀ A s k)ᵀ *ᵥ v) x = 0 := by
  induction k generalizing v with
  | zero => rw [cycLayer_zero] at hv_blk; simpa [extSegBox] using hv_blk
  | succ k ih =>
    intro x hx
    change ((extLayerBox hL hd hN β P ω x₀ A (cycLayer s k) *
      extSegBox hL hd hN β P ω x₀ A s k)ᵀ *ᵥ v) x = 0
    rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
    apply ih _ _ x hx
    intro y hy
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    apply Finset.sum_eq_zero
    intro z _
    have hnext : cycLayer s (k + 1) = nextLayer (cycLayer s k) := cycLayer_succ s k
    by_cases hz : z ∈ blockedAtLayer hL hd hN P (nextLayer (cycLayer s k)) ω
    · rw [hv_blk z (hnext.symm ▸ hz), mul_zero]
    · have h0 : extLayerMat hL hd hN β P ω (cycLayer s k) z y = 0 :=
        hdiag (cycLayer s k) z y (by simp [hy, hz])
      have hbox0 : extLayerBox hL hd hN β P ω x₀ A (cycLayer s k) z y = 0 := by
        unfold extLayerBox; split_ifs <;> [exact h0; rfl]
      rw [hbox0, zero_mul]

lemma extSegBox_mulVec_zero_on_blocked {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    (β : ℝ) (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (ω : SwCfg d L N hd)
    (x₀ : Fin d → ℤ) (A : ℝ) (s : Fin (numLayers d N)) (k : ℕ) (v : Tor d L → ℝ)
    (hv_blk : ∀ x ∈ blockedAtLayer hL hd hN (softPins d L N ∪ testPins s₀ T₀) s ω, v x = 0) :
    ∀ y ∈ blockedAtLayer hL hd hN (softPins d L N ∪ testPins s₀ T₀) (cycLayer s k) ω,
      (extSegBox hL hd hN β (softPins d L N ∪ testPins s₀ T₀) ω x₀ A s k *ᵥ v) y = 0 :=
  extSegBox_mulVec_zero_on_blocked_of hL hd hN β _ ω
    (extLayerMat_block_diag hL hd hN β s₀ T₀ ω) x₀ A s k v hv_blk

lemma extSegBox_transpose_mulVec_zero_on_blocked {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d)
    (hN : 0 < N) (β : ℝ) (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (ω : SwCfg d L N hd)
    (x₀ : Fin d → ℤ) (A : ℝ) (s : Fin (numLayers d N)) (k : ℕ) (v : Tor d L → ℝ)
    (hv_blk : ∀ y ∈ blockedAtLayer hL hd hN (softPins d L N ∪ testPins s₀ T₀) (cycLayer s k) ω, v y = 0) :
    ∀ x ∈ blockedAtLayer hL hd hN (softPins d L N ∪ testPins s₀ T₀) s ω,
      ((extSegBox hL hd hN β (softPins d L N ∪ testPins s₀ T₀) ω x₀ A s k)ᵀ *ᵥ v) x = 0 :=
  extSegBox_transpose_mulVec_zero_on_blocked_of hL hd hN β _ ω
    (extLayerMat_block_diag hL hd hN β s₀ T₀ ω) x₀ A s k v hv_blk

private lemma neg_neg_div_two_eq (x : ℝ) : -(-(x / 2)) = x / 2 := by ring

/-- Helper: single-segment discrete Nash `L²` decay over `R` rounds given at least `G > 0` good rounds. -/
private lemma discrete_nash_l2_decay {d : ℕ} (hd3 : 3 ≤ d) {C_nash : ℝ} (hCn : 0 < C_nash)
    {β : ℝ} (hβ : 0 < β) {N R : ℕ} (hN : 0 < N)
    (h : Fin (R + 1) → ℝ) (good : Fin R → Prop)
    (hnn : ∀ r : Fin (R + 1), 0 ≤ h r)
    (hdec : ∀ r : Fin R, h r.succ ≤ h r.castSucc)
    (hgood_step : ∀ r : Fin R, good r →
      (β / (2 * C_nash * (N : ℝ))) * (h r.castSucc) ^ (1 + 2 / (d : ℝ)) ≤ h r.castSucc - h r.succ)
    (G : ℕ) (hG_pos : 0 < G) (hG : G ≤ (Finset.univ.filter (fun r : Fin R => good r)).card) :
    h ⟨R, by omega⟩ ≤
      (((d : ℝ) * C_nash) ^ ((d : ℝ) / 2)) * (((G : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hG_rpos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG_pos
  set p : ℝ := 2 / (d : ℝ)
  have hp : 0 < p := by unfold p; positivity
  by_cases hEnd : 0 < h ⟨R, by omega⟩
  · have hall_pos : ∀ r : Fin (R + 1), 0 < h r := by
      intro r
      have hmono : ∀ (a b : Fin (R + 1)), a.val ≤ b.val → h b ≤ h a := by
        intro a b hab
        have hstep_ind : ∀ m : ℕ, (hm : a.val + m ≤ R) → h ⟨a.val + m, by omega⟩ ≤ h a := by
          intro m
          induction m with
          | zero => intro _; exact le_of_eq (congrArg h (Fin.ext (by simp)))
          | succ m ih =>
            intro hm
            have h1 := hdec ⟨a.val + m, by omega⟩
            have h2 : (⟨a.val + m, by omega⟩ : Fin R).succ = ⟨a.val + (m + 1), by omega⟩ :=
              Fin.ext (by simp; omega)
            have h3 : (⟨a.val + m, by omega⟩ : Fin R).castSucc = ⟨a.val + m, by omega⟩ :=
              Fin.ext (by simp)
            rw [h2, h3] at h1
            exact h1.trans (ih (by omega))
        have hba : a.val + (b.val - a.val) = b.val := Nat.add_sub_of_le hab
        have hres := hstep_ind (b.val - a.val) (by omega)
        have hb_eq : (⟨a.val + (b.val - a.val), by omega⟩ : Fin (R + 1)) = b := Fin.ext hba
        rwa [hb_eq] at hres
      exact lt_of_lt_of_le hEnd (hmono r ⟨R, by omega⟩ (Nat.le_of_lt_succ r.isLt))
    have htele : h ⟨R, by omega⟩ ^ (-p) - h 0 ^ (-p) =
        ∑ r : Fin R, (h r.succ ^ (-p) - h r.castSucc ^ (-p)) := by
      have ht := sum_sub_tele (fun i : Fin (R + 1) => -(h i ^ (-p)))
      simp only [neg_sub_neg] at ht
      exact ht.symm
    have hgain : (p * (β / (2 * C_nash * (N : ℝ)))) * (G : ℝ) ≤ h ⟨R, by omega⟩ ^ (-p) := by
      have h0_nn : 0 ≤ h 0 ^ (-p) := Real.rpow_nonneg (hnn 0) _
      have hsum_ge : ∑ r : Fin R, (if good r then p * (β / (2 * C_nash * (N : ℝ))) else 0) ≤
          ∑ r : Fin R, (h r.succ ^ (-p) - h r.castSucc ^ (-p)) := by
        apply Finset.sum_le_sum
        intro r _
        by_cases hg : good r
        · simp only [hg, ite_true]
          exact rpow_neg_step_lower (hall_pos r.succ) (hdec r) hp (hgood_step r hg)
        · simp only [hg, ite_false, sub_nonneg]
          exact Real.rpow_le_rpow_of_nonpos (hall_pos r.succ) (hdec r) (neg_nonpos.mpr hp.le)
      have hconst : ∑ r : Fin R, (if good r then p * (β / (2 * C_nash * (N : ℝ))) else 0) =
          ((Finset.univ.filter (fun r : Fin R => good r)).card : ℝ) *
            (p * (β / (2 * C_nash * (N : ℝ)))) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hG_cast : (G : ℝ) ≤ ((Finset.univ.filter (fun r : Fin R => good r)).card : ℝ) := by
        exact_mod_cast hG
      have hmul_le : (p * (β / (2 * C_nash * (N : ℝ)))) * (G : ℝ) ≤
          ((Finset.univ.filter (fun r : Fin R => good r)).card : ℝ) *
            (p * (β / (2 * C_nash * (N : ℝ)))) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hG_cast (by positivity)
      linarith
    have hsimp : p * (β / (2 * C_nash * (N : ℝ))) * (G : ℝ) =
        ((G : ℝ) * β / (N : ℝ)) / ((d : ℝ) * C_nash) := by
      unfold p; field_simp
    rw [hsimp] at hgain
    have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hgain
      (show -(d : ℝ) / 2 ≤ 0 by linarith)
    rw [← Real.rpow_mul (hnn _), show (-p) * (-(d : ℝ) / 2) = 1 by unfold p; field_simp,
      Real.rpow_one] at hpow
    have hdiv_pow : (((G : ℝ) * β / (N : ℝ)) / ((d : ℝ) * C_nash)) ^ (-(d : ℝ) / 2) =
        ((d : ℝ) * C_nash) ^ ((d : ℝ) / 2) * ((G : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) := by
      rw [Real.div_rpow (by positivity) (by positivity),
        div_eq_mul_inv, ← Real.rpow_neg (by positivity), show -(-(d : ℝ) / 2) = (d : ℝ) / 2 by ring]
      ring
    linarith
  · have h0 : h ⟨R, by omega⟩ ≤ 0 := le_of_not_gt hEnd
    exact h0.trans (by positivity)

/-- General discrete Nash `L²` decay + midpoint-splitting pointwise bound for `extSegBox`. -/
theorem extSegBox_pointwise_nash_of {d : ℕ} (hd3 : 3 ≤ d) :
    ∃ (M_nash : ℕ) (A₀ C_pt : ℝ), 20 * d + 20 < M_nash ∧ 1 ≤ A₀ ∧ 0 < C_pt ∧
      ∀ {L N : ℕ} [NeZero L] (hL : Even L) (hN : 0 < N)
        {β : ℝ} (hβ : 0 < β) (hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ))
        (P : Finset (VNet d L N)) (ω : SwCfg d L N (by omega))
        (hdiag : ∀ s y x,
          (y ∈ blockedAtLayer hL (by omega) hN P (nextLayer s) ω) ≠
          (x ∈ blockedAtLayer hL (by omega) hN P s ω) →
          extLayerMat hL (by omega) hN β P ω s y x = 0)
        (hBconst_all : ∀ s, JumpFreeRound hL (by omega) hN P ω s →
          ∀ k ≤ 2 * d, blockedAtLayer hL (by omega) hN P (cycLayer s k) ω =
            blockedAtLayer hL (by omega) hN P s ω)
        (x₀ : Fin d → ℤ) {A : ℝ} (hA : A₀ ≤ A) {R_lift : ℕ}
        (hRA : A + 2 ≤ (R_lift : ℝ)) (hRL : (R_lift : ℝ) < (L : ℝ) / 2)
        (s_start : Fin (numLayers d N)) {R : ℕ} (hR : 2 ≤ R),
        let good := fun r : Fin R =>
          JumpFreeRound hL (by omega) hN P ω (cycLayer s_start (2 * d * r.val)) ∧
          nashSparseT (blockedAtLayer hL (by omega) hN P (cycLayer s_start (2 * d * r.val)) ω)
            x₀ A M_nash R_lift
        ((Finset.univ.filter (fun r : Fin R => ¬ good r)).card : ℝ) ≤ (R : ℝ) / 10 →
        ∀ x ∈ boxT x₀ A, ∀ y ∈ boxT x₀ A,
          x ∉ blockedAtLayer hL (by omega) hN P s_start ω →
          y ∉ blockedAtLayer hL (by omega) hN P (cycLayer s_start (2 * d * R)) ω →
          extSegBox hL (by omega) hN β P ω x₀ A s_start (2 * d * R) y x ≤
            C_pt * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) := by
  have hd : 0 < d := by omega
  obtain ⟨M_nash, A₀, C_nash, hM_gt, hA₀_ge, hCn_pos, _, hNash⟩ :=
    Conjectures.EdgePublic.TothPuncturedLatticeNashExtension d hd3
  refine ⟨M_nash, A₀, (4 * (d : ℝ) * C_nash) ^ ((d : ℝ) / 2), hM_gt, hA₀_ge, by positivity, ?_⟩
  intro L N _ hL hN β hβ hN_big P ω hdiag hBconst_all x₀ A hA R_lift hRA hRL s_start R hR good hbad x hx y hy hx_nb hy_nb
  have hA0 : 0 ≤ A := by linarith
  -- Split `R = R₁ + R₂` with `R₁ = R / 2`, `R₂ = R - R₁`:
  let R₁ : ℕ := R / 2
  let R₂ : ℕ := R - R₁
  have hR_sum : R₁ + R₂ = R := Nat.add_sub_of_le (Nat.div_le_self R 2)
  have hR1_ge : 1 ≤ R₁ := by omega
  have hR2_ge : 1 ≤ R₂ := by omega
  let δx : Tor d L → ℝ := fun z => if z = x then 1 else 0
  let δy : Tor d L → ℝ := fun z => if z = y then 1 else 0
  let u : Tor d L → ℝ := extSegBox hL hd hN β P ω x₀ A s_start (2 * d * R₁) *ᵥ δx
  let w : Tor d L → ℝ := (extSegBox hL hd hN β P ω x₀ A (cycLayer s_start (2 * d * R₁)) (2 * d * R₂))ᵀ *ᵥ δy
  have hsplit_entry : extSegBox hL hd hN β P ω x₀ A s_start (2 * d * R) y x = ipT w u := by
    have hmul : 2 * d * R = 2 * d * R₁ + 2 * d * R₂ := by rw [← Nat.mul_add, hR_sum]
    rw [hmul, extSegBox_add]
    have h1 : (extSegBox hL hd hN β P ω x₀ A (cycLayer s_start (2 * d * R₁)) (2 * d * R₂) *
        extSegBox hL hd hN β P ω x₀ A s_start (2 * d * R₁)) y x =
        ipT δy ((extSegBox hL hd hN β P ω x₀ A (cycLayer s_start (2 * d * R₁)) (2 * d * R₂) *
          extSegBox hL hd hN β P ω x₀ A s_start (2 * d * R₁)) *ᵥ δx) := by
      unfold ipT δy
      rw [Finset.sum_eq_single y]
      · simp [Matrix.mulVec, dotProduct, δx]
      · intro z _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ y) h
    rw [h1, ← Matrix.mulVec_mulVec, ipT_mulVec]
    rfl
  -- Helper: apply `TothPuncturedLatticeNashExtension` to any torus vector supported in `boxT x₀ A`
  -- vanishing on `B` with `L¹` norm ≤ 1:
  have hnash_step : ∀ (B : Finset (Tor d L)) (v : Tor d L → ℝ),
      nashSparseT B x₀ A M_nash R_lift →
      (∀ z, z ∉ boxT x₀ A → v z = 0) →
      (∀ z ∈ B, v z = 0) →
      (∑ z : Tor d L, |v z|) ≤ 1 →
      (normSqT v) ^ (1 + 2 / (d : ℝ)) ≤ C_nash * dirAll B v := by
    intro B v hsp hv_supp hv_blk hv_l1
    have hsupp' : ∀ z : Tor d L, A < rhoT z (redT x₀) → v z = 0 := fun z hz =>
      hv_supp z (fun h => not_le_of_gt hz (Finset.mem_filter.mp h).2)
    obtain ⟨hfin, hL2, hL1, hDir⟩ := dirAll_lift_eq x₀ hA0 hRA hRL B v hsupp'
    set B_lift := (cubeZ x₀ R_lift).filter (fun z => redT z ∈ B)
    set v_lift : (Fin d → ℤ) → ℝ := fun z => if rhoZ z x₀ ≤ A then v (redT z) else 0
    have hv_lift_blk : ∀ z ∈ B_lift, v_lift z = 0 := by
      intro z hz
      have hred : redT z ∈ B := (Finset.mem_filter.mp hz).2
      unfold v_lift; split_ifs <;> [exact hv_blk _ hred; rfl]
    have hv_lift_out : ∀ z : Fin d → ℤ, A < rhoZ z x₀ → v_lift z = 0 := by
      intro z hz; exact ite_eq_right (not_le_of_gt hz)
    have hNres := (hNash B_lift x₀ A v_lift hA hsp hfin hv_lift_blk hv_lift_out).2
    dsimp only at hNres
    rw [hL2, hL1, hDir] at hNres
    have hl1_pow : (∑ z : Tor d L, |v z|) ^ ((4 : ℝ) / (d : ℝ)) ≤ 1 := by
      have hl1_nn : 0 ≤ ∑ z : Tor d L, |v z| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      simpa using Real.rpow_le_rpow hl1_nn hv_l1 (by positivity : (0 : ℝ) ≤ (4 : ℝ) / (d : ℝ))
    have hdir_nn : 0 ≤ dirAll B v := dirAll_nonneg B v
    calc (normSqT v) ^ (1 + 2 / (d : ℝ))
        ≤ C_nash * dirAll B v * (∑ z : Tor d L, |v z|) ^ ((4 : ℝ) / (d : ℝ)) := hNres
      _ ≤ C_nash * dirAll B v * 1 := mul_le_mul_of_nonneg_left hl1_pow (mul_nonneg hCn_pos.le hdir_nn)
      _ = C_nash * dirAll B v := mul_one _
  -- Count good rounds in first half `[0, R₁)` and second half `[R₁, R)`:
  let badSet := Finset.univ.filter (fun r : Fin R => ¬ good r)
  let G₁ : ℕ := (Finset.univ.filter (fun r : Fin R₁ => good ⟨r.val, by omega⟩)).card
  let G₂ : ℕ := (Finset.univ.filter (fun r : Fin R₂ => good ⟨R₁ + r.val, by omega⟩)).card
  have hG1_ge : (R : ℝ) / 4 ≤ (G₁ : ℝ) := by
    have hbad1 : (Finset.univ.filter (fun r : Fin R₁ => ¬ good ⟨r.val, by omega⟩)).card ≤ badSet.card := by
      refine Finset.card_le_card_of_injOn (fun r : Fin R₁ => (⟨r.val, by omega⟩ : Fin R)) ?_ ?_
      · intro r hr; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
      · intro a _ b _ h; exact Fin.ext (congrArg (Fin.val : Fin R → ℕ) h)
    have hsum1 : G₁ + (Finset.univ.filter (fun r : Fin R₁ => ¬ good ⟨r.val, by omega⟩)).card = R₁ := by
      simpa [G₁] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin R₁)))
        (p := fun r : Fin R₁ => good ⟨r.val, by omega⟩)
    have hR1_lb : (R : ℝ) / 2 - 1 / 2 ≤ (R₁ : ℝ) := by
      have : R ≤ 2 * R₁ + 1 := by omega
      have hcast : (R : ℝ) ≤ 2 * (R₁ : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hR_ge2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have hbad1_r : ((Finset.univ.filter (fun r : Fin R₁ => ¬ good ⟨r.val, by omega⟩)).card : ℝ) ≤ (R : ℝ) / 10 :=
      (by exact_mod_cast hbad1 : _ ≤ (badSet.card : ℝ)).trans hbad
    have hsum1_r : (G₁ : ℝ) + ((Finset.univ.filter (fun r : Fin R₁ => ¬ good ⟨r.val, by omega⟩)).card : ℝ) = (R₁ : ℝ) := by
      exact_mod_cast hsum1
    -- For `R = 2`: `R₁ = 1`, `badSet.card ≤ 0.2 ⇒ badSet.card = 0 ⇒ G₁ = 1 ≥ 0.5`; for `R = 3`: `R₁ = 1`, `badSet.card = 0 ⇒ G₁ = 1 ≥ 0.75`; for `R ≥ 4`: `R/2 - 1/2 - R/10 ≥ R/4`!
    by_cases hR4 : 4 ≤ R
    · have : (4 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR4
      linarith
    · have hbad0 : badSet.card = 0 := by
        have hlt : (badSet.card : ℝ) < 1 := by
          have : (R : ℝ) ≤ 3 := by exact_mod_cast (show R ≤ 3 by omega)
          linarith
        exact Nat.lt_one_iff.mp (by exact_mod_cast hlt)
      have hG1_eq : G₁ = R₁ := by omega
      have : (1 : ℝ) ≤ (G₁ : ℝ) := by exact_mod_cast (show 1 ≤ G₁ by omega)
      have : (R : ℝ) ≤ 3 := by exact_mod_cast (show R ≤ 3 by omega)
      linarith
  have hG2_ge : (R : ℝ) / 4 ≤ (G₂ : ℝ) := by
    have hbad2 : (Finset.univ.filter (fun r : Fin R₂ => ¬ good ⟨R₁ + r.val, by omega⟩)).card ≤ badSet.card := by
      refine Finset.card_le_card_of_injOn (fun r : Fin R₂ => (⟨R₁ + r.val, by omega⟩ : Fin R)) ?_ ?_
      · intro r hr; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
      · intro a _ b _ h; have := congrArg Fin.val h; dsimp only at this; exact Fin.ext (by omega)
    have hsum2 : G₂ + (Finset.univ.filter (fun r : Fin R₂ => ¬ good ⟨R₁ + r.val, by omega⟩)).card = R₂ := by
      simpa [G₂] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin R₂)))
        (p := fun r : Fin R₂ => good ⟨R₁ + r.val, by omega⟩)
    have hR2_lb : (R : ℝ) / 2 ≤ (R₂ : ℝ) := by
      have : R ≤ 2 * R₂ := by omega
      have hcast : (R : ℝ) ≤ 2 * (R₂ : ℝ) := by exact_mod_cast this
      linarith
    have hbad2_r : ((Finset.univ.filter (fun r : Fin R₂ => ¬ good ⟨R₁ + r.val, by omega⟩)).card : ℝ) ≤ (R : ℝ) / 10 :=
      (by exact_mod_cast hbad2 : _ ≤ (badSet.card : ℝ)).trans hbad
    have hsum2_r : (G₂ : ℝ) + ((Finset.univ.filter (fun r : Fin R₂ => ¬ good ⟨R₁ + r.val, by omega⟩)).card : ℝ) = (R₂ : ℝ) := by
      exact_mod_cast hsum2
    linarith
  have hG1_pos : 0 < G₁ := by
    have : (0 : ℝ) < (G₁ : ℝ) := by
      have : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
      linarith
    exact_mod_cast this
  have hG2_pos : 0 < G₂ := by
    have : (0 : ℝ) < (G₂ : ℝ) := by
      have : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
      linarith
    exact_mod_cast this
  -- Bound `normSqT u` using `discrete_nash_l2_decay`:
  have hu_bound : normSqT u ≤ ((d : ℝ) * C_nash) ^ ((d : ℝ) / 2) * (((G₁ : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2)) := by
    let uf : Fin (R₁ + 1) → Tor d L → ℝ := fun r => extSegBox hL hd hN β P ω x₀ A s_start (2 * d * r.val) *ᵥ δx
    have hδx_supp : ∀ z, z ∉ boxT x₀ A → δx z = 0 := fun z hz => ite_eq_right (by rintro rfl; exact hz hx)
    have hδx_blk : ∀ z ∈ blockedAtLayer hL hd hN P s_start ω, δx z = 0 :=
      fun z hz => ite_eq_right (by rintro rfl; exact hx_nb hz)
    have huf_l1 : ∀ r : Fin (R₁ + 1), ∑ z : Tor d L, |uf r z| ≤ 1 := by
      intro r
      have hnn : ∀ z, 0 ≤ uf r z := fun z => by
        dsimp only [uf]; simp only [Matrix.mulVec, dotProduct, δx]
        rw [Finset.sum_eq_single x]
        · simp [extSegBox_nonneg hL hd hN hβ P ω x₀ A]
        · intro a _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ x) h
      have habs : ∑ z : Tor d L, |uf r z| = ∑ z : Tor d L, extSegBox hL hd hN β P ω x₀ A s_start (2 * d * r.val) z x := by
        apply Finset.sum_congr rfl; intro z _
        rw [abs_of_nonneg (hnn z)]
        dsimp only [uf]; simp only [Matrix.mulVec, dotProduct, δx]
        rw [Finset.sum_eq_single x]
        · simp
        · intro a _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ x) h
      rw [habs]
      exact extSegBox_col_sum_le hL hd hN hβ P ω x₀ A s_start (2 * d * r.val) x
    have hres := discrete_nash_l2_decay hd3 hCn_pos hβ hN (fun r => normSqT (uf r))
      (fun r : Fin R₁ => good ⟨r.val, by omega⟩)
      (fun r => normSqT_nonneg _)
      (fun r => by
        have hstep : uf r.succ = extSegBox hL hd hN β P ω x₀ A (cycLayer s_start (2 * d * r.val)) (2 * d) *ᵥ uf r.castSucc := by
          dsimp only [uf]
          have hmul : 2 * d * (r.val + 1) = 2 * d * r.val + 2 * d := by ring
          change extSegBox hL hd hN β P ω x₀ A s_start (2 * d * (r.val + 1)) *ᵥ δx = _
          rw [hmul, extSegBox_add, ← Matrix.mulVec_mulVec]; rfl
        rw [hstep]
        exact (extSegBox_normSq_le hL hd hN hβ P ω x₀ A _ (2 * d) (uf r.castSucc)
          (extSegBox_normSq_le hL hd hN hβ P ω x₀ A s_start (2 * d * r.val) δx hδx_supp).2).1)
      (fun r hg => by
        have hstep : uf r.succ = extSegBox hL hd hN β P ω x₀ A (cycLayer s_start (2 * d * r.val)) (2 * d) *ᵥ uf r.castSucc := by
          dsimp only [uf]
          have hmul : 2 * d * (r.val + 1) = 2 * d * r.val + 2 * d := by ring
          change extSegBox hL hd hN β P ω x₀ A s_start (2 * d * (r.val + 1)) *ᵥ δx = _
          rw [hmul, extSegBox_add, ← Matrix.mulVec_mulVec]; rfl
        rw [hstep]
        have hdiss := one_round_dissipation_extSegBox hL hd hN hβ hN_big P ω x₀ A
          (cycLayer s_start (2 * d * r.val)) hg.1 (hBconst_all _ hg.1) (uf r.castSucc)
          (extSegBox_normSq_le hL hd hN hβ P ω x₀ A s_start (2 * d * r.val) δx hδx_supp).2
        have hns := hnash_step _ (uf r.castSucc) hg.2
          (extSegBox_normSq_le hL hd hN hβ P ω x₀ A s_start (2 * d * r.val) δx hδx_supp).2
          (extSegBox_mulVec_zero_on_blocked_of hL hd hN β P ω hdiag x₀ A s_start (2 * d * r.val) δx hδx_blk)
          (huf_l1 r.castSucc)
        have hmul_div : (β / (2 * C_nash * (N : ℝ))) * (normSqT (uf r.castSucc)) ^ (1 + 2 / (d : ℝ)) ≤
            (β / (2 * (N : ℝ))) * dirAll (blockedAtLayer hL hd hN P (cycLayer s_start (2 * d * r.val)) ω)
              (uf r.castSucc) := by
          have h1 : (normSqT (uf r.castSucc)) ^ (1 + 2 / (d : ℝ)) / C_nash ≤
              dirAll (blockedAtLayer hL hd hN P (cycLayer s_start (2 * d * r.val)) ω) (uf r.castSucc) :=
            (div_le_iff₀ hCn_pos).mpr (by linarith)
          have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ β / (2 * (N : ℝ)) by positivity)
          have heq : β / (2 * (N : ℝ)) * ((normSqT (uf r.castSucc)) ^ (1 + 2 / (d : ℝ)) / C_nash) =
              β / (2 * C_nash * (N : ℝ)) * (normSqT (uf r.castSucc)) ^ (1 + 2 / (d : ℝ)) := by ring
          linarith
        linarith)
      G₁ hG1_pos (by apply le_of_eq; dsimp only [G₁]; congr 1; ext r; simp)
    exact hres
  -- Bound `normSqT w` using `discrete_nash_l2_decay` backward over the second half `[R₁, R)`:
  have hw_bound : normSqT w ≤ ((d : ℝ) * C_nash) ^ ((d : ℝ) / 2) * (((G₂ : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2)) := by
    let wf : Fin (R₂ + 1) → Tor d L → ℝ := fun r =>
      (extSegBox hL hd hN β P ω x₀ A (cycLayer s_start (2 * d * (R - r.val))) (2 * d * r.val))ᵀ *ᵥ δy
    have hδy_supp : ∀ z, z ∉ boxT x₀ A → δy z = 0 := fun z hz => ite_eq_right (by rintro rfl; exact hz hy)
    have hδy_blk : ∀ z ∈ blockedAtLayer hL hd hN P (cycLayer s_start (2 * d * R)) ω, δy z = 0 :=
      fun z hz => ite_eq_right (by rintro rfl; exact hy_nb hz)
    have hcyc_end : ∀ r : Fin (R₂ + 1),
        cycLayer (cycLayer s_start (2 * d * (R - r.val))) (2 * d * r.val) =
          cycLayer s_start (2 * d * R) := by
      intro r; apply Fin.ext; simp only [cycLayer]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hadd : 2 * d * (R - r.val) + 2 * d * r.val = 2 * d * R := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by have := r.isLt; omega)]
      congr 1; omega
    have hwf_l1 : ∀ r : Fin (R₂ + 1), ∑ z : Tor d L, |wf r z| ≤ 1 := by
      intro r
      have hnn : ∀ z, 0 ≤ wf r z := fun z => by
        dsimp only [wf]; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, δy]
        rw [Finset.sum_eq_single y]
        · simp [extSegBox_nonneg hL hd hN hβ P ω x₀ A]
        · intro a _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ y) h
      have habs : ∑ z : Tor d L, |wf r z| =
          ∑ z : Tor d L, extSegBox hL hd hN β P ω x₀ A (cycLayer s_start (2 * d * (R - r.val))) (2 * d * r.val) y z := by
        apply Finset.sum_congr rfl; intro z _
        rw [abs_of_nonneg (hnn z)]
        dsimp only [wf]; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, δy]
        rw [Finset.sum_eq_single y]
        · simp
        · intro a _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ y) h
      rw [habs]
      exact extSegBox_row_sum_le hL hd hN hβ P ω x₀ A _ _ y
    have hwf_step : ∀ r : Fin R₂,
        wf r.succ =
          (extSegBox hL hd hN β P ω x₀ A (cycLayer s_start (2 * d * (R - 1 - r.val))) (2 * d))ᵀ *ᵥ wf r.castSucc := by
      intro r; dsimp only [wf]
      have hsub : R - (r.val + 1) = R - 1 - r.val := by omega
      have hmul : 2 * d * (r.val + 1) = 2 * d + 2 * d * r.val := by ring
      have hcyc : cycLayer (cycLayer s_start (2 * d * (R - 1 - r.val))) (2 * d) =
          cycLayer s_start (2 * d * (R - r.val)) := by
        apply Fin.ext; simp only [cycLayer]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hadd : 2 * d * (R - 1 - r.val) + 2 * d = 2 * d * (R - r.val) := by
          have : R - r.val = (R - 1 - r.val) + 1 := by have := r.isLt; omega
          rw [this]; ring
        congr 1; omega
      change (extSegBox hL hd hN β P ω x₀ A (cycLayer s_start (2 * d * (R - (r.val + 1)))) (2 * d * (r.val + 1)))ᵀ *ᵥ δy = _
      rw [hsub, hmul, extSegBox_add, hcyc, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]; rfl
    have hG2_eq : (Finset.univ.filter (fun r : Fin R₂ => good ⟨R - 1 - r.val, by omega⟩)).card = G₂ := by
      refine Finset.card_bij (fun r _ => (⟨R₂ - 1 - r.val, by omega⟩ : Fin R₂)) ?_ ?_ ?_
      · intro r hr
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hidx : (⟨R₁ + (R₂ - 1 - r.val), by omega⟩ : Fin R) = ⟨R - 1 - r.val, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx]; exact (Finset.mem_filter.mp hr).2
      · intro a _ b _ h; have := congrArg Fin.val h; dsimp only at this; exact Fin.ext (by omega)
      · intro b hb
        refine ⟨⟨R₂ - 1 - b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Fin.ext (by dsimp only; omega)⟩
        have hidx : (⟨R - 1 - (R₂ - 1 - b.val), by omega⟩ : Fin R) = ⟨R₁ + b.val, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx]; exact (Finset.mem_filter.mp hb).2
    have hres := discrete_nash_l2_decay hd3 hCn_pos hβ hN (fun r => normSqT (wf r))
      (fun r : Fin R₂ => good ⟨R - 1 - r.val, by omega⟩)
      (fun r => normSqT_nonneg _)
      (fun r => by
        rw [hwf_step r]
        exact (extSegBox_transpose_normSq_le hL hd hN hβ P ω x₀ A _ (2 * d) (wf r.castSucc)
          (extSegBox_transpose_normSq_le hL hd hN hβ P ω x₀ A _ _ δy hδy_supp).2).1)
      (fun r hg => by
        rw [hwf_step r]
        have hdiss := one_round_dissipation_extSegBox_bwd hL hd hN hβ hN_big P ω x₀ A
          (cycLayer s_start (2 * d * (R - 1 - r.val))) hg.1 (hBconst_all _ hg.1) (wf r.castSucc)
          (extSegBox_transpose_normSq_le hL hd hN hβ P ω x₀ A _ _ δy hδy_supp).2
        have hB_same : blockedAtLayer hL hd hN P (cycLayer s_start (2 * d * (R - r.val))) ω =
            blockedAtLayer hL hd hN P (cycLayer s_start (2 * d * (R - 1 - r.val))) ω := by
          have hcyc : cycLayer (cycLayer s_start (2 * d * (R - 1 - r.val))) (2 * d) =
              cycLayer s_start (2 * d * (R - r.val)) := by
            apply Fin.ext; simp only [cycLayer]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have hadd : 2 * d * (R - 1 - r.val) + 2 * d = 2 * d * (R - r.val) := by
              have : R - r.val = (R - 1 - r.val) + 1 := by have := r.isLt; omega
              rw [this]; ring
            congr 1; omega
          rw [← hcyc]
          exact hBconst_all _ hg.1 (2 * d) le_rfl
        have hns := hnash_step _ (wf r.castSucc) hg.2
          (extSegBox_transpose_normSq_le hL hd hN hβ P ω x₀ A _ _ δy hδy_supp).2
          (by
            change ∀ z ∈ blockedAtLayer hL hd hN P (cycLayer s_start (2 * d * (R - 1 - r.val))) ω,
              ((extSegBox hL hd hN β P ω x₀ A (cycLayer s_start (2 * d * (R - r.val))) (2 * d * r.val))ᵀ *ᵥ δy) z = 0
            rw [← hB_same]
            exact extSegBox_transpose_mulVec_zero_on_blocked_of hL hd hN β P ω hdiag x₀ A _ _ δy
              (by have hce := hcyc_end r.castSucc; simp only [Fin.val_castSucc] at hce; rwa [hce]))
          (hwf_l1 r.castSucc)
        have hmul_div : (β / (2 * C_nash * (N : ℝ))) * (normSqT (wf r.castSucc)) ^ (1 + 2 / (d : ℝ)) ≤
            (β / (2 * (N : ℝ))) * dirAll (blockedAtLayer hL hd hN P (cycLayer s_start (2 * d * (R - 1 - r.val))) ω)
              (wf r.castSucc) := by
          have h1 : (normSqT (wf r.castSucc)) ^ (1 + 2 / (d : ℝ)) / C_nash ≤
              dirAll (blockedAtLayer hL hd hN P (cycLayer s_start (2 * d * (R - 1 - r.val))) ω) (wf r.castSucc) :=
            (div_le_iff₀ hCn_pos).mpr (by linarith)
          have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ β / (2 * (N : ℝ)) by positivity)
          have heq : β / (2 * (N : ℝ)) * ((normSqT (wf r.castSucc)) ^ (1 + 2 / (d : ℝ)) / C_nash) =
              β / (2 * C_nash * (N : ℝ)) * (normSqT (wf r.castSucc)) ^ (1 + 2 / (d : ℝ)) := by ring
          linarith
        linarith)
      G₂ hG2_pos (by rw [← hG2_eq]; apply le_of_eq; congr 1; ext r; simp)
    have hwf_end : wf ⟨R₂, by omega⟩ = w := by
      have hsub : R - R₂ = R₁ := by omega
      dsimp only [wf, w]; rw [hsub]
    rw [hwf_end] at hres
    exact hres
  -- Combine `hu_bound` and `hw_bound` by Cauchy-Schwarz:
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hpow_le : ∀ G : ℕ, (R : ℝ) / 4 ≤ (G : ℝ) →
      ((d : ℝ) * C_nash) ^ ((d : ℝ) / 2) * (((G : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2)) ≤
      (4 * (d : ℝ) * C_nash) ^ ((d : ℝ) / 2) * (((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2)) := by
    intro G hG
    have h1 : ((R : ℝ) * β / (N : ℝ)) / 4 ≤ (G : ℝ) * β / (N : ℝ) := by
      have := mul_le_mul_of_nonneg_right hG (show 0 ≤ β / (N : ℝ) by positivity)
      have heq : (R : ℝ) / 4 * (β / (N : ℝ)) = ((R : ℝ) * β / (N : ℝ)) / 4 := by ring
      have heq2 : (G : ℝ) * (β / (N : ℝ)) = (G : ℝ) * β / (N : ℝ) := by ring
      linarith
    have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (show -(d : ℝ) / 2 ≤ 0 by linarith)
    have h4 : (((R : ℝ) * β / (N : ℝ)) / 4) ^ (-(d : ℝ) / 2) =
        ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) * (4 : ℝ) ^ ((d : ℝ) / 2) := by
      rw [Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 4), div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), show -(-(d : ℝ) / 2) = (d : ℝ) / 2 by ring]
    rw [h4] at h2
    calc ((d : ℝ) * C_nash) ^ ((d : ℝ) / 2) * ((G : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2)
        ≤ ((d : ℝ) * C_nash) ^ ((d : ℝ) / 2) * (((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) * 4 ^ ((d : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (4 ^ ((d : ℝ) / 2) * ((d : ℝ) * C_nash) ^ ((d : ℝ) / 2)) * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) := by
          ring
      _ = (4 * (d : ℝ) * C_nash) ^ ((d : ℝ) / 2) * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) := by
          rw [← Real.mul_rpow (by norm_num) (by positivity), mul_assoc]
  have hu' := hu_bound.trans (hpow_le G₁ hG1_ge)
  have hw' := hw_bound.trans (hpow_le G₂ hG2_ge)
  set B_val := (4 * (d : ℝ) * C_nash) ^ ((d : ℝ) / 2) * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2)
  rw [hsplit_entry]
  have hcs_sq : (ipT w u) ^ 2 ≤ normSqT w * normSqT u :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w u
  have hle_sq : (ipT w u) ^ 2 ≤ B_val ^ 2 := by
    rw [sq B_val]
    exact hcs_sq.trans (mul_le_mul hw' hu' (normSqT_nonneg _) (by positivity))
  have hB_nn : 0 ≤ B_val := by positivity
  nlinarith [sq_nonneg (ipT w u - B_val), sq_nonneg (ipT w u + B_val)]

/-- Discrete Nash `L²` decay + midpoint-splitting pointwise bound for `extSegBox` with `P = softPins ∪ testPins s₀ T₀`. -/
theorem extSegBox_pointwise_nash {d : ℕ} (hd3 : 3 ≤ d) :
    ∃ (M_nash : ℕ) (A₀ C_pt : ℝ), 20 * d + 20 < M_nash ∧ 1 ≤ A₀ ∧ 0 < C_pt ∧
      ∀ {L N : ℕ} [NeZero L] (hL : Even L) (hN : 0 < N)
        {β : ℝ} (hβ : 0 < β) (hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ))
        (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (ω : SwCfg d L N (by omega))
        (x₀ : Fin d → ℤ) {A : ℝ} (hA : A₀ ≤ A) {R_lift : ℕ}
        (hRA : A + 2 ≤ (R_lift : ℝ)) (hRL : (R_lift : ℝ) < (L : ℝ) / 2)
        (s_start : Fin (numLayers d N)) {R : ℕ} (hR : 2 ≤ R),
        let P := softPins d L N ∪ testPins s₀ T₀
        let good := fun r : Fin R =>
          JumpFreeRound hL (by omega) hN P ω (cycLayer s_start (2 * d * r.val)) ∧
          nashSparseT (blockedAtLayer hL (by omega) hN P (cycLayer s_start (2 * d * r.val)) ω)
            x₀ A M_nash R_lift
        ((Finset.univ.filter (fun r : Fin R => ¬ good r)).card : ℝ) ≤ (R : ℝ) / 10 →
        ∀ x ∈ boxT x₀ A, ∀ y ∈ boxT x₀ A,
          x ∉ blockedAtLayer hL (by omega) hN P s_start ω →
          y ∉ blockedAtLayer hL (by omega) hN P (cycLayer s_start (2 * d * R)) ω →
          extSegBox hL (by omega) hN β P ω x₀ A s_start (2 * d * R) y x ≤
            C_pt * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) := by
  obtain ⟨M_nash, A₀, C_pt, hM, hA0, hC, hgen⟩ := extSegBox_pointwise_nash_of hd3
  refine ⟨M_nash, A₀, C_pt, hM, hA0, hC, ?_⟩
  intro L N _ hL hN β hβ hN_big s₀ T₀ ω x₀ A hA R_lift hRA hRL s_start R hR P good hbad x hx y hy hx_nb hy_nb
  exact hgen hL hN hβ hN_big P ω (extLayerMat_block_diag hL (by omega) hN β s₀ T₀ ω)
    (fun s hjf => blockedAtLayer_const_of_jumpFreeRound hL (by omega) hN s₀ T₀ ω s hjf)
    x₀ hA hRA hRL s_start hR hbad x hx y hy hx_nb hy_nb

/-- Unconditional discrete Nash pointwise bound for the ordinary RW box kernel `extSegBox ... Finset.univ`. -/
theorem rwSegBox_pointwise_nash {d : ℕ} (hd3 : 3 ≤ d) :
    ∃ (A₀ C_pt : ℝ), 1 ≤ A₀ ∧ 0 < C_pt ∧
      ∀ {L N : ℕ} [NeZero L] (hL : Even L) (hN : 0 < N)
        {β : ℝ} (hβ : 0 < β) (hN_big : 8 * (d : ℝ) * β ≤ (N : ℝ))
        (ω : SwCfg d L N (by omega))
        (x₀ : Fin d → ℤ) {A : ℝ} (hA : A₀ ≤ A) {R_lift : ℕ}
        (hRA : A + 2 ≤ (R_lift : ℝ)) (hRL : (R_lift : ℝ) < (L : ℝ) / 2)
        (s_start : Fin (numLayers d N)) {R : ℕ} (hR : 2 ≤ R),
        ∀ x ∈ boxT x₀ A, ∀ y ∈ boxT x₀ A,
          extSegBox hL (by omega) hN β Finset.univ ω x₀ A s_start (2 * d * R) y x ≤
            C_pt * ((R : ℝ) * β / (N : ℝ)) ^ (-(d : ℝ) / 2) := by
  obtain ⟨M_nash, A₀, C_pt, _, hA0, hC, hgen⟩ := extSegBox_pointwise_nash_of hd3
  refine ⟨A₀, C_pt, hA0, hC, ?_⟩
  intro L N _ hL hN β hβ hN_big ω x₀ A hA R_lift hRA hRL s_start R hR x hx y hy
  have hblk_empty : ∀ s, blockedAtLayer hL (by omega) hN Finset.univ s ω = ∅ := by
    intro s; ext z
    simp [blockedAtLayer, blockedSet_univ_empty]
  have hgood_all : ∀ r : Fin R,
      JumpFreeRound hL (by omega) hN Finset.univ ω (cycLayer s_start (2 * d * r.val)) ∧
      nashSparseT (blockedAtLayer hL (by omega) hN Finset.univ (cycLayer s_start (2 * d * r.val)) ω)
        x₀ A M_nash R_lift := by
    intro r
    refine ⟨fun k e _ hused => ?_, ?_⟩
    · rw [blockedSet_univ_empty] at hused; simp [usedSw] at hused
    · rw [hblk_empty]
      intro z _
      have hemp : ((cubeZ x₀ R_lift).filter (fun w => redT w ∈ (∅ : Finset (Tor d L)))).filter
          (fun w => rhoZ w z ≤ (M_nash : ℝ)) = ∅ := by
        ext w; simp
      rw [hemp, Finset.card_empty]; omega
  have hbad0 : ((Finset.univ.filter (fun r : Fin R =>
      ¬ (JumpFreeRound hL (by omega) hN Finset.univ ω (cycLayer s_start (2 * d * r.val)) ∧
         nashSparseT (blockedAtLayer hL (by omega) hN Finset.univ (cycLayer s_start (2 * d * r.val)) ω)
           x₀ A M_nash R_lift))).card : ℝ) ≤ (R : ℝ) / 10 := by
    have hemp : Finset.univ.filter (fun r : Fin R =>
      ¬ (JumpFreeRound hL (by omega) hN Finset.univ ω (cycLayer s_start (2 * d * r.val)) ∧
         nashSparseT (blockedAtLayer hL (by omega) hN Finset.univ (cycLayer s_start (2 * d * r.val)) ω)
           x₀ A M_nash R_lift)) = ∅ := by
      ext r; simp [hgood_all r]
    rw [hemp, Finset.card_empty]; norm_num; positivity
  exact hgen hL hN hβ hN_big Finset.univ ω
    (fun s y' x' hdiff => by simp [hblk_empty] at hdiff)
    (fun s _ k _ => by simp [hblk_empty])
    x₀ hA hRA hRL s_start hR hbad0 x hx y hy
    (by simp [hblk_empty]) (by simp [hblk_empty])


end
end TothOCW
