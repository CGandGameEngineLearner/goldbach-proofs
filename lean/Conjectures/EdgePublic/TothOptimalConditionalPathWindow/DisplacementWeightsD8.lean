import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.DisplacementMomentsD8

namespace TothOCW
open Finset BigOperators Matrix
open scoped Classical Matrix

noncomputable section


set_option maxHeartbeats 1250000 in
/-- Shift identity for `layDir` by an arbitrary integer number of layers `a`. -/
lemma layDir_shift {d N : ℕ} (dir : Bool) (s_start : Fin (numLayers d N)) (a k : ℕ) :
    layDir dir s_start (a + k) = layDir dir (holeLayerDir dir s_start a) k := by
  cases dir
  · simp only [layDir, holeLayerDir, Bool.false_eq_true, ↓reduceIte]
    apply Fin.ext; simp only [cycLayer, Nat.mod_add_mod, Nat.add_assoc]
  · simp only [layDir, holeLayerDir, ↓reduceIte]
    apply Fin.ext
    let S := numLayers d N
    have hS : 0 < S := Nat.zero_lt_of_lt s_start.isLt
    simp only [cycLayerBack]
    have h1 : (s_start.val + S - a % S) % S + S - (k + 1) % S ≡
        s_start.val + S - a % S + (S - (k + 1) % S) [MOD S] := by
      have hm := Nat.mod_modEq (s_start.val + S - a % S) S
      have hlt := (Nat.mod_lt (k + 1) hS).le
      rw [show (s_start.val + S - a % S) % S + S - (k + 1) % S =
            (s_start.val + S - a % S) % S + (S - (k + 1) % S) by omega]
      exact hm.add_right _
    have h2 : s_start.val + S - (a + (k + 1)) % S + (a % S + (k + 1) % S) ≡
        s_start.val + S - a % S + (S - (k + 1) % S) + (a % S + (k + 1) % S) [MOD S] := by
      have ha := (Nat.mod_lt a hS).le
      have hb := (Nat.mod_lt (k + 1) hS).le
      have hc := (Nat.mod_lt (a + (k + 1)) hS).le
      have hrhs : s_start.val + S - a % S + (S - (k + 1) % S) + (a % S + (k + 1) % S) =
          s_start.val + 2 * S := by omega
      rw [hrhs]
      have hmod_sum : a % S + (k + 1) % S ≡ (a + (k + 1)) % S [MOD S] := by
        rw [Nat.ModEq, ← Nat.add_mod, Nat.mod_mod]
      have hlhs := hmod_sum.add_left (s_start.val + S - (a + (k + 1)) % S)
      rw [show s_start.val + S - (a + (k + 1)) % S + (a + (k + 1)) % S =
            s_start.val + S by omega] at hlhs
      exact hlhs.trans (by
        rw [Nat.ModEq, show s_start.val + 2 * S = (s_start.val + S) + S by omega]
        exact (Nat.add_mod_right (s_start.val + S) S).symm)
    have h3 := Nat.ModEq.add_right_cancel' (a % S + (k + 1) % S) h2
    have h4 : a + k + 1 = a + (k + 1) := by omega
    rw [h4]; exact h3.trans h1.symm


set_option maxHeartbeats 1250000 in
/-- Corollary 1 of `(D8)`: Markov spatial tail bound on `extSegBoxSeq` (both forward & backward)! -/
lemma extSegBoxSeq_tail_le_D8 {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβ : 0 < β) (P : Finset (VNet d L N)) (ω : SwCfg d L N hd)
    (x₀ : Fin d → ℤ) (A : ℝ) (lay : ℕ → Fin (numLayers d N)) (R pMom : ℕ)
    {u : Tor d L} (hu : u ∈ boxT x₀ A) {M_mom t_rad : ℝ} (hM : 0 ≤ M_mom) (ht : 0 < t_rad)
    (hmom : ∑ ξ : BitWalk d R, wWalk (pEdge β N) R ξ *
      (rhoZ (liftT x₀ (roundWalkPos hL hd hN P ω x₀ A lay ξ u R le_rfl)) (liftT x₀ u)) ^ pMom ≤ M_mom ^ pMom) :
    (∑ v ∈ (boxT x₀ A).filter (fun v => t_rad ≤ rhoZ (liftT x₀ v) (liftT x₀ u)),
      extSegBoxSeq hL hd hN β P ω x₀ A lay (2 * d * R) v u) ≤ (M_mom / t_rad) ^ pMom := by
  have hp0 : 0 ≤ pEdge β N := (pEdge_pos hβ hN).le
  have hp1 : pEdge β N ≤ 1 := pEdge_lt_one.le
  calc ∑ v ∈ (boxT x₀ A).filter (fun v => t_rad ≤ rhoZ (liftT x₀ v) (liftT x₀ u)),
        extSegBoxSeq hL hd hN β P ω x₀ A lay (2 * d * R) v u
      ≤ ∑ v ∈ (boxT x₀ A).filter (fun v => t_rad ≤ rhoZ (liftT x₀ v) (liftT x₀ u)),
          ∑ ξ : BitWalk d R, wWalk (pEdge β N) R ξ *
            if roundWalkPos hL hd hN P ω x₀ A lay ξ u R le_rfl = v then 1 else 0 :=
        Finset.sum_le_sum (fun v _ => extSegBoxSeq_le_roundWalk_prob hL hd hN hβ P ω x₀ A lay R hu v)
    _ = ∑ ξ : BitWalk d R, wWalk (pEdge β N) R ξ *
          ∑ v ∈ (boxT x₀ A).filter (fun v => t_rad ≤ rhoZ (liftT x₀ v) (liftT x₀ u)),
            if roundWalkPos hL hd hN P ω x₀ A lay ξ u R le_rfl = v then 1 else 0 := by
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro ξ _; rw [Finset.mul_sum]
    _ ≤ ∑ ξ : BitWalk d R, wWalk (pEdge β N) R ξ *
          ((rhoZ (liftT x₀ (roundWalkPos hL hd hN P ω x₀ A lay ξ u R le_rfl)) (liftT x₀ u)) ^ pMom / t_rad ^ pMom) := by
        apply Finset.sum_le_sum; intro ξ _
        apply mul_le_mul_of_nonneg_left _ (wWalk_nonneg hp0 hp1 R ξ)
        set xR := roundWalkPos hL hd hN P ω x₀ A lay ξ u R le_rfl
        have hsum_ind : (∑ v ∈ (boxT x₀ A).filter (fun v => t_rad ≤ rhoZ (liftT x₀ v) (liftT x₀ u)),
            if xR = v then (1 : ℝ) else 0) =
            if xR ∈ (boxT x₀ A).filter (fun v => t_rad ≤ rhoZ (liftT x₀ v) (liftT x₀ u)) then 1 else 0 := by
          have h1 : ∀ v ∈ (boxT x₀ A).filter (fun v => t_rad ≤ rhoZ (liftT x₀ v) (liftT x₀ u)),
              (if xR = v then (1 : ℝ) else 0) = if v = xR then 1 else 0 := fun v _ => by
            by_cases h : v = xR
            · subst h; simp
            · simp [h, Ne.symm h]
          rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
        rw [hsum_ind]
        split_ifs with hmem
        · have hge := (Finset.mem_filter.mp hmem).2
          rw [one_le_div (pow_pos ht pMom)]
          exact pow_le_pow_left₀ ht.le hge pMom
        · exact div_nonneg (pow_nonneg (rhoZ_nonneg _ _) _) (pow_nonneg ht.le _)
    _ = (∑ ξ : BitWalk d R, wWalk (pEdge β N) R ξ *
          (rhoZ (liftT x₀ (roundWalkPos hL hd hN P ω x₀ A lay ξ u R le_rfl)) (liftT x₀ u)) ^ pMom) / t_rad ^ pMom := by
        rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro ξ _; ring
    _ ≤ M_mom ^ pMom / t_rad ^ pMom := div_le_div_of_nonneg_right hmom (pow_nonneg ht.le _)
    _ = (M_mom / t_rad) ^ pMom := (div_pow _ _ _).symm

set_option maxHeartbeats 1250000 in
/-- Corollary 2 of `(D8)`: weighted `L¹` moment bound on `extSegBoxSeq` for ANY starting layer `s_any`,
ANY number of layers `m` (`m * β / (2 * d * N) ≤ 2 * β^s`), and BOTH directions `dir : Bool`! -/
lemma extSegBoxSeq_weighted_l1_le_D8 {d L N : ℕ} [NeZero L] (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β : ℝ} (hβ1 : 1 ≤ β) (s₀ : Fin (numLayers d N)) (T₀ : Finset (Tor d L)) (ω : SwCfg d L N hd)
    (x₀ : Fin d → ℤ) {A C_D8 : ℝ} (hLA : A + 1 < (L : ℝ) / 4) (hCD8 : 0 ≤ C_D8)
    (dir : Bool) (pMom : ℕ) (hpMom : 1 ≤ pMom)
    (hD8 : ∀ (r₀ : Fin N) (u : Tor d L), u ∈ boxT x₀ A →
      u ∉ blockedAtLayer hL hd hN (softPins d L N ∪ testPins s₀ T₀)
        (holeLayerDir dir (cycLayer s₀ (2 * d * r₀.val)) 0) ω →
      ∀ (R : ℕ), (R : ℝ) * β / (N : ℝ) ≤ 2 * β ^ ((d : ℝ) / 2) →
        ∑ ξ : BitWalk d R, wWalk (pEdge β N) R ξ *
          (rhoZ (liftT x₀ (roundWalkPos hL hd hN (softPins d L N ∪ testPins s₀ T₀) ω x₀ A
            (layDir dir (cycLayer s₀ (2 * d * r₀.val))) ξ u R le_rfl)) (liftT x₀ u)) ^ pMom ≤
          (C_D8 * (β ^ ((1 : ℝ) / 4) + Real.sqrt ((R : ℝ) * β / (N : ℝ)))) ^ pMom)
    (s_any : Fin (numLayers d N)) {m : ℕ}
    (hm_time : (m : ℝ) * β / (2 * (d : ℝ) * (N : ℝ)) ≤ 2 * β ^ ((d : ℝ) / 2))
    {a_scale : ℝ} (ha_ge : β ^ ((1 : ℝ) / 4) + Real.sqrt ((m : ℝ) * β / (2 * (d : ℝ) * (N : ℝ))) ≤ a_scale)
    {u : Tor d L} (hu : u ∈ boxT x₀ A)
    (hu_nb : u ∉ blockedAtLayer hL hd hN (softPins d L N ∪ testPins s₀ T₀) (holeLayerDir dir s_any 0) ω) :
    ∑ v ∈ boxT x₀ A, (1 + rhoZ (liftT x₀ v) (liftT x₀ u) / a_scale) ^ pMom *
      extSegBoxSeq hL hd hN β (softPins d L N ∪ testPins s₀ T₀) ω x₀ A (layDir dir s_any) m v u ≤
      ((1 + 4 * (d : ℝ)) + C_D8) ^ pMom := by
  set P := softPins d L N ∪ testPins s₀ T₀
  have hβ0 : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hp0 : 0 ≤ pEdge β N := (pEdge_pos hβ0 hN).le
  have hp1 : pEdge β N ≤ 1 := pEdge_lt_one.le
  have ha1 : 1 ≤ a_scale := by
    have : 1 ≤ β ^ ((1 : ℝ) / 4) := Real.one_le_rpow hβ1 (by norm_num)
    linarith [Real.sqrt_nonneg ((m : ℝ) * β / (2 * (d : ℝ) * (N : ℝ)))]
  have ha0 : 0 < a_scale := by linarith
  -- Support radius + column sum + hole preservation for any `k`-layer `extSegBoxSeq`:
  have hcol_le1 : ∀ (lay : ℕ → Fin (numLayers d N)) (k : ℕ) (z : Tor d L),
      ∑ v ∈ boxT x₀ A, extSegBoxSeq hL hd hN β P ω x₀ A lay k v z ≤ 1 := by
    intro lay k
    induction k with
    | zero =>
      intro z
      calc ∑ v ∈ boxT x₀ A, extSegBoxSeq hL hd hN β P ω x₀ A lay 0 v z
          ≤ ∑ v : Tor d L, (1 : Matrix (Tor d L) (Tor d L) ℝ) v z :=
            Finset.sum_le_univ_sum_of_nonneg (f := fun v => (1 : Matrix (Tor d L) (Tor d L) ℝ) v z) (fun v => by simp [Matrix.one_apply]; split_ifs <;> norm_num)
        _ = 1 := by simp [Matrix.one_apply]
    | succ k ih =>
      intro z
      have hrew : ∀ v, extSegBoxSeq hL hd hN β P ω x₀ A lay (k + 1) v z =
          ∑ w : Tor d L, extLayerBox hL hd hN β P ω x₀ A (lay k) v w * extSegBoxSeq hL hd hN β P ω x₀ A lay k w z :=
        fun v => by rw [extSegBoxSeq, Matrix.mul_apply]
      simp_rw [hrew]; rw [Finset.sum_comm]
      have hbox_only : ∑ w : Tor d L, ∑ v ∈ boxT x₀ A,
            extLayerBox hL hd hN β P ω x₀ A (lay k) v w * extSegBoxSeq hL hd hN β P ω x₀ A lay k w z =
          ∑ w ∈ boxT x₀ A, (∑ v ∈ boxT x₀ A, extLayerBox hL hd hN β P ω x₀ A (lay k) v w) *
            extSegBoxSeq hL hd hN β P ω x₀ A lay k w z := by
        simp_rw [← Finset.sum_mul]; symm; apply Finset.sum_subset (Finset.subset_univ _)
        intro w _ hw
        have : ∑ v ∈ boxT x₀ A, extLayerBox hL hd hN β P ω x₀ A (lay k) v w = 0 :=
          Finset.sum_eq_zero (fun v _ => by simp [extLayerBox, hw])
        rw [this, zero_mul]
      rw [hbox_only]
      calc ∑ w ∈ boxT x₀ A, (∑ v ∈ boxT x₀ A, extLayerBox hL hd hN β P ω x₀ A (lay k) v w) *
            extSegBoxSeq hL hd hN β P ω x₀ A lay k w z
          ≤ ∑ w ∈ boxT x₀ A, 1 * extSegBoxSeq hL hd hN β P ω x₀ A lay k w z := by
            apply Finset.sum_le_sum; intro w _
            apply mul_le_mul_of_nonneg_right _ (extSegBoxSeq_nonneg hL hd hN hβ0 P ω x₀ A lay k w z)
            calc ∑ v ∈ boxT x₀ A, extLayerBox hL hd hN β P ω x₀ A (lay k) v w
                ≤ ∑ v : Tor d L, extLayerMat hL hd hN β P ω (lay k) v w := by
                  refine (Finset.sum_le_sum fun v _ => ?_).trans
                    (Finset.sum_le_univ_sum_of_nonneg fun v => extLayerMat_nonneg hL hd hN hβ0 P ω (lay k) v w)
                  unfold extLayerBox; split_ifs
                  · exact le_rfl
                  · exact extLayerMat_nonneg hL hd hN hβ0 P ω (lay k) v w
              _ = 1 := extLayerMat_col_sum hL hd hN β P ω (lay k) w
        _ ≤ 1 := by simpa using ih z
  have hsupp_rho : ∀ (lay : ℕ → Fin (numLayers d N)) (k : ℕ) (v z : Tor d L),
      (k : ℝ) < rhoT v z → extSegBoxSeq hL hd hN β P ω x₀ A lay k v z = 0 := by
    intro lay k; induction k with
    | zero =>
      intro v z hlt
      have hne : v ≠ z := fun h => by subst h; rw [rhoT_self] at hlt; linarith
      simp [extSegBoxSeq, Matrix.one_apply, hne]
    | succ k ih =>
      intro v z hlt
      change (extLayerBox hL hd hN β P ω x₀ A (lay k) * extSegBoxSeq hL hd hN β P ω x₀ A lay k) v z = 0
      rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro w _
      by_cases h1 : 1 < rhoT v w
      · have hzero : extLayerBox hL hd hN β P ω x₀ A (lay k) v w = 0 := by
          unfold extLayerBox extLayerMat; split_ifs
          · exfalso; subst_vars; rw [rhoT_self] at h1; linarith
          · exfalso; subst_vars; have := rhoT_mate_le_one (layerM hd (lay k)) w; linarith
          · rfl
          · exfalso; subst_vars
            have hle : rhoT (layerPerm hL hd ω (lay k) w) w ≤ 1 := by
              rw [layerPerm_apply_eq]; split_ifs
              · exact rhoT_mate_le_one _ _
              · rw [rhoT_self]; exact zero_le_one
            linarith
          · rfl
          · rfl
        rw [hzero, zero_mul]
      · have h2 : (k : ℝ) < rhoT w z := by
          have htri := rhoT_tri v w z; push_cast at hlt; linarith
        rw [ih w z h2, mul_zero]
  have hhole_pres : ∀ (s_a : Fin (numLayers d N)) (k : ℕ) (v z : Tor d L),
      z ∉ blockedAtLayer hL hd hN P (holeLayerDir dir s_a 0) ω →
      v ∈ blockedAtLayer hL hd hN P (holeLayerDir dir s_a k) ω →
      extSegBoxSeq hL hd hN β P ω x₀ A (layDir dir s_a) k v z = 0 := by
    intro s_a k; induction k with
    | zero =>
      intro v z hz hv
      have hne : v ≠ z := fun h => hz (h ▸ hv)
      simp [extSegBoxSeq, Matrix.one_apply, hne]
    | succ k ih =>
      intro v z hz hv
      change (extLayerBox hL hd hN β P ω x₀ A (layDir dir s_a k) *
        extSegBoxSeq hL hd hN β P ω x₀ A (layDir dir s_a) k) v z = 0
      rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro w _
      by_cases hw : w ∈ blockedAtLayer hL hd hN P (holeLayerDir dir s_a k) ω
      · rw [ih w z hz hw, mul_zero]
      · have hzero : extLayerMat hL hd hN β P ω (layDir dir s_a k) v w = 0 := by
          cases dir
          · have hnext : holeLayerDir false s_a (k + 1) = nextLayer (layDir false s_a k) := by
              simpa [holeLayerDir, layDir] using cycLayer_succ s_a k
            rw [hnext] at hv
            exact extLayerMat_block_diag hL hd hN β s₀ T₀ ω (layDir false s_a k) v w
              (fun h => hw (Eq.mp h hv))
          · have hprev : holeLayerDir true s_a k = nextLayer (layDir true s_a k) := by
              simpa [holeLayerDir, layDir] using (nextLayer_cycLayerBack_succ s_a k).symm
            rw [hprev] at hw
            rw [← extLayerMat_symm hL hd hN β P ω (layDir true s_a k), Matrix.transpose_apply]
            exact extLayerMat_block_diag hL hd hN β s₀ T₀ ω (layDir true s_a k) w v
              (fun h => hw (Eq.mpr h hv))
        unfold extLayerBox; rw [hzero]; simp
  -- Case split on `m < 4 * d` vs `4 * d ≤ m`!
  by_cases hm_small : m < 4 * d
  · calc ∑ v ∈ boxT x₀ A, (1 + rhoZ (liftT x₀ v) (liftT x₀ u) / a_scale) ^ pMom *
          extSegBoxSeq hL hd hN β P ω x₀ A (layDir dir s_any) m v u
        ≤ ∑ v ∈ boxT x₀ A, (1 + 4 * (d : ℝ)) ^ pMom *
            extSegBoxSeq hL hd hN β P ω x₀ A (layDir dir s_any) m v u := by
          apply Finset.sum_le_sum; intro v hv
          by_cases hfar : (m : ℝ) < rhoT v u
          · rw [hsupp_rho _ m v u hfar, mul_zero, mul_zero]
          · push Not at hfar
            apply mul_le_mul_of_nonneg_right _ (extSegBoxSeq_nonneg hL hd hN hβ0 P ω x₀ A _ m v u)
            apply pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg (rhoZ_nonneg _ _) ha0.le))
            have hv_lt : rhoT v (redT x₀) < (L : ℝ) / 4 := lt_of_le_of_lt (Finset.mem_filter.mp hv).2 (by linarith)
            have hu_lt : rhoT u (redT x₀) < (L : ℝ) / 4 := lt_of_le_of_lt (Finset.mem_filter.mp hu).2 (by linarith)
            rw [rhoZ_liftT_eq_rhoT hv_lt hu_lt]
            have hmR : (m : ℝ) ≤ 4 * (d : ℝ) := by exact_mod_cast hm_small.le
            have hdiv : rhoT v u / a_scale ≤ 4 * (d : ℝ) :=
              (div_le_self (rhoT_nonneg _ _) ha1).trans (hfar.trans hmR)
            linarith
      _ = (1 + 4 * (d : ℝ)) ^ pMom * ∑ v ∈ boxT x₀ A, extSegBoxSeq hL hd hN β P ω x₀ A (layDir dir s_any) m v u :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (1 + 4 * (d : ℝ)) ^ pMom * 1 := mul_le_mul_of_nonneg_left (hcol_le1 _ m u) (by positivity)
      _ ≤ ((1 + 4 * (d : ℝ)) + C_D8) ^ pMom := by rw [mul_one]; exact pow_le_pow_left₀ (by positivity) (by linarith) pMom
  · -- `4 * d ≤ m`: peel off `k₁ < 2 * d` leading layers to hit a round boundary `cycLayer s₀ (2 * d * r₀)`!
    have hex_k1 : ∃ (k₁ : ℕ) (r₀ : Fin N), k₁ < 2 * d ∧
        holeLayerDir dir s_any k₁ = cycLayer s₀ (2 * d * r₀.val) := by
      let S := numLayers d N
      have hS : 0 < S := numLayers_pos hd hN
      have hd2 : 0 < 2 * d := by omega
      cases dir
      · let diff := (s_any.val + S - s₀.val) % S
        let k₁ := (2 * d - diff % (2 * d)) % (2 * d)
        have hk1_lt : k₁ < 2 * d := Nat.mod_lt _ hd2
        have hdvd : (2 * d) ∣ ((diff + k₁) % S) := by
          have h1 : (2 * d) ∣ (diff + k₁) := by
            have hm := Nat.mod_lt diff hd2
            dsimp only [k₁]; by_cases h0 : diff % (2 * d) = 0
            · rw [h0, Nat.sub_zero, Nat.mod_self, add_zero]; exact Nat.dvd_of_mod_eq_zero h0
            · rw [Nat.mod_eq_of_lt (by omega : 2 * d - diff % (2 * d) < 2 * d)]
              rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 2 * d - diff % (2 * d) < 2 * d),
                show diff % (2 * d) + (2 * d - diff % (2 * d)) = 2 * d by omega, Nat.mod_self]
          exact Nat.dvd_mod_iff ⟨N, rfl⟩ |>.mpr h1
        obtain ⟨q, hq⟩ := hdvd
        have hq_lt : q < N := by
          have hlt : (diff + k₁) % S < 2 * d * N := Nat.mod_lt _ hS
          rw [hq] at hlt; exact lt_of_mul_lt_mul_left hlt (Nat.zero_le _)
        refine ⟨k₁, ⟨q, hq_lt⟩, hk1_lt, ?_⟩
        apply Fin.ext; simp only [holeLayerDir, Bool.false_eq_true, ↓reduceIte, cycLayer]
        have hdiff_eq : (s₀.val + diff) % S = s_any.val := by
          have hs0 := s₀.isLt; have hsa := s_any.isLt
          dsimp only [diff]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show s₀.val + (s_any.val + S - s₀.val) = s_any.val + S by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hsa]
        have h1 : (s_any.val + k₁) % S = (s₀.val + (diff + k₁) % S) % S := by
          rw [← hdiff_eq, Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod_mod]
        rw [hq] at h1; exact h1
      · let diff := (s_any.val + S - s₀.val) % S
        let k₁ := diff % (2 * d)
        have hk1_lt : k₁ < 2 * d := Nat.mod_lt _ hd2
        have hdvd : (2 * d) ∣ (diff - k₁) := by
          dsimp only [k₁]; rw [Nat.dvd_iff_mod_eq_zero]
          have hdiv := Nat.div_add_mod diff (2 * d)
          have hsub : diff - diff % (2 * d) = 2 * d * (diff / (2 * d)) := by omega
          rw [hsub, Nat.mul_mod_right]
        obtain ⟨q, hq⟩ := hdvd
        have hq_lt : q < N := by
          have hlt : diff - k₁ < 2 * d * N := lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ hS)
          rw [hq] at hlt; exact lt_of_mul_lt_mul_left hlt (Nat.zero_le _)
        refine ⟨k₁, ⟨q, hq_lt⟩, hk1_lt, ?_⟩
        apply Fin.ext; simp only [holeLayerDir, ↓reduceIte, cycLayerBack, cycLayer]
        have hdiff_eq : (s₀.val + diff) % S = s_any.val := by
          have hs0 := s₀.isLt; have hsa := s_any.isLt
          dsimp only [diff]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show s₀.val + (s_any.val + S - s₀.val) = s_any.val + S by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hsa]
        have hk1_ltS : k₁ < S := by
          exact hk1_lt.trans_le (Nat.le_mul_of_pos_right _ hN)
        rw [Nat.mod_eq_of_lt hk1_ltS]
        have hk1_le : k₁ ≤ diff := Nat.mod_le _ _
        have h1 : (s_any.val + S - k₁) % S = (s₀.val + (diff - k₁)) % S := by
          rw [← hdiff_eq]
          have h2 : (s₀.val + diff) % S + (S - k₁) ≡ s₀.val + diff + (S - k₁) [MOD S] :=
            (Nat.mod_modEq _ S).add_right _
          rw [show (s₀.val + diff) % S + S - k₁ = (s₀.val + diff) % S + (S - k₁) by omega]
          refine h2.trans ?_
          rw [Nat.ModEq, show s₀.val + diff + (S - k₁) = s₀.val + (diff - k₁) + S by omega, Nat.add_mod_right]
        rw [hq] at h1; exact h1
    obtain ⟨k₁, r₀, hk1_lt, hk1_eq⟩ := hex_k1
    let R : ℕ := (m - k₁) / (2 * d)
    let k₂ : ℕ := (m - k₁) % (2 * d)
    have hk2_lt : k₂ < 2 * d := Nat.mod_lt _ (by omega)
    have hm_split : k₁ + 2 * d * R + k₂ = m := by
      have hdiv := Nat.div_add_mod (m - k₁) (2 * d); dsimp only [R, k₂]; omega
    have hR_time : (R : ℝ) * β / (N : ℝ) ≤ 2 * β ^ ((d : ℝ) / 2) := by
      have h2dR_le : (2 * (d : ℝ)) * (R : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 * d * R ≤ m by omega)
      have h1 : (R : ℝ) * β / (N : ℝ) ≤ (m : ℝ) * β / (2 * (d : ℝ) * (N : ℝ)) := by
        rw [div_le_div_iff₀ hN0 (by positivity)]
        linarith only [mul_le_mul_of_nonneg_right h2dR_le (mul_nonneg hβ0.le hN0.le)]
      exact h1.trans hm_time
    have hR_scale : β ^ ((1 : ℝ) / 4) + Real.sqrt ((R : ℝ) * β / (N : ℝ)) ≤ a_scale := by
      refine le_trans ?_ ha_ge
      apply sum_mono_pair le_rfl (Real.sqrt_le_sqrt _)
      have h2dR_le : (2 * (d : ℝ)) * (R : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 * d * R ≤ m by omega)
      rw [div_le_div_iff₀ hN0 (by positivity)]; linarith only [mul_le_mul_of_nonneg_right h2dR_le (mul_nonneg hβ0.le hN0.le)]
    -- Factor `extSegBoxSeq m = tail(k₂) * mid(2*d*R) * head(k₁)`:
    set lay0 := layDir dir s_any
    set lay1 := fun k => lay0 (k₁ + k)
    set lay2 := fun k => lay0 (k₁ + 2 * d * R + k)
    have hlay1_eq : lay1 = layDir dir (cycLayer s₀ (2 * d * r₀.val)) := by
      funext k; dsimp only [lay1, lay0]; rw [← hk1_eq]
      exact layDir_shift dir s_any k₁ k
    have hfac : extSegBoxSeq hL hd hN β P ω x₀ A lay0 m =
        extSegBoxSeq hL hd hN β P ω x₀ A lay2 k₂ *
        extSegBoxSeq hL hd hN β P ω x₀ A lay1 (2 * d * R) *
        extSegBoxSeq hL hd hN β P ω x₀ A lay0 k₁ := by
      rw [← hm_split, extSegBoxSeq_add, extSegBoxSeq_add, Matrix.mul_assoc]
    -- Bound the middle weighted sum for each `w₁ ∈ boxT x₀ A` (hole at `k₁`):
    have hmid_wt : ∀ w₁ ∈ boxT x₀ A,
        w₁ ∉ blockedAtLayer hL hd hN P (holeLayerDir dir (cycLayer s₀ (2 * d * r₀.val)) 0) ω →
        ∑ w₂ ∈ boxT x₀ A, ((1 + 4 * (d : ℝ)) + rhoZ (liftT x₀ w₂) (liftT x₀ w₁) / a_scale) ^ pMom *
          extSegBoxSeq hL hd hN β P ω x₀ A lay1 (2 * d * R) w₂ w₁ ≤
        ((1 + 4 * (d : ℝ)) + C_D8) ^ pMom := by
      intro w₁ hw1 hw1_nb
      rw [hlay1_eq]
      have hD8_w1 := hD8 r₀ w₁ hw1 hw1_nb R hR_time
      have hstep1 : ∑ w₂ ∈ boxT x₀ A, ((1 + 4 * (d : ℝ)) + rhoZ (liftT x₀ w₂) (liftT x₀ w₁) / a_scale) ^ pMom *
            extSegBoxSeq hL hd hN β P ω x₀ A (layDir dir (cycLayer s₀ (2 * d * r₀.val))) (2 * d * R) w₂ w₁ ≤
          ∑ ξ : BitWalk d R, wWalk (pEdge β N) R ξ *
            ((1 + 4 * (d : ℝ)) +
              rhoZ (liftT x₀ (roundWalkPos hL hd hN P ω x₀ A (layDir dir (cycLayer s₀ (2 * d * r₀.val))) ξ w₁ R le_rfl))
                (liftT x₀ w₁) / a_scale) ^ pMom := by
        calc ∑ w₂ ∈ boxT x₀ A, _
            ≤ ∑ w₂ ∈ boxT x₀ A, ((1 + 4 * (d : ℝ)) + rhoZ (liftT x₀ w₂) (liftT x₀ w₁) / a_scale) ^ pMom *
                ∑ ξ : BitWalk d R, wWalk (pEdge β N) R ξ *
                  if roundWalkPos hL hd hN P ω x₀ A (layDir dir (cycLayer s₀ (2 * d * r₀.val))) ξ w₁ R le_rfl = w₂ then 1 else 0 :=
              Finset.sum_le_sum fun w₂ _ => mul_le_mul_of_nonneg_left
                (extSegBoxSeq_le_roundWalk_prob hL hd hN hβ0 P ω x₀ A _ R hw1 w₂) (pow_nonneg (add_nonneg (by positivity) (div_nonneg (rhoZ_nonneg _ _) ha0.le)) _)
          _ = ∑ ξ : BitWalk d R, wWalk (pEdge β N) R ξ *
                ∑ w₂ ∈ boxT x₀ A, ((1 + 4 * (d : ℝ)) + rhoZ (liftT x₀ w₂) (liftT x₀ w₁) / a_scale) ^ pMom *
                  if roundWalkPos hL hd hN P ω x₀ A (layDir dir (cycLayer s₀ (2 * d * r₀.val))) ξ w₁ R le_rfl = w₂ then 1 else 0 := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro ξ _; apply Finset.sum_congr rfl; intro w₂ _; ring
          _ ≤ _ := by
              apply Finset.sum_le_sum; intro ξ _
              apply mul_le_mul_of_nonneg_left _ (wWalk_nonneg hp0 hp1 R ξ)
              set xR := roundWalkPos hL hd hN P ω x₀ A (layDir dir (cycLayer s₀ (2 * d * r₀.val))) ξ w₁ R le_rfl
              have hpick : ∀ w₂ ∈ boxT x₀ A,
                  ((1 + 4 * (d : ℝ)) + rhoZ (liftT x₀ w₂) (liftT x₀ w₁) / a_scale) ^ pMom *
                    (if xR = w₂ then (1 : ℝ) else 0) =
                  if w₂ = xR then ((1 + 4 * (d : ℝ)) + rhoZ (liftT x₀ xR) (liftT x₀ w₁) / a_scale) ^ pMom else 0 := by
                intro w₂ _; by_cases h : w₂ = xR
                · subst h; simp
                · simp [h, Ne.symm h]
              rw [Finset.sum_congr rfl hpick, Finset.sum_ite_eq']
              split_ifs
              · exact le_rfl
              exact pow_nonneg (add_nonneg (by positivity) (div_nonneg (rhoZ_nonneg _ _) ha0.le)) _
      refine hstep1.trans ?_
      have hmink := finite_Lp_minkowski (wWalk (pEdge β N) R) (fun _ => 1 + 4 * (d : ℝ))
        (fun ξ => rhoZ (liftT x₀ (roundWalkPos hL hd hN P ω x₀ A (layDir dir (cycLayer s₀ (2 * d * r₀.val))) ξ w₁ R le_rfl))
          (liftT x₀ w₁) / a_scale)
        (wWalk_nonneg hp0 hp1 R) (fun _ => by positivity) (fun _ => div_nonneg (rhoZ_nonneg _ _) ha0.le) hpMom
      have h1const : (∑ ξ : BitWalk d R, wWalk (pEdge β N) R ξ * (1 + 4 * (d : ℝ)) ^ pMom) ^ (1 / (pMom : ℝ)) =
          1 + 4 * (d : ℝ) := by
        rw [← Finset.sum_mul, wWalk_sum_eq_one, one_mul, ← Real.rpow_natCast _ pMom,
          ← Real.rpow_mul (by positivity), mul_one_div_cancel (Nat.cast_pos.mpr (by omega : 0 < pMom)).ne', Real.rpow_one]
      have h2bound : (∑ ξ : BitWalk d R, wWalk (pEdge β N) R ξ *
            (rhoZ (liftT x₀ (roundWalkPos hL hd hN P ω x₀ A (layDir dir (cycLayer s₀ (2 * d * r₀.val))) ξ w₁ R le_rfl))
              (liftT x₀ w₁) / a_scale) ^ pMom) ^ (1 / (pMom : ℝ)) ≤ C_D8 := by
        have hdiv_sum : ∑ ξ : BitWalk d R, wWalk (pEdge β N) R ξ *
              (rhoZ (liftT x₀ (roundWalkPos hL hd hN P ω x₀ A (layDir dir (cycLayer s₀ (2 * d * r₀.val))) ξ w₁ R le_rfl))
                (liftT x₀ w₁) / a_scale) ^ pMom ≤ C_D8 ^ pMom := by
          have hrew : ∑ ξ : BitWalk d R, wWalk (pEdge β N) R ξ *
                (rhoZ (liftT x₀ (roundWalkPos hL hd hN P ω x₀ A (layDir dir (cycLayer s₀ (2 * d * r₀.val))) ξ w₁ R le_rfl))
                  (liftT x₀ w₁) / a_scale) ^ pMom =
              (∑ ξ : BitWalk d R, wWalk (pEdge β N) R ξ *
                (rhoZ (liftT x₀ (roundWalkPos hL hd hN P ω x₀ A (layDir dir (cycLayer s₀ (2 * d * r₀.val))) ξ w₁ R le_rfl))
                  (liftT x₀ w₁)) ^ pMom) / a_scale ^ pMom := by
            rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro ξ _; rw [div_pow]; ring
          rw [hrew, div_le_iff₀ (pow_pos ha0 pMom)]
          refine hD8_w1.trans ?_
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hR_scale hCD8) pMom
        have hrp := Real.rpow_le_rpow (Finset.sum_nonneg fun ξ _ => mul_nonneg (wWalk_nonneg hp0 hp1 R ξ) (pow_nonneg (div_nonneg (rhoZ_nonneg _ _) ha0.le) pMom))
          hdiv_sum (by positivity : (0 : ℝ) ≤ 1 / (pMom : ℝ))
        refine hrp.trans_eq ?_
        rw [← Real.rpow_natCast C_D8 pMom, ← Real.rpow_mul hCD8,
          mul_one_div_cancel (Nat.cast_pos.mpr (by omega : 0 < pMom)).ne', Real.rpow_one]
      rw [h1const] at hmink
      have htot_lp : (∑ ξ : BitWalk d R, wWalk (pEdge β N) R ξ *
            ((1 + 4 * (d : ℝ)) +
              rhoZ (liftT x₀ (roundWalkPos hL hd hN P ω x₀ A (layDir dir (cycLayer s₀ (2 * d * r₀.val))) ξ w₁ R le_rfl))
                (liftT x₀ w₁) / a_scale) ^ pMom) ^ (1 / (pMom : ℝ)) ≤ (1 + 4 * (d : ℝ)) + C_D8 :=
        hmink.trans (sum_mono_pair le_rfl h2bound)
      have hnn : 0 ≤ ∑ ξ : BitWalk d R, wWalk (pEdge β N) R ξ *
          ((1 + 4 * (d : ℝ)) +
            rhoZ (liftT x₀ (roundWalkPos hL hd hN P ω x₀ A (layDir dir (cycLayer s₀ (2 * d * r₀.val))) ξ w₁ R le_rfl))
              (liftT x₀ w₁) / a_scale) ^ pMom :=
        Finset.sum_nonneg (fun ξ _ => mul_nonneg (wWalk_nonneg hp0 hp1 R ξ)
          (pow_nonneg (add_nonneg (by positivity) (div_nonneg (rhoZ_nonneg _ _) ha0.le)) _))
      have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hnn _) htot_lp pMom
      rw [← Real.rpow_natCast _ pMom, ← Real.rpow_mul hnn,
        one_div_mul_cancel (Nat.cast_pos.mpr (by omega : 0 < pMom)).ne', Real.rpow_one] at hpow
      exact hpow
    -- Expand `hfac` and sum over `v`, `w₂`, `w₁`:
    have hexp_mat : ∀ v ∈ boxT x₀ A,
        extSegBoxSeq hL hd hN β P ω x₀ A lay0 m v u =
        ∑ w₁ ∈ boxT x₀ A, ∑ w₂ ∈ boxT x₀ A,
          extSegBoxSeq hL hd hN β P ω x₀ A lay2 k₂ v w₂ *
          extSegBoxSeq hL hd hN β P ω x₀ A lay1 (2 * d * R) w₂ w₁ *
          extSegBoxSeq hL hd hN β P ω x₀ A lay0 k₁ w₁ u := by
      intro v _
      rw [hfac, Matrix.mul_apply]
      have hbox_w1 : ∀ w₁ : Tor d L, w₁ ∉ boxT x₀ A →
          (extSegBoxSeq hL hd hN β P ω x₀ A lay2 k₂ * extSegBoxSeq hL hd hN β P ω x₀ A lay1 (2 * d * R)) v w₁ *
            extSegBoxSeq hL hd hN β P ω x₀ A lay0 k₁ w₁ u = 0 := by
        intro w₁ hw1
        by_cases hk1z : k₁ = 0
        · subst hk1z; simp [extSegBoxSeq, Matrix.one_apply, show w₁ ≠ u from fun h => hw1 (h ▸ hu)]
        · have hzero : extSegBoxSeq hL hd hN β P ω x₀ A lay0 k₁ w₁ u = 0 := by
            obtain ⟨k', rfl⟩ : ∃ k', k₁ = k' + 1 := ⟨k₁ - 1, by omega⟩
            change (extLayerBox hL hd hN β P ω x₀ A (lay0 k') * extSegBoxSeq hL hd hN β P ω x₀ A lay0 k') w₁ u = 0
            rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro z _
            simp [extLayerBox, hw1]
          rw [hzero, mul_zero]
      rw [← Finset.sum_subset (Finset.subset_univ (boxT x₀ A)) (fun w₁ _ hw1 => hbox_w1 w₁ hw1)]
      apply Finset.sum_congr rfl; intro w₁ _
      rw [Matrix.mul_apply, Finset.sum_mul]
      have hbox_w2 : ∀ w₂ : Tor d L, w₂ ∉ boxT x₀ A →
          extSegBoxSeq hL hd hN β P ω x₀ A lay2 k₂ v w₂ *
            extSegBoxSeq hL hd hN β P ω x₀ A lay1 (2 * d * R) w₂ w₁ *
            extSegBoxSeq hL hd hN β P ω x₀ A lay0 k₁ w₁ u = 0 := by
        intro w₂ hw2
        have hRpos : 0 < 2 * d * R := by
          have : 2 * d ≤ m - k₁ := by omega
          have : 1 ≤ R := Nat.div_pos this (by omega)
          positivity
        obtain ⟨r', hr'⟩ : ∃ r', 2 * d * R = r' + 1 := ⟨2 * d * R - 1, by omega⟩
        have hzero : extSegBoxSeq hL hd hN β P ω x₀ A lay1 (2 * d * R) w₂ w₁ = 0 := by
          rw [hr']; change (extLayerBox hL hd hN β P ω x₀ A (lay1 r') * extSegBoxSeq hL hd hN β P ω x₀ A lay1 r') w₂ w₁ = 0
          rw [Matrix.mul_apply]; apply Finset.sum_eq_zero; intro z _
          simp [extLayerBox, hw2]
        rw [hzero, mul_zero, zero_mul]
      rw [← Finset.sum_subset (Finset.subset_univ (boxT x₀ A)) (fun w₂ _ hw2 => hbox_w2 w₂ hw2)]
    calc ∑ v ∈ boxT x₀ A, (1 + rhoZ (liftT x₀ v) (liftT x₀ u) / a_scale) ^ pMom *
          extSegBoxSeq hL hd hN β P ω x₀ A lay0 m v u
        = ∑ w₁ ∈ boxT x₀ A, extSegBoxSeq hL hd hN β P ω x₀ A lay0 k₁ w₁ u *
            ∑ w₂ ∈ boxT x₀ A, extSegBoxSeq hL hd hN β P ω x₀ A lay1 (2 * d * R) w₂ w₁ *
              ∑ v ∈ boxT x₀ A, (1 + rhoZ (liftT x₀ v) (liftT x₀ u) / a_scale) ^ pMom *
                extSegBoxSeq hL hd hN β P ω x₀ A lay2 k₂ v w₂ := by
          rw [Finset.sum_congr rfl (fun v hv => by rw [hexp_mat v hv, Finset.mul_sum])]
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro w₁ _
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro w₂ _
          apply Finset.sum_congr rfl; intro v _; ring
      _ ≤ ∑ w₁ ∈ boxT x₀ A, extSegBoxSeq hL hd hN β P ω x₀ A lay0 k₁ w₁ u *
            ∑ w₂ ∈ boxT x₀ A, extSegBoxSeq hL hd hN β P ω x₀ A lay1 (2 * d * R) w₂ w₁ *
              ((1 + 4 * (d : ℝ)) + rhoZ (liftT x₀ w₂) (liftT x₀ w₁) / a_scale) ^ pMom := by
          apply Finset.sum_le_sum; intro w₁ hw1
          by_cases hfar1 : (k₁ : ℝ) < rhoT w₁ u
          · rw [hsupp_rho lay0 k₁ w₁ u hfar1, zero_mul, zero_mul]
          · push Not at hfar1
            apply mul_le_mul_of_nonneg_left _ (extSegBoxSeq_nonneg hL hd hN hβ0 P ω x₀ A lay0 k₁ w₁ u)
            apply Finset.sum_le_sum; intro w₂ hw2
            apply mul_le_mul_of_nonneg_left _ (extSegBoxSeq_nonneg hL hd hN hβ0 P ω x₀ A lay1 (2 * d * R) w₂ w₁)
            calc ∑ v ∈ boxT x₀ A, (1 + rhoZ (liftT x₀ v) (liftT x₀ u) / a_scale) ^ pMom *
                    extSegBoxSeq hL hd hN β P ω x₀ A lay2 k₂ v w₂
                ≤ ∑ v ∈ boxT x₀ A, ((1 + 4 * (d : ℝ)) + rhoZ (liftT x₀ w₂) (liftT x₀ w₁) / a_scale) ^ pMom *
                    extSegBoxSeq hL hd hN β P ω x₀ A lay2 k₂ v w₂ := by
                  apply Finset.sum_le_sum; intro v hv
                  by_cases hfar2 : (k₂ : ℝ) < rhoT v w₂
                  · rw [hsupp_rho lay2 k₂ v w₂ hfar2, mul_zero, mul_zero]
                  · push Not at hfar2
                    apply mul_le_mul_of_nonneg_right _ (extSegBoxSeq_nonneg hL hd hN hβ0 P ω x₀ A lay2 k₂ v w₂)
                    apply pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg (rhoZ_nonneg _ _) ha0.le))
                    have hv_lt : rhoT v (redT x₀) < (L : ℝ) / 4 := lt_of_le_of_lt (Finset.mem_filter.mp hv).2 (by linarith)
                    have hu_lt : rhoT u (redT x₀) < (L : ℝ) / 4 := lt_of_le_of_lt (Finset.mem_filter.mp hu).2 (by linarith)
                    have hw1_lt : rhoT w₁ (redT x₀) < (L : ℝ) / 4 := lt_of_le_of_lt (Finset.mem_filter.mp hw1).2 (by linarith)
                    have hw2_lt : rhoT w₂ (redT x₀) < (L : ℝ) / 4 := lt_of_le_of_lt (Finset.mem_filter.mp hw2).2 (by linarith)
                    have htri : rhoZ (liftT x₀ v) (liftT x₀ u) ≤
                        rhoZ (liftT x₀ v) (liftT x₀ w₂) + rhoZ (liftT x₀ w₂) (liftT x₀ w₁) + rhoZ (liftT x₀ w₁) (liftT x₀ u) :=
                      (rhoZ_tri _ (liftT x₀ w₁) _).trans (sum_mono_pair (rhoZ_tri _ (liftT x₀ w₂) _) le_rfl)
                    rw [rhoZ_liftT_eq_rhoT hv_lt hw2_lt, rhoZ_liftT_eq_rhoT hw1_lt hu_lt] at htri
                    have hk1R : (k₁ : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hk1_lt.le
                    have hk2R : (k₂ : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hk2_lt.le
                    have hsum_d : rhoZ (liftT x₀ v) (liftT x₀ u) ≤ 4 * (d : ℝ) + rhoZ (liftT x₀ w₂) (liftT x₀ w₁) := by
                      linarith
                    have hdiv := div_le_div_of_nonneg_right hsum_d ha0.le
                    rw [add_div] at hdiv
                    have h4d : 4 * (d : ℝ) / a_scale ≤ 4 * (d : ℝ) := div_le_self (by positivity) ha1
                    linarith
              _ = ((1 + 4 * (d : ℝ)) + rhoZ (liftT x₀ w₂) (liftT x₀ w₁) / a_scale) ^ pMom *
                    ∑ v ∈ boxT x₀ A, extSegBoxSeq hL hd hN β P ω x₀ A lay2 k₂ v w₂ := (Finset.mul_sum _ _ _).symm
              _ ≤ ((1 + 4 * (d : ℝ)) + rhoZ (liftT x₀ w₂) (liftT x₀ w₁) / a_scale) ^ pMom * 1 :=
                  mul_le_mul_of_nonneg_left (hcol_le1 lay2 k₂ w₂) (pow_nonneg (add_nonneg (by positivity) (div_nonneg (rhoZ_nonneg _ _) ha0.le)) _)
              _ = _ := mul_one _
      _ ≤ ∑ w₁ ∈ boxT x₀ A, extSegBoxSeq hL hd hN β P ω x₀ A lay0 k₁ w₁ u * ((1 + 4 * (d : ℝ)) + C_D8) ^ pMom := by
          apply Finset.sum_le_sum; intro w₁ hw1
          by_cases hw1_blk : w₁ ∈ blockedAtLayer hL hd hN P (holeLayerDir dir s_any k₁) ω
          · rw [hhole_pres s_any k₁ w₁ u hu_nb hw1_blk, zero_mul, zero_mul]
          · apply mul_le_mul_of_nonneg_left _ (extSegBoxSeq_nonneg hL hd hN hβ0 P ω x₀ A lay0 k₁ w₁ u)
            have hw1_nb : w₁ ∉ blockedAtLayer hL hd hN P (holeLayerDir dir (cycLayer s₀ (2 * d * r₀.val)) 0) ω := by
              have h0 : holeLayerDir dir (cycLayer s₀ (2 * d * r₀.val)) 0 = cycLayer s₀ (2 * d * r₀.val) := by
                cases dir <;> simp [holeLayerDir, cycLayer_zero, cycLayerBack_zero]
              rw [h0, ← hk1_eq]; exact hw1_blk
            simpa [mul_comm] using hmid_wt w₁ hw1 hw1_nb
      _ = (∑ w₁ ∈ boxT x₀ A, extSegBoxSeq hL hd hN β P ω x₀ A lay0 k₁ w₁ u) * ((1 + 4 * (d : ℝ)) + C_D8) ^ pMom :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * ((1 + 4 * (d : ℝ)) + C_D8) ^ pMom := mul_le_mul_of_nonneg_right (hcol_le1 lay0 k₁ u) (by positivity)
      _ = _ := one_mul _

end
end TothOCW

