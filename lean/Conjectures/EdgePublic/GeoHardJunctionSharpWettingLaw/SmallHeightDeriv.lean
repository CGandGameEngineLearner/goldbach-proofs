import Mathlib
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.Defs
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.SmallHeight

/-!
  Differentiability of `finMin` and `finE`, uniform exponential decay `(U9)`,
  exact mixed-difference lower bound `|a*b|/(3^m - 3^{-m}) <= E_m(a,b) - E_m(a,0) - E_m(0,b)`,
  and second-derivative estimate `(U13)` `d_{22} E_n(a,c) = 1/2 + O(n q^{2n} + c^2)`.
-/

namespace GeoHardJunction

open Filter Topology

noncomputable def finK {m : ℕ} (v : Fin (m + 1) → ℝ) (i : Fin m) : ℝ :=
  kFun (v i.castSucc + v i.succ)

lemma finMin_k_props {a b : ℝ} {m : ℕ} (hm : 1 ≤ m) (ha : |a| ≤ δ₁) (hb : |b| ≤ δ₁) :
    (∀ i : Fin m, 3 / 8 ≤ finK (finMin a b m) i) ∧
    (∀ i : Fin m, finK (finMin a b m) i ≤ 2 / 5) ∧
    ∑ i : Fin m, (finK (finMin a b m) i - p0) ≤ 3 / 32 := by
  have hv := (finMin_spec hm ha hb).1.2.2
  have hsum : ∀ i : Fin m, |finMin a b m i.castSucc + finMin a b m i.succ| ≤ 1 / 8 := fun i =>
    (abs_add_le _ _).trans (by unfold δ₁ at *; linarith [hv i.castSucc, hv i.succ])
  refine ⟨fun i => (kFun_bounds (hsum i)).1, fun i => (kFun_bounds (hsum i)).2.1, ?_⟩
  have he := (finMin_energy_sum_le hm ha hb).2.2
  have hab : a ^ 2 + b ^ 2 ≤ 2 * δ₁ ^ 2 := by
    nlinarith only [sq_abs a, sq_abs b, abs_nonneg a, abs_nonneg b, ha, hb]
  have h6 : (6 : ℝ) * (a ^ 2 + b ^ 2) ≤ 3 / 32 := by unfold δ₁ at hab; linarith
  unfold p0; dsimp only [finK]; linarith

/-- The unique tangent vector `w = ∂_b v(a, b; m)` solving `T(k) w = 0, w 0 = 0, w m = 1`. -/
noncomputable def finWb (a b : ℝ) (m : ℕ) : Fin (m + 1) → ℝ :=
  if h : 1 ≤ m ∧ |a| ≤ δ₁ ∧ |b| ≤ δ₁ then
    have hk := finMin_k_props h.1 h.2.1 h.2.2
    Classical.choose (triApply_solve_exists_unique h.1 hk.1 hk.2.1 (fun _ => 0) 0 1)
  else fun _ => 0

lemma finWb_spec {a b : ℝ} {m : ℕ} (hm : 1 ≤ m) (ha : |a| ≤ δ₁) (hb : |b| ≤ δ₁) :
    finWb a b m 0 = 0 ∧ finWb a b m (Fin.last m) = 1 ∧
    (∀ j : Fin (m + 1), 0 < j.val → j.val < m → triApply (finK (finMin a b m)) (finWb a b m) j = 0) := by
  unfold finWb; rw [dite_eq_left ⟨hm, ha, hb⟩]
  exact (Classical.choose_spec (triApply_solve_exists_unique hm
    (finMin_k_props hm ha hb).1 (finMin_k_props hm ha hb).2.1 (fun _ => 0) 0 1)).1

lemma finWb_bounds {a b : ℝ} {m : ℕ} (hm : 1 ≤ m) (ha : |a| ≤ δ₁) (hb : |b| ≤ δ₁) :
    (∀ j : Fin (m + 1), w0Sol m j.val ≤ finWb a b m j ∧ finWb a b m j ≤ 2 * qPow (m - j.val)) ∧
    |finWb a b m ⟨m - 1, by omega⟩ - w0Sol m (m - 1)| ≤
      16 * ∑ r : Fin m, (finK (finMin a b m) r - p0) * qPow (m - 1 - r.val) * (2 * qPow (m - r.val)) := by
  have hk := finMin_k_props hm ha hb
  have hw := finWb_spec hm ha hb
  exact tri_green_col_bounds hm hk.1 hk.2.1 hk.2.2 hw.1 hw.2.1 hw.2.2

/-- Lipschitz and derivative bounds on `finMin a b m` with respect to `b` on `[-δ₁, δ₁]`. -/
lemma finMin_lip_b {a b1 b2 : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (ha : |a| ≤ δ₁) (hb1 : |b1| ≤ δ₁) (hb2 : |b2| ≤ δ₁) :
    ∑ i : Fin m, ((finMin a b2 m i.castSucc - finMin a b1 m i.castSucc) ^ 2 +
      (finMin a b2 m i.succ - finMin a b1 m i.succ) ^ 2) ≤ 25 * (b2 - b1) ^ 2 ∧
    ∑ j : Fin (m + 1), (finMin a b2 m j - finMin a b1 m j) ^ 2 ≤ 26 * (b2 - b1) ^ 2 := by
  set v1 := finMin a b1 m
  set v2 := finMin a b2 m
  set h := b2 - b1
  have hv1 := (finMin_spec hm ha hb1).1
  have hv2 := (finMin_spec hm ha hb2).1
  let d : Fin (m + 1) → ℝ := fun j => v2 j - v1 j - if j = Fin.last m then h else 0
  have hd0 : d 0 = 0 := by
    have hne : (0 : Fin (m + 1)) ≠ Fin.last m := fun hc => by have := congrArg Fin.val hc; simp at this; omega
    dsimp only [d, v1, v2]; rw [ite_eq_right hne, hv2.1, hv1.1]; ring
  have hdm : d (Fin.last m) = 0 := by
    dsimp only [d, v1, v2, h]; rw [ite_eq_left rfl, hv2.2.1, hv1.2.1]; ring
  have hsum_eq : ∑ j : Fin (m + 1),
      (if hj : 0 < j.val ∧ j.val < m then
        d j * (2 * v2 j - (3 / 8) * (gFun (v2 ⟨j.val - 1, by omega⟩ + v2 j) +
          gFun (v2 j + v2 ⟨j.val + 1, by omega⟩)) -
         (2 * v1 j - (3 / 8) * (gFun (v1 ⟨j.val - 1, by omega⟩ + v1 j) +
          gFun (v1 j + v1 ⟨j.val + 1, by omega⟩))))
       else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hj
    · have h1 := finMin_EL hm ha hb1 j hj.1 hj.2
      have h2 := finMin_EL hm ha hb2 j hj.1 hj.2
      change d j * (_ - _) = 0
      rw [show 2 * v2 j - _ = 0 from h2, show 2 * v1 j - _ = 0 from h1, sub_self, mul_zero]
    · rfl
  have hcoerc_eq : ∑ i : Fin m,
      ((dL1 (v2 i.castSucc) (v2 i.succ) - dL1 (v1 i.castSucc) (v1 i.succ)) * d i.castSucc +
       (dL2 (v2 i.castSucc) (v2 i.succ) - dL2 (v1 i.castSucc) (v1 i.succ)) * d i.succ) = 0 := by
    have hlin1 := finF_linear_sum_eq v1 d hd0 hdm
    have hlin2 := finF_linear_sum_eq v2 d hd0 hdm
    have hsub : ∑ i : Fin m,
        ((dL1 (v2 i.castSucc) (v2 i.succ) - dL1 (v1 i.castSucc) (v1 i.succ)) * d i.castSucc +
         (dL2 (v2 i.castSucc) (v2 i.succ) - dL2 (v1 i.castSucc) (v1 i.succ)) * d i.succ) =
        ∑ i : Fin m, (dL1 (v2 i.castSucc) (v2 i.succ) * d i.castSucc + dL2 (v2 i.castSucc) (v2 i.succ) * d i.succ) -
        ∑ i : Fin m, (dL1 (v1 i.castSucc) (v1 i.succ) * d i.castSucc + dL2 (v1 i.castSucc) (v1 i.succ) * d i.succ) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsub, hlin2, hlin1, ← Finset.sum_sub_distrib, ← hsum_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · ring
    · ring
  have hd_mono : ∀ i : Fin m,
      (1 / 5 : ℝ) * ((v2 i.castSucc - v1 i.castSucc) ^ 2 + (v2 i.succ - v1 i.succ) ^ 2) ≤
        (dL1 (v2 i.castSucc) (v2 i.succ) - dL1 (v1 i.castSucc) (v1 i.succ)) * (v2 i.castSucc - v1 i.castSucc) +
        (dL2 (v2 i.castSucc) (v2 i.succ) - dL2 (v1 i.castSucc) (v1 i.succ)) * (v2 i.succ - v1 i.succ) := by
    intro i
    have h1 := (edgeL_strong_convex (hv1.2.2 i.castSucc) (hv1.2.2 i.succ) (hv2.2.2 i.castSucc) (hv2.2.2 i.succ)).1
    have h2 := (edgeL_strong_convex (hv2.2.2 i.castSucc) (hv2.2.2 i.succ) (hv1.2.2 i.castSucc) (hv1.2.2 i.succ)).1
    linarith
  set S2 := ∑ i : Fin m, ((v2 i.castSucc - v1 i.castSucc) ^ 2 + (v2 i.succ - v1 i.succ) ^ 2)
  have hS2_bd : (1 / 5 : ℝ) * S2 ≤ (dL2 (v2 (⟨m - 1, by omega⟩ : Fin m).castSucc) (v2 (⟨m - 1, by omega⟩ : Fin m).succ) -
      dL2 (v1 (⟨m - 1, by omega⟩ : Fin m).castSucc) (v1 (⟨m - 1, by omega⟩ : Fin m).succ)) * h := by
    have hsplit : ∑ i : Fin m,
        ((dL1 (v2 i.castSucc) (v2 i.succ) - dL1 (v1 i.castSucc) (v1 i.succ)) * (v2 i.castSucc - v1 i.castSucc) +
         (dL2 (v2 i.castSucc) (v2 i.succ) - dL2 (v1 i.castSucc) (v1 i.succ)) * (v2 i.succ - v1 i.succ)) =
        (dL2 (v2 (⟨m - 1, by omega⟩ : Fin m).castSucc) (v2 (⟨m - 1, by omega⟩ : Fin m).succ) -
         dL2 (v1 (⟨m - 1, by omega⟩ : Fin m).castSucc) (v1 (⟨m - 1, by omega⟩ : Fin m).succ)) * h := by
      have hdiff : ∑ i : Fin m,
          ((dL1 (v2 i.castSucc) (v2 i.succ) - dL1 (v1 i.castSucc) (v1 i.succ)) * (v2 i.castSucc - v1 i.castSucc) +
           (dL2 (v2 i.castSucc) (v2 i.succ) - dL2 (v1 i.castSucc) (v1 i.succ)) * (v2 i.succ - v1 i.succ)) -
          ∑ i : Fin m,
          ((dL1 (v2 i.castSucc) (v2 i.succ) - dL1 (v1 i.castSucc) (v1 i.succ)) * d i.castSucc +
           (dL2 (v2 i.castSucc) (v2 i.succ) - dL2 (v1 i.castSucc) (v1 i.succ)) * d i.succ) =
          ∑ i : Fin m,
          ((dL1 (v2 i.castSucc) (v2 i.succ) - dL1 (v1 i.castSucc) (v1 i.succ)) * (if i.castSucc = Fin.last m then h else 0) +
           (dL2 (v2 i.castSucc) (v2 i.succ) - dL2 (v1 i.castSucc) (v1 i.succ)) * (if i.succ = Fin.last m then h else 0)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by dsimp [d]; ring
      rw [hcoerc_eq, sub_zero] at hdiff
      rw [hdiff, Finset.sum_eq_single ⟨m - 1, by omega⟩]
      · have h1 : (⟨m - 1, by omega⟩ : Fin m).castSucc ≠ Fin.last m := fun hc => by
          have := congrArg Fin.val hc; simp only [Fin.val_castSucc, Fin.val_last] at this; omega
        have h2 : (⟨m - 1, by omega⟩ : Fin m).succ = Fin.last m := Fin.ext (by dsimp; omega)
        rw [ite_eq_right h1, ite_eq_left h2, mul_zero, zero_add]
      · intro i _ hi
        have h1 : i.castSucc ≠ Fin.last m := fun hc => by
          have := congrArg Fin.val hc; simp only [Fin.val_castSucc, Fin.val_last] at this; omega
        have h2 : i.succ ≠ Fin.last m := fun hc => hi (Fin.ext (by
          have := congrArg Fin.val hc; simp only [Fin.val_succ, Fin.val_last] at this; dsimp; omega))
        rw [ite_eq_right h1, ite_eq_right h2, mul_zero, mul_zero, add_zero]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    rw [← hsplit, Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hd_mono i
  have hS2_le : S2 ≤ 25 * h ^ 2 := by
    set il : Fin m := ⟨m - 1, by omega⟩
    have hs1 : |v1 il.castSucc + v1 il.succ| ≤ 1 / 8 :=
      (abs_add_le _ _).trans (by unfold δ₁ at *; linarith [hv1.2.2 il.castSucc, hv1.2.2 il.succ])
    have hs2 : |v2 il.castSucc + v2 il.succ| ≤ 1 / 8 :=
      (abs_add_le _ _).trans (by unfold δ₁ at *; linarith [hv2.2.2 il.castSucc, hv2.2.2 il.succ])
    have hg := (gFun_diff_bounds hs2 hs1).1
    have hsucc_eq : v2 il.succ - v1 il.succ = h := by
      have : il.succ = Fin.last m := Fin.ext (by dsimp [il]; omega)
      rw [this]; dsimp only [v2, v1, h]; rw [hv2.2.1, hv1.2.1]
    have hbd : |dL2 (v2 il.castSucc) (v2 il.succ) - dL2 (v1 il.castSucc) (v1 il.succ)| ≤
        (2 / 5 : ℝ) * |v2 il.castSucc - v1 il.castSucc| + (7 / 5) * |h| := by
      unfold dL2
      have heq : (v2 il.succ - (3 / 8) * gFun (v2 il.castSucc + v2 il.succ)) -
          (v1 il.succ - (3 / 8) * gFun (v1 il.castSucc + v1 il.succ)) =
          (v2 il.succ - v1 il.succ) - (3 / 8) * (gFun (v2 il.castSucc + v2 il.succ) - gFun (v1 il.castSucc + v1 il.succ)) := by ring
      rw [heq, hsucc_eq]
      have htri1 := abs_sub h ((3 / 8) * (gFun (v2 il.castSucc + v2 il.succ) - gFun (v1 il.castSucc + v1 il.succ)))
      rw [abs_mul, show |(3 / 8 : ℝ)| = 3 / 8 by norm_num] at htri1
      have htri2 : |(v2 il.castSucc + v2 il.succ) - (v1 il.castSucc + v1 il.succ)| ≤
          |v2 il.castSucc - v1 il.castSucc| + |h| := by
        rw [show (v2 il.castSucc + v2 il.succ) - (v1 il.castSucc + v1 il.succ) =
          (v2 il.castSucc - v1 il.castSucc) + (v2 il.succ - v1 il.succ) by ring, hsucc_eq]
        exact abs_add_le _ _
      linarith
    have hc_le : (v2 il.castSucc - v1 il.castSucc) ^ 2 ≤ S2 :=
      calc (v2 il.castSucc - v1 il.castSucc) ^ 2
          ≤ (v2 il.castSucc - v1 il.castSucc) ^ 2 + (v2 il.succ - v1 il.succ) ^ 2 := by linarith [sq_nonneg (v2 il.succ - v1 il.succ)]
        _ ≤ S2 := Finset.single_le_sum (f := fun i : Fin m => (v2 i.castSucc - v1 i.castSucc) ^ 2 + (v2 i.succ - v1 i.succ) ^ 2)
            (fun i _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ il)
    have hprod : (dL2 (v2 il.castSucc) (v2 il.succ) - dL2 (v1 il.castSucc) (v1 il.succ)) * h ≤
        ((2 / 5) * |v2 il.castSucc - v1 il.castSucc| + (7 / 5) * |h|) * |h| :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hbd (abs_nonneg h))
    have h1 : (2 / 5 : ℝ) * |v2 il.castSucc - v1 il.castSucc| * |h| ≤
        (1 / 10) * (v2 il.castSucc - v1 il.castSucc) ^ 2 + (2 / 5) * h ^ 2 := by
      nlinarith only [sq_nonneg (|v2 il.castSucc - v1 il.castSucc| - 2 * |h|), sq_abs (v2 il.castSucc - v1 il.castSucc), sq_abs h]
    nlinarith only [hS2_bd, hprod, h1, hc_le, sq_abs h]
  refine ⟨hS2_le, ?_⟩
  have hsum_v : ∑ j : Fin (m + 1), (v2 j - v1 j) ^ 2 ≤ h ^ 2 + S2 := by
    have ha : ∑ j : Fin (m + 1), (if j.val < m then (v2 j - v1 j) ^ 2 else 0) =
        ∑ i : Fin m, (v2 i.castSucc - v1 i.castSucc) ^ 2 := by
      rw [← Finset.sum_filter]
      exact (Finset.sum_bij (fun i _ => i.castSucc) (fun i _ => by simp [i.isLt])
        (fun _ _ _ _ hc => Fin.ext (by simpa using congrArg Fin.val hc))
        (fun j hj => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                        exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)).symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last m))]
    dsimp only [v2, v1, h]; rw [hv2.2.1, hv1.2.1]
    refine add_le_add le_rfl ?_
    calc ∑ j ∈ Finset.univ.erase (Fin.last m), (v2 j - v1 j) ^ 2
        = ∑ j ∈ Finset.univ.erase (Fin.last m), (if j.val < m then (v2 j - v1 j) ^ 2 else 0) :=
          Finset.sum_congr rfl fun j hj => by
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
            rw [ite_eq_left (by have : j.val ≠ m := fun hc => hj (Fin.ext hc); omega)]
      _ ≤ ∑ j : Fin (m + 1), (if j.val < m then (v2 j - v1 j) ^ 2 else 0) :=
          Finset.sum_le_univ_sum_of_nonneg fun j => by split_ifs; exact sq_nonneg _; norm_num
      _ ≤ S2 := by rw [ha]; dsimp [S2]; rw [Finset.sum_add_distrib]
                   linarith [Finset.sum_nonneg (s := Finset.univ) (f := fun i : Fin m => (v2 i.succ - v1 i.succ) ^ 2) (fun _ _ => sq_nonneg _)]
  linarith

lemma finMin_hasDerivAt_b {a b : ℝ} {m : ℕ} (hm : 1 ≤ m) (ha : |a| ≤ δ₁) (hb : |b| < δ₁)
    (j : Fin (m + 1)) :
    HasDerivWithinAt (fun y => finMin a y m j) (finWb a b m j) (Set.Icc (-δ₁) δ₁) b := by
  have hb_le : |b| ≤ δ₁ := hb.le
  set v := finMin a b m
  set w := finWb a b m
  set k := finK v
  have hk := finMin_k_props hm ha hb_le
  have hw := finWb_spec hm ha hb_le
  have hmain : ∀ y ∈ Set.Icc (-δ₁) δ₁,
      ∑ t : Fin (m + 1), (finMin a y m t - v t - (y - b) * w t) ^ 2 ≤ 9025 * (y - b) ^ 4 := by
    intro y hy
    have hy_le : |y| ≤ δ₁ := abs_le.mpr hy
    set vy := finMin a y m
    set h := y - b
    let r : Fin (m + 1) → ℝ := fun t => vy t - v t - h * w t
    have hr0 : r 0 = 0 := by
      dsimp only [r, vy, v, w]
      rw [(finMin_spec hm ha hy_le).1.1, (finMin_spec hm ha hb_le).1.1, hw.1]; ring
    have hrm : r (Fin.last m) = 0 := by
      dsimp only [r, vy, v, w, h]
      rw [(finMin_spec hm ha hy_le).1.2.1, (finMin_spec hm ha hb_le).1.2.1, hw.2.1]; ring
    have hTr : ∀ t : Fin (m + 1), ∀ (ht0 : 0 < t.val) (htm : t.val < m),
        |triApply k r t| ≤ (3 / 16) * (((vy ⟨t.val - 1, by omega⟩ - v ⟨t.val - 1, by omega⟩) +
          (vy t - v t)) ^ 2 + ((vy t - v t) + (vy ⟨t.val + 1, by omega⟩ - v ⟨t.val + 1, by omega⟩)) ^ 2) := by
      intro t ht0 htm
      have hEL1 := finMin_EL hm ha hb_le t ht0 htm
      have hEL2 := finMin_EL hm ha hy_le t ht0 htm
      have hTw := hw.2.2 t ht0 htm
      unfold triApply at hTw ⊢; rw [dite_eq_left ⟨ht0, htm⟩] at hTw ⊢
      have heq : 2 * r t - k ⟨t.val - 1, by omega⟩ * (r ⟨t.val - 1, by omega⟩ + r t) -
          k ⟨t.val, htm⟩ * (r t + r ⟨t.val + 1, by omega⟩) =
          (3 / 8) * (gFun (vy ⟨t.val - 1, by omega⟩ + vy t) - gFun (v ⟨t.val - 1, by omega⟩ + v t) -
            (8 / 3) * k ⟨t.val - 1, by omega⟩ * ((vy ⟨t.val - 1, by omega⟩ - v ⟨t.val - 1, by omega⟩) + (vy t - v t))) +
          (3 / 8) * (gFun (vy t + vy ⟨t.val + 1, by omega⟩) - gFun (v t + v ⟨t.val + 1, by omega⟩) -
            (8 / 3) * k ⟨t.val, htm⟩ * ((vy t - v t) + (vy ⟨t.val + 1, by omega⟩ - v ⟨t.val + 1, by omega⟩))) := by
        dsimp only [r, k, finK, vy, v, w]
        dsimp only [finK] at hTw
        rw [show (⟨t.val - 1, by omega⟩ : Fin m).castSucc = ⟨t.val - 1, by omega⟩ from Fin.ext rfl,
            show (⟨t.val - 1, by omega⟩ : Fin m).succ = t from Fin.ext (by dsimp; omega),
            show (⟨t.val, htm⟩ : Fin m).castSucc = t from Fin.ext rfl,
            show (⟨t.val, htm⟩ : Fin m).succ = ⟨t.val + 1, by omega⟩ from Fin.ext rfl] at hTw ⊢
        linear_combination hEL2 - hEL1 - h * hTw
      rw [heq]
      have hvy_bd := (finMin_spec hm ha hy_le).1.2.2
      have hv_bd := (finMin_spec hm ha hb_le).1.2.2
      have hg1 := (gFun_diff_bounds
        ((abs_add_le (vy ⟨t.val - 1, by omega⟩) (vy t)).trans
          (by unfold δ₁ at *; linarith [hvy_bd ⟨t.val - 1, by omega⟩, hvy_bd t]))
        ((abs_add_le (v ⟨t.val - 1, by omega⟩) (v t)).trans
          (by unfold δ₁ at *; linarith [hv_bd ⟨t.val - 1, by omega⟩, hv_bd t]))).2
      have hg2 := (gFun_diff_bounds
        ((abs_add_le (vy t) (vy ⟨t.val + 1, by omega⟩)).trans
          (by unfold δ₁ at *; linarith [hvy_bd t, hvy_bd ⟨t.val + 1, by omega⟩]))
        ((abs_add_le (v t) (v ⟨t.val + 1, by omega⟩)).trans
          (by unfold δ₁ at *; linarith [hv_bd t, hv_bd ⟨t.val + 1, by omega⟩]))).2
      have ht1 : (vy ⟨t.val - 1, by omega⟩ + vy t) - (v ⟨t.val - 1, by omega⟩ + v t) =
          (vy ⟨t.val - 1, by omega⟩ - v ⟨t.val - 1, by omega⟩) + (vy t - v t) := by ring
      have ht2 : (vy t + vy ⟨t.val + 1, by omega⟩) - (v t + v ⟨t.val + 1, by omega⟩) =
          (vy t - v t) + (vy ⟨t.val + 1, by omega⟩ - v ⟨t.val + 1, by omega⟩) := by ring
      rw [ht1] at hg1; rw [ht2] at hg2
      have htri := abs_add_le
        ((3 / 8) * (gFun (vy ⟨t.val - 1, by omega⟩ + vy t) - gFun (v ⟨t.val - 1, by omega⟩ + v t) -
          (8 / 3) * k ⟨t.val - 1, by omega⟩ * ((vy ⟨t.val - 1, by omega⟩ - v ⟨t.val - 1, by omega⟩) + (vy t - v t))))
        ((3 / 8) * (gFun (vy t + vy ⟨t.val + 1, by omega⟩) - gFun (v t + v ⟨t.val + 1, by omega⟩) -
          (8 / 3) * k ⟨t.val, htm⟩ * ((vy t - v t) + (vy ⟨t.val + 1, by omega⟩ - v ⟨t.val + 1, by omega⟩))))
      rw [abs_mul, abs_mul, show |(3 / 8 : ℝ)| = 3 / 8 by norm_num] at htri
      dsimp only [k, finK] at htri ⊢
      rw [show (⟨t.val - 1, by omega⟩ : Fin m).castSucc = ⟨t.val - 1, by omega⟩ from Fin.ext rfl,
          show (⟨t.val - 1, by omega⟩ : Fin m).succ = t from Fin.ext (by dsimp; omega),
          show (⟨t.val, htm⟩ : Fin m).castSucc = t from Fin.ext rfl,
          show (⟨t.val, htm⟩ : Fin m).succ = ⟨t.val + 1, by omega⟩ from Fin.ext rfl] at htri ⊢
      linarith
    have hcoerc := (triApply_coercive hk.1 hk.2.1 hr0 hrm).2
    have hlip := (finMin_lip_b hm ha hb_le hy_le).1
    have hsum_err : ∑ t : Fin (m + 1), |triApply k r t| ≤ 19 * h ^ 2 := by
      have h1 : ∑ t : Fin (m + 1), |triApply k r t| ≤
          ∑ t : Fin (m + 1),
            ((if h1 : 0 < t.val then (3 / 8 : ℝ) * ((vy ⟨t.val - 1, by omega⟩ - v ⟨t.val - 1, by omega⟩) ^ 2 + (vy t - v t) ^ 2) else 0) +
             (if h2 : t.val < m then (3 / 8 : ℝ) * ((vy t - v t) ^ 2 + (vy ⟨t.val + 1, by omega⟩ - v ⟨t.val + 1, by omega⟩) ^ 2) else 0)) := by
        refine Finset.sum_le_sum fun t _ => ?_
        by_cases hcond : 0 < t.val ∧ t.val < m
        · rw [dite_eq_left hcond.1, dite_eq_left hcond.2]
          have := hTr t hcond.1 hcond.2
          nlinarith only [this, sq_nonneg ((vy ⟨t.val - 1, by omega⟩ - v ⟨t.val - 1, by omega⟩) - (vy t - v t)),
            sq_nonneg ((vy t - v t) - (vy ⟨t.val + 1, by omega⟩ - v ⟨t.val + 1, by omega⟩))]
        · unfold triApply; rw [dite_eq_right hcond, abs_zero]
          exact add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)
      rw [Finset.sum_add_distrib] at h1
      have ha' : ∑ t : Fin (m + 1), (if h1 : 0 < t.val then (3 / 8 : ℝ) * ((vy ⟨t.val - 1, by omega⟩ - v ⟨t.val - 1, by omega⟩) ^ 2 + (vy t - v t) ^ 2) else 0) =
          (3 / 8 : ℝ) * ∑ i : Fin m, ((vy i.castSucc - v i.castSucc) ^ 2 + (vy i.succ - v i.succ) ^ 2) := by
        rw [Fin.sum_univ_succ, Finset.mul_sum]; simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add,
          Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]; rfl
      have hb' : ∑ t : Fin (m + 1), (if h2 : t.val < m then (3 / 8 : ℝ) * ((vy t - v t) ^ 2 + (vy ⟨t.val + 1, by omega⟩ - v ⟨t.val + 1, by omega⟩) ^ 2) else 0) =
          (3 / 8 : ℝ) * ∑ i : Fin m, ((vy i.castSucc - v i.castSucc) ^ 2 + (vy i.succ - v i.succ) ^ 2) := by
        rw [Fin.sum_univ_castSucc, Finset.mul_sum]; simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero,
          Fin.val_castSucc, Fin.isLt, ↓reduceDIte]; rfl
      rw [ha', hb'] at h1; dsimp only [vy, v, h] at h1 ⊢
      nlinarith only [h1, hlip, sq_nonneg (y - b)]
    have hquad_bd : ∑ t : Fin (m + 1), r t * triApply k r t ≤
        (1 / 10 : ℝ) * ∑ t : Fin (m + 1), r t ^ 2 + (5 / 2 : ℝ) * ∑ t : Fin (m + 1), |triApply k r t| ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun t _ => by
        nlinarith only [sq_nonneg (|r t| - 5 * |triApply k r t|),
          le_abs_self (r t * triApply k r t), abs_mul (r t) (triApply k r t),
          sq_abs (r t), sq_abs (triApply k r t)]
    have hsum_sq_le : ∑ t : Fin (m + 1), |triApply k r t| ^ 2 ≤ (∑ t : Fin (m + 1), |triApply k r t|) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => abs_nonneg _)
    have hsum_sq_bd : ∑ t : Fin (m + 1), |triApply k r t| ^ 2 ≤ 361 * h ^ 4 := by
      have := pow_le_pow_left₀ (Finset.sum_nonneg fun t _ => abs_nonneg _) hsum_err 2
      nlinarith only [hsum_sq_le, this]
    dsimp only [k, r, vy, v, h] at hcoerc hquad_bd hsum_sq_bd ⊢
    linarith
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hmem_nhds : ∀ᶠ y in nhdsWithin b (Set.Icc (-δ₁) δ₁ \ {b}), |y - b| < ε / 95 := by
    refine Metric.tendsto_nhds.mp (tendsto_id.mono_left nhdsWithin_le_nhds) (ε / 95) (by linarith) |>.mono fun y hy => ?_
    simpa [Real.dist_eq] using hy
  filter_upwards [self_mem_nhdsWithin, hmem_nhds] with y hy hdist
  rw [Real.dist_eq, slope_def_field]
  have hne : y - b ≠ 0 := sub_ne_zero.mpr hy.2
  have hj_sq : (finMin a y m j - v j - (y - b) * w j) ^ 2 ≤ 9025 * (y - b) ^ 4 := by
    calc _ ≤ ∑ t : Fin (m + 1), (finMin a y m t - v t - (y - b) * w t) ^ 2 :=
          Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      _ ≤ 9025 * (y - b) ^ 4 := hmain y hy.1
  have hdiv : ((finMin a y m j - v j) / (y - b) - w j) ^ 2 ≤ 9025 * (y - b) ^ 2 := by
    have heq : ((finMin a y m j - v j) / (y - b) - w j) ^ 2 =
        (finMin a y m j - v j - (y - b) * w j) ^ 2 / (y - b) ^ 2 := by
      field_simp [hne]
    rw [heq, div_le_iff₀ (sq_pos_of_ne_zero hne)]; nlinarith only [hj_sq]
  have hab : |(finMin a y m j - v j) / (y - b) - w j| ≤ 95 * |y - b| := by
    nlinarith only [hdiv, sq_abs ((finMin a y m j - v j) / (y - b) - w j), sq_abs (y - b),
      abs_nonneg ((finMin a y m j - v j) / (y - b) - w j), abs_nonneg (y - b)]
  linarith

lemma finMin_hasDerivAt_b_interior {a b : ℝ} {m : ℕ} (hm : 1 ≤ m) (ha : |a| ≤ δ₁) (hb : |b| < δ₁)
    (j : Fin (m + 1)) : HasDerivAt (fun y => finMin a y m j) (finWb a b m j) b :=
  (finMin_hasDerivAt_b hm ha hb j).hasDerivAt (Icc_mem_nhds (by linarith [(abs_lt.mp hb).1]) (by linarith [(abs_lt.mp hb).2]))

lemma finMin_hasDerivAt_a_interior {a b : ℝ} {m : ℕ} (hm : 1 ≤ m) (ha : |a| < δ₁) (hb : |b| ≤ δ₁)
    (j : Fin (m + 1)) : HasDerivAt (fun x => finMin x b m j) (finWb b a m j.rev) a := by
  have heq : (fun x => finMin x b m j) =ᶠ[nhds a] (fun x => finMin b x m j.rev) := by
    filter_upwards [Icc_mem_nhds (a := -δ₁) (b := δ₁) (abs_lt.mp ha).1 (abs_lt.mp ha).2] with x hx
    have := congrFun (finMin_rev hm hb (abs_le.mpr hx)) j
    simpa [Fin.rev_rev] using this
  exact (finMin_hasDerivAt_b_interior hm hb ha j.rev).congr_of_eventuallyEq heq

/-- Uniform exponential decay `(U9)` of `finMin a b m` on `[-δ₁, δ₁]^2`. -/
lemma finMin_decay {a b : ℝ} {m : ℕ} (hm : 1 ≤ m) (ha : |a| ≤ δ₁) (hb : |b| ≤ δ₁)
    (j : Fin (m + 1)) :
    |finMin a b m j| ≤ 2 * (|a| * qPow j.val + |b| * qPow (m - j.val)) := by
  have hcont_b : ∀ (j' : Fin (m + 1)) (x : ℝ), |x| ≤ δ₁ →
      ContinuousOn (fun y => finMin x y m j') (Set.Icc (-δ₁) δ₁) := by
    intro j' x hx y hy
    refine Metric.continuousWithinAt_iff.mpr fun ε hε => ⟨ε / 6, by linarith, fun z hz hdz => ?_⟩
    rw [Real.dist_eq] at hdz ⊢
    have hsq := (finMin_lip_b hm hx (abs_le.mpr hy) (abs_le.mpr hz)).2
    have hj : (finMin x z m j' - finMin x y m j') ^ 2 ≤ 26 * (z - y) ^ 2 :=
      (Finset.single_le_sum (f := fun j => (finMin x z m j - finMin x y m j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j')).trans hsq
    nlinarith only [hj, hdz, sq_abs (finMin x z m j' - finMin x y m j'), sq_abs (z - y),
      abs_nonneg (finMin x z m j' - finMin x y m j'), abs_nonneg (z - y)]
  have hdiff_b : ∀ (j' : Fin (m + 1)) (x y1 y2 : ℝ), |x| ≤ δ₁ → |y1| ≤ δ₁ → |y2| ≤ δ₁ →
      |finMin x y2 m j' - finMin x y1 m j'| ≤ 2 * qPow (m - j'.val) * |y2 - y1| := by
    intro j' x y1 y2 hx hy1 hy2
    have haux : ∀ u v : ℝ, -δ₁ ≤ u → u ≤ v → v ≤ δ₁ →
        |finMin x v m j' - finMin x u m j'| ≤ 2 * qPow (m - j'.val) * (v - u) := by
      intro u v hu huv hv
      have hU : finMin x v m j' - finMin x u m j' ≤ 2 * qPow (m - j'.val) * (v - u) := by
        let φU : ℝ → ℝ := fun y => 2 * qPow (m - j'.val) * y - finMin x y m j'
        have hφU_d : ∀ y : ℝ, |y| < δ₁ →
            HasDerivAt φU (2 * qPow (m - j'.val) - finWb x y m j') y := fun y hy' =>
          (((hasDerivAt_id y).const_mul (2 * qPow (m - j'.val))).sub
            (finMin_hasDerivAt_b_interior hm hx hy' j')).congr_deriv (by simp only [mul_one])
        have hmono := monotoneOn_of_deriv_nonneg (f := φU) (convex_Icc u v)
          (fun y hy => ((continuousAt_const.mul continuousAt_id).continuousWithinAt).sub
            ((hcont_b j' x hx y ⟨by linarith [hy.1], by linarith [hy.2]⟩).mono (Set.Icc_subset_Icc hu hv)))
          (fun y hy => by
            rw [interior_Icc] at hy
            exact (hφU_d y (abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)).differentiableAt.differentiableWithinAt)
          (fun y hy => by
            rw [interior_Icc] at hy
            have hy' : |y| < δ₁ := abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
            rw [(hφU_d y hy').deriv]
            linarith [(finWb_bounds hm hx hy'.le).1 j' |>.2])
          (Set.left_mem_Icc.mpr huv) (Set.right_mem_Icc.mpr huv) huv
        dsimp only [φU] at hmono; linarith
      have hL : 0 ≤ finMin x v m j' - finMin x u m j' := by
        have hmono := monotoneOn_of_deriv_nonneg (convex_Icc u v)
          ((hcont_b j' x hx).mono (Set.Icc_subset_Icc hu hv))
          (fun y hy => by
            rw [interior_Icc] at hy
            exact (finMin_hasDerivAt_b_interior hm hx (abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩) j').differentiableAt.differentiableWithinAt)
          (fun y hy => by
            rw [interior_Icc] at hy
            have hy' : |y| < δ₁ := abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
            rw [(finMin_hasDerivAt_b_interior hm hx hy' j').deriv]
            linarith [(w0Sol_bounds hm (by omega : j'.val ≤ m)).1, (finWb_bounds hm hx hy'.le).1 j' |>.1])
          (Set.left_mem_Icc.mpr huv) (Set.right_mem_Icc.mpr huv) huv
        linarith
      rw [abs_of_nonneg hL]; exact hU
    rcases le_or_gt y1 y2 with h | h
    · have := haux y1 y2 (abs_le.mp hy1).1 h (abs_le.mp hy2).2
      rwa [abs_of_nonneg (sub_nonneg.mpr h)]
    · have := haux y2 y1 (abs_le.mp hy2).1 h.le (abs_le.mp hy1).2
      rw [abs_sub_comm]; rwa [abs_of_nonpos (sub_nonpos.mpr h.le), neg_sub]
  have hzero : ∀ j' : Fin (m + 1), finMin 0 0 m j' = 0 := fun j' => by
    have h0 := finMin_eq_of_min hm (by simp [δ₁_pos.le]) (by simp [δ₁_pos.le])
      (w := fun _ => 0) ⟨rfl, rfl, fun _ => by simp [δ₁_pos.le]⟩
      (fun w hw => by
        unfold finF
        have : ∑ _ : Fin m, edgeL (0 : ℝ) 0 = 0 := Finset.sum_eq_zero fun _ _ => by simp [edgeL, rr_zero]
        rw [this]
        exact Finset.sum_nonneg fun (i : Fin m) _ =>
          le_trans (by positivity) (edgeL_bounds (hw.2.2 i.castSucc) (hw.2.2 i.succ)).1)
    exact congrFun h0.symm j'
  have h1 := hdiff_b j a 0 b ha (by simp [δ₁_pos.le]) hb
  have h2 := hdiff_b j.rev 0 0 a (by simp [δ₁_pos.le]) (by simp [δ₁_pos.le]) ha
  rw [sub_zero] at h1 h2
  have hrev1 : finMin a 0 m j = finMin 0 a m j.rev :=
    congrFun (finMin_rev hm (by rw [abs_zero]; exact δ₁_pos.le) ha) j
  have h2' : |finMin a 0 m j| ≤ 2 * qPow j.val * |a| := by
    rw [hrev1]; rw [hzero j.rev, sub_zero, show m - j.rev.val = j.val by simp [Fin.val_rev]; omega] at h2
    exact h2
  calc |finMin a b m j|
      = |(finMin a b m j - finMin a 0 m j) + finMin a 0 m j| := by ring_nf
    _ ≤ |finMin a b m j - finMin a 0 m j| + |finMin a 0 m j| := abs_add_le _ _
    _ ≤ 2 * qPow (m - j.val) * |b| + 2 * qPow j.val * |a| := add_le_add h1 h2'
    _ = 2 * (|a| * qPow j.val + |b| * qPow (m - j.val)) := by ring

/-! ### Derivatives of `finE`, exact mixed-difference lower bound, and `(U13)` -/

lemma finE_hasDerivAt_b {a b : ℝ} {m : ℕ} (hm : 1 ≤ m) (ha : |a| ≤ δ₁) (hb : |b| < δ₁) :
    HasDerivAt (fun y => finE a y m)
      (dL2 (finMin a b m ⟨m - 1, by omega⟩) b) b := by
  have hb_le : |b| ≤ δ₁ := hb.le
  set v := finMin a b m
  have hv := (finMin_spec hm ha hb_le).1
  have hEL : ∀ j : Fin (m + 1), ∀ (hj0 : 0 < j.val) (hjm : j.val < m),
      2 * v j - (3 / 8) * (gFun (v ⟨j.val - 1, by omega⟩ + v j) +
        gFun (v j + v ⟨j.val + 1, by omega⟩)) = 0 :=
    fun j hj0 hjm => finMin_EL hm ha hb_le j hj0 hjm
  have hbd_fn : ∀ y ∈ Set.Icc (-δ₁) δ₁,
      |finE a y m - finE a b m - dL2 (v ⟨m - 1, by omega⟩) b * (y - b)| ≤ 100 * (y - b) ^ 2 := by
    intro y hy
    have hy_le : |y| ≤ δ₁ := abs_le.mpr hy
    set vy := finMin a y m
    have hvy := (finMin_spec hm ha hy_le).1
    have hlin_sum : ∀ (u w : Fin (m + 1) → ℝ), u 0 = a → w 0 = a → u (Fin.last m) = b → w (Fin.last m) = y →
        (∀ j : Fin (m + 1), ∀ (hj0 : 0 < j.val) (hjm : j.val < m),
          2 * u j - (3 / 8) * (gFun (u ⟨j.val - 1, by omega⟩ + u j) +
            gFun (u j + u ⟨j.val + 1, by omega⟩)) = 0) →
        ∑ i : Fin m, (dL1 (u i.castSucc) (u i.succ) * (w i.castSucc - u i.castSucc) +
          dL2 (u i.castSucc) (u i.succ) * (w i.succ - u i.succ)) =
        dL2 (u ⟨m - 1, by omega⟩) b * (y - b) := by
      intro u w hu0 hw0 hum hwm hELu
      let d0 : Fin (m + 1) → ℝ := fun j => w j - u j - if j = Fin.last m then y - b else 0
      have hd0_0 : d0 0 = 0 := by
        have hne : (0 : Fin (m + 1)) ≠ Fin.last m := fun hc => by have := congrArg Fin.val hc; simp at this; omega
        simp [d0, hne, hu0, hw0]
      have hd0_m : d0 (Fin.last m) = 0 := by simp [d0, hum, hwm]
      have hz := finF_linear_sum_eq u d0 hd0_0 hd0_m
      have hz0 : ∑ i : Fin m, (dL1 (u i.castSucc) (u i.succ) * d0 i.castSucc +
          dL2 (u i.castSucc) (u i.succ) * d0 i.succ) = 0 := by
        rw [hz]; refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs with hj; rw [hELu j hj.1 hj.2, zero_mul]; rfl
      have hdiff : ∑ i : Fin m, (dL1 (u i.castSucc) (u i.succ) * (w i.castSucc - u i.castSucc) +
          dL2 (u i.castSucc) (u i.succ) * (w i.succ - u i.succ)) -
          ∑ i : Fin m, (dL1 (u i.castSucc) (u i.succ) * d0 i.castSucc +
            dL2 (u i.castSucc) (u i.succ) * d0 i.succ) =
          ∑ i : Fin m, (dL1 (u i.castSucc) (u i.succ) * (if i.castSucc = Fin.last m then y - b else 0) +
            dL2 (u i.castSucc) (u i.succ) * (if i.succ = Fin.last m then y - b else 0)) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by dsimp [d0]; ring
      rw [hz0, sub_zero] at hdiff
      rw [hdiff, Finset.sum_eq_single ⟨m - 1, by omega⟩]
      · have h1 : (⟨m - 1, by omega⟩ : Fin m).castSucc ≠ Fin.last m := fun hc => by
          have := congrArg Fin.val hc; simp only [Fin.val_castSucc, Fin.val_last] at this; omega
        have h2 : (⟨m - 1, by omega⟩ : Fin m).succ = Fin.last m := Fin.ext (by dsimp; omega)
        rw [ite_eq_right h1, ite_eq_left h2, h2, hum, mul_zero, zero_add]; rfl
      · intro i _ hi
        have h1 : i.castSucc ≠ Fin.last m := fun hc => by
          have := congrArg Fin.val hc; simp only [Fin.val_castSucc, Fin.val_last] at this; omega
        have h2 : i.succ ≠ Fin.last m := fun hc => hi (Fin.ext (by
          have := congrArg Fin.val hc; simp only [Fin.val_succ, Fin.val_last] at this; dsimp; omega))
        rw [ite_eq_right h1, ite_eq_right h2, mul_zero, mul_zero, add_zero]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    -- Upper bound: trial vector `v` with last entry changed to `y`!
    let tv : Fin (m + 1) → ℝ := Function.update v (Fin.last m) y
    have htv_mem : tv ∈ finAdm δ₁ a y m := ⟨by
      dsimp [tv]; rw [Function.update_of_ne (fun hc => by have := congrArg Fin.val hc; simp at this; omega)]; exact hv.1,
      by simp [tv], fun i => by
        by_cases hi : i = Fin.last m
        · subst hi; simp [tv, hy_le]
        · simp only [tv, Function.update_of_ne hi]; exact hv.2.2 i⟩
    have hup_sc := (finF_strong_convex hv.2.2 htv_mem.2.2).2
    rw [hlin_sum v tv hv.1 htv_mem.1 hv.2.1 htv_mem.2.1 hEL] at hup_sc
    have hup_sq : ∑ i : Fin m, ((tv i.castSucc - v i.castSucc) ^ 2 + (tv i.succ - v i.succ) ^ 2) = (y - b) ^ 2 := by
      rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
      · have h1 : (⟨m - 1, by omega⟩ : Fin m).castSucc ≠ Fin.last m := fun hc => by
          have := congrArg Fin.val hc; simp only [Fin.val_castSucc, Fin.val_last] at this; omega
        have h2 : (⟨m - 1, by omega⟩ : Fin m).succ = Fin.last m := Fin.ext (by dsimp; omega)
        dsimp only [tv]; rw [Function.update_of_ne h1, h2, Function.update_self]; dsimp only [v]; rw [hv.2.1]; ring
      · intro i _ hi
        have h1 : i.castSucc ≠ Fin.last m := fun hc => by
          have := congrArg Fin.val hc; simp only [Fin.val_castSucc, Fin.val_last] at this; omega
        have h2 : i.succ ≠ Fin.last m := fun hc => hi (Fin.ext (by
          have := congrArg Fin.val hc; simp only [Fin.val_succ, Fin.val_last] at this; dsimp; omega))
        dsimp only [tv]; rw [Function.update_of_ne h1, Function.update_of_ne h2]; ring
      · intro hc; exact absurd (Finset.mem_univ _) hc
    have hup : finE a y m - finE a b m - dL2 (v ⟨m - 1, by omega⟩) b * (y - b) ≤ 100 * (y - b) ^ 2 := by
      have hm1 : finE a y m ≤ finF m tv := (finMin_spec hm ha hy_le).2 htv_mem
      change finE a y m - finF m v - _ ≤ _
      nlinarith only [hm1, hup_sc, hup_sq, sq_nonneg (y - b)]
    -- Lower bound: strong convexity between `v` and `vy`!
    have hlo_sc := (finF_strong_convex hv.2.2 hvy.2.2).1
    rw [hlin_sum v vy hv.1 hvy.1 hv.2.1 hvy.2.1 hEL] at hlo_sc
    have hlo : -(100 * (y - b) ^ 2) ≤ finE a y m - finE a b m - dL2 (v ⟨m - 1, by omega⟩) b * (y - b) := by
      have hnn : 0 ≤ ∑ i : Fin m, ((vy i.castSucc - v i.castSucc) ^ 2 + (vy i.succ - v i.succ) ^ 2) :=
        Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
      change -(100 * (y - b) ^ 2) ≤ finF m vy - finF m v - _
      nlinarith only [hlo_sc, hnn, sq_nonneg (y - b)]
    exact abs_le.mpr ⟨hlo, hup⟩
  rw [hasDerivAt_iff_tendsto_slope]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h1 : ∀ᶠ y in nhdsWithin b ({b}ᶜ), y ∈ Set.Icc (-δ₁) δ₁ :=
    nhdsWithin_le_nhds (Icc_mem_nhds (by linarith [(abs_lt.mp hb).1]) (by linarith [(abs_lt.mp hb).2]))
  have h2 : ∀ᶠ y in nhdsWithin b ({b}ᶜ), |y - b| < ε / 100 :=
    Metric.tendsto_nhds.mp (tendsto_id.mono_left nhdsWithin_le_nhds) (ε / 100) (by linarith) |>.mono fun y hy => by
      simpa [Real.dist_eq] using hy
  filter_upwards [self_mem_nhdsWithin, h1, h2] with y hy hI hdist
  rw [Real.dist_eq, slope_def_field]
  have hne : y - b ≠ 0 := sub_ne_zero.mpr hy
  have hbd := hbd_fn y hI
  have hrew : |(finE a y m - finE a b m) / (y - b) - dL2 (v ⟨m - 1, by omega⟩) b| =
      |finE a y m - finE a b m - dL2 (v ⟨m - 1, by omega⟩) b * (y - b)| / |y - b| := by
    rw [← abs_div]; congr 1; field_simp [hne]
  rw [hrew, div_lt_iff₀ (abs_pos.mpr hne)]
  nlinarith only [hbd, hdist, sq_abs (y - b), abs_pos.mpr hne]

lemma finE_hasDerivAt_a {a b : ℝ} {m : ℕ} (hm : 1 ≤ m) (ha : |a| < δ₁) (hb : |b| ≤ δ₁) :
    HasDerivAt (fun x => finE x b m)
      (dL1 a (finMin a b m ⟨1, by omega⟩)) a := by
  have heq : (fun x => finE x b m) =ᶠ[nhds a] (fun x => finE b x m) := by
    filter_upwards [Icc_mem_nhds (a := -δ₁) (b := δ₁) (abs_lt.mp ha).1 (abs_lt.mp ha).2] with x hx
    exact (finE_rev hm (abs_le.mpr hx) hb).symm
  have hd := (finE_hasDerivAt_b hm hb ha).congr_of_eventuallyEq heq
  have hrev := congrFun (finMin_rev hm ha.le hb) ⟨m - 1, by omega⟩
  have hval : finMin b a m ⟨m - 1, by omega⟩ = finMin a b m ⟨1, by omega⟩ := by
    rw [hrev]; congr 1; ext; simp [Fin.val_rev]; omega
  rw [hval] at hd
  convert hd using 1; unfold dL1 dL2; rw [add_comm]

/-- Exact mixed-difference lower bound for `a * b ≤ 0`:
    `|a * b| / (3^m - 3^{-m}) ≤ E_m(a, b) - E_m(a, 0) - E_m(0, b)`. -/
lemma finE_mixed_lb {a b : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (ha : |a| ≤ δ₁) (hb : |b| ≤ δ₁) (hsgn : a * b ≤ 0) :
    |a * b| / ((3 : ℝ) ^ (m : ℤ) - (3 : ℝ) ^ (-(m : ℤ))) ≤
      finE a b m - finE a 0 m - finE 0 b m := by
  set D := (3 : ℝ) ^ (m : ℤ) - (3 : ℝ) ^ (-(m : ℤ))
  have hD_pos : 0 < D := by
    linarith [one_lt_zpow₀ (by norm_num : (1 : ℝ) < 3) (show (0 : ℤ) < m by omega),
      zpow_lt_one_of_neg₀ (by norm_num : (1 : ℝ) < 3) (show -(m : ℤ) < 0 by omega)]
  have hcont_b : ∀ x : ℝ, |x| ≤ δ₁ → ContinuousOn (fun y => finE x y m) (Set.Icc (-δ₁) δ₁) := by
    intro x hx y hy
    refine Metric.continuousWithinAt_iff.mpr fun ε hε => ⟨ε / 200, by linarith, fun z hz hdz => ?_⟩
    rw [Real.dist_eq] at hdz ⊢
    -- Directly bound `finE x z m - finE x y m` via single-entry update trial vector!
    have hbd : ∀ p q : ℝ, |p| ≤ δ₁ → |q| ≤ δ₁ →
        finE x q m - finE x p m ≤ 2 * |q - p| := by
      intro p q hp hq
      set vp := finMin x p m
      have hvp := (finMin_spec hm hx hp).1
      let tv := Function.update vp (Fin.last m) q
      have htv : tv ∈ finAdm δ₁ x q m := ⟨by
        dsimp [tv]; rw [Function.update_of_ne (fun hc => by have := congrArg Fin.val hc; simp at this; omega)]; exact hvp.1,
        by simp [tv], fun i => by
          by_cases hi : i = Fin.last m
          · subst hi; simp [tv, hq]
          · simp only [tv, Function.update_of_ne hi]; exact hvp.2.2 i⟩
      have hle : finE x q m ≤ finF m tv := (finMin_spec hm hx hq).2 htv
      have hdiff : finF m tv - finF m vp =
          edgeL (vp ⟨m - 1, by omega⟩) q - edgeL (vp ⟨m - 1, by omega⟩) p := by
        unfold finF; rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ⟨m - 1, by omega⟩]
        · have h1 : (⟨m - 1, by omega⟩ : Fin m).castSucc ≠ Fin.last m := fun hc => by
            have := congrArg Fin.val hc; simp only [Fin.val_castSucc, Fin.val_last] at this; omega
          have h2 : (⟨m - 1, by omega⟩ : Fin m).succ = Fin.last m := Fin.ext (by dsimp; omega)
          dsimp only [tv]; rw [Function.update_of_ne h1, h2, Function.update_self]
          rw [show (⟨m - 1, by omega⟩ : Fin m).castSucc = ⟨m - 1, by omega⟩ from Fin.ext rfl]
          dsimp only [vp]; rw [hvp.2.1]
        · intro i _ hi
          have h1 : i.castSucc ≠ Fin.last m := fun hc => by
            have := congrArg Fin.val hc; simp only [Fin.val_castSucc, Fin.val_last] at this; omega
          have h2 : i.succ ≠ Fin.last m := fun hc => hi (Fin.ext (by
            have := congrArg Fin.val hc; simp only [Fin.val_succ, Fin.val_last] at this; dsimp; omega))
          dsimp only [tv]; rw [Function.update_of_ne h1, Function.update_of_ne h2, sub_self]
        · intro hc; exact absurd (Finset.mem_univ _) hc
      have hsc := (edgeL_strong_convex (hvp.2.2 ⟨m - 1, by omega⟩) hp (hvp.2.2 ⟨m - 1, by omega⟩) hq).2
      have hd2_bd : |dL2 (vp ⟨m - 1, by omega⟩) p| ≤ 1 := by
        unfold dL2
        have hg := (gFun_diff_bounds
          ((abs_add_le (vp ⟨m - 1, by omega⟩) p).trans (by unfold δ₁ at *; linarith [hvp.2.2 ⟨m - 1, by omega⟩, hp]))
          (by simp : |(0 : ℝ)| ≤ 1 / 8)).1
        rw [show gFun 0 = 0 by simp [gFun, rr_zero], sub_zero, sub_zero] at hg
        have htri := abs_sub p ((3 / 8) * gFun (vp ⟨m - 1, by omega⟩ + p))
        rw [abs_mul, show |(3 / 8 : ℝ)| = 3 / 8 by norm_num] at htri
        unfold δ₁ at hp hvp; linarith [hvp.2.2 ⟨m - 1, by omega⟩,
          abs_add_le (vp ⟨m - 1, by omega⟩) p]
      have hqp : |q - p| ≤ 1 := by unfold δ₁ at hp hq; rw [abs_le]; constructor <;> linarith [abs_le.mp hp, abs_le.mp hq]
      change finE x q m - finF m vp ≤ _
      nlinarith only [hle, hdiff, hsc, hd2_bd, hqp, le_abs_self (dL2 (vp ⟨m - 1, by omega⟩) p * (q - p)),
        abs_mul (dL2 (vp ⟨m - 1, by omega⟩) p) (q - p), sq_abs (q - p), abs_nonneg (q - p)]
    have h1 := hbd y z (abs_le.mpr hy) (abs_le.mpr hz)
    have h2 := hbd z y (abs_le.mpr hz) (abs_le.mpr hy)
    rw [abs_sub_comm] at h2
    rw [abs_lt]; constructor <;> linarith
  have hcont_a : ∀ y : ℝ, |y| ≤ δ₁ → ContinuousOn (fun x => finE x y m) (Set.Icc (-δ₁) δ₁) := by
    intro y hy
    refine (hcont_b y hy).congr fun x hx => (finE_rev hm (abs_le.mpr hx) hy).symm
  -- `d_{ab} E_m = -k_1 * w_a(1) ≤ -1 / D`!
  have hd12 : ∀ x y : ℝ, |x| ≤ δ₁ → |y| < δ₁ →
      HasDerivAt (fun t => dL1 x (finMin x t m ⟨1, by omega⟩))
        (-kFun (x + finMin x y m ⟨1, by omega⟩) * finWb x y m ⟨1, by omega⟩) y := by
    intro x y hx hy
    have hv := (finMin_spec hm hx hy.le).1.2.2 ⟨1, by omega⟩
    have hab : |x + finMin x y m ⟨1, by omega⟩| < 1 :=
      (abs_add_le _ _).trans_lt (by unfold δ₁ at *; linarith)
    have h1 := (hasDerivAt_three_eighths_gFun hab).comp y
      ((hasDerivAt_const y x).add (finMin_hasDerivAt_b_interior hm hx hy ⟨1, by omega⟩))
    have h2 : HasDerivAt (fun t => x - 3 / 8 * gFun (x + finMin x t m ⟨1, by omega⟩))
        (-kFun (x + finMin x y m ⟨1, by omega⟩) * finWb x y m ⟨1, by omega⟩) y :=
      (((hasDerivAt_const y x).sub h1).congr_deriv (by ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun t => by simp [Function.comp_def, Pi.sub_apply, Pi.add_apply])
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [dL1])
  have hd12_ub : ∀ x y : ℝ, |x| ≤ δ₁ → |y| < δ₁ →
      -kFun (x + finMin x y m ⟨1, by omega⟩) * finWb x y m ⟨1, by omega⟩ ≤ -(1 / D) := by
    intro x y hx hy
    have hk_lo := (finMin_k_props hm hx hy.le).1 ⟨0, by omega⟩
    have h0_eq : finMin x y m (⟨0, by omega⟩ : Fin m).castSucc = x := (finMin_spec hm hx hy.le).1.1
    have h1_eq : (⟨0, by omega⟩ : Fin m).succ = ⟨1, by omega⟩ := Fin.ext rfl
    change 3 / 8 ≤ kFun (finMin x y m _ + finMin x y m _) at hk_lo
    rw [h0_eq, h1_eq] at hk_lo
    have hw_lb := (finWb_bounds hm hx hy.le).1 ⟨1, by omega⟩ |>.1
    have hw0_eq : w0Sol m 1 = (8 / 3 : ℝ) / D := by
      unfold w0Sol; norm_num
      have hden_eq : (3 : ℝ) ^ m - ((3 : ℝ) ^ m)⁻¹ = D := by
        dsimp only [D]; rw [zpow_neg, zpow_natCast]
      rw [hden_eq]
    rw [hw0_eq] at hw_lb
    have hmul : (3 / 8 : ℝ) * ((8 / 3 : ℝ) / D) ≤ kFun (x + finMin x y m ⟨1, by omega⟩) * finWb x y m ⟨1, by omega⟩ :=
      mul_le_mul hk_lo hw_lb (by positivity) (by linarith)
    have heq : (3 / 8 : ℝ) * ((8 / 3 : ℝ) / D) = 1 / D := by ring
    linarith
  -- Integrate in `y` first, then in `x` (WLOG `a ≥ 0 ≥ b` by `finE_neg`).
  have hpos_case : ∀ x y : ℝ, 0 ≤ x → x ≤ δ₁ → -δ₁ ≤ y → y ≤ 0 →
      x * (-y) / D ≤ finE x y m - finE x 0 m - finE 0 y m := by
    intro x y hx0 hx1 hy0 hy1
    have hx_abs : |x| ≤ δ₁ := by rw [abs_of_nonneg hx0]; exact hx1
    have hy_abs : |y| ≤ δ₁ := by rw [abs_of_nonpos hy1]; linarith
    have hφ_cont : ∀ t : ℝ, |t| ≤ δ₁ → ContinuousOn (fun s => dL1 t (finMin t s m ⟨1, by omega⟩)) (Set.Icc (-δ₁) δ₁) := by
      intro t ht s hs
      have hs_abs : |s| ≤ δ₁ := abs_le.mpr hs
      refine Metric.continuousWithinAt_iff.mpr fun ε hε => ⟨ε / 3, by linarith, fun z hz hdz => ?_⟩
      rw [Real.dist_eq] at hdz ⊢
      have hlip := (finMin_lip_b hm ht hs_abs (abs_le.mpr hz)).2
      have h1_sq : (finMin t z m ⟨1, by omega⟩ - finMin t s m ⟨1, by omega⟩) ^ 2 ≤ 26 * (z - s) ^ 2 :=
        (Finset.single_le_sum (f := fun j => (finMin t z m j - finMin t s m j) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ (⟨1, by omega⟩ : Fin (m + 1)))).trans hlip
      have h1_abs : |finMin t z m ⟨1, by omega⟩ - finMin t s m ⟨1, by omega⟩| ≤ 6 * |z - s| := by
        nlinarith only [h1_sq, sq_abs (finMin t z m ⟨1, by omega⟩ - finMin t s m ⟨1, by omega⟩),
          sq_abs (z - s), abs_nonneg (finMin t z m ⟨1, by omega⟩ - finMin t s m ⟨1, by omega⟩), abs_nonneg (z - s)]
      have hvs := (finMin_spec hm ht hs_abs).1.2.2 ⟨1, by omega⟩
      have hvz := (finMin_spec hm ht (abs_le.mpr hz)).1.2.2 ⟨1, by omega⟩
      have hg := (gFun_diff_bounds
        ((abs_add_le t (finMin t z m ⟨1, by omega⟩)).trans (by unfold δ₁ at *; linarith))
        ((abs_add_le t (finMin t s m ⟨1, by omega⟩)).trans (by unfold δ₁ at *; linarith))).1
      unfold dL1
      rw [show (t - (3 / 8) * gFun (t + finMin t z m ⟨1, by omega⟩)) -
          (t - (3 / 8) * gFun (t + finMin t s m ⟨1, by omega⟩)) =
          -(3 / 8) * (gFun (t + finMin t z m ⟨1, by omega⟩) - gFun (t + finMin t s m ⟨1, by omega⟩)) by ring,
        abs_mul, show |-(3 / 8 : ℝ)| = 3 / 8 by norm_num]
      rw [show (t + finMin t z m ⟨1, by omega⟩) - (t + finMin t s m ⟨1, by omega⟩) =
        finMin t z m ⟨1, by omega⟩ - finMin t s m ⟨1, by omega⟩ by ring] at hg
      linarith
    have hstep_y : ∀ t : ℝ, 0 ≤ t → t ≤ x →
        (-y) / D ≤ dL1 t (finMin t y m ⟨1, by omega⟩) - dL1 t (finMin t 0 m ⟨1, by omega⟩) := by
      intro t ht0 htx
      have ht_abs : |t| ≤ δ₁ := by rw [abs_of_nonneg ht0]; linarith
      let ψ : ℝ → ℝ := fun s => -dL1 t (finMin t s m ⟨1, by omega⟩) - s / D
      have hψ_d : ∀ s : ℝ, |s| < δ₁ →
          HasDerivAt ψ (kFun (t + finMin t s m ⟨1, by omega⟩) * finWb t s m ⟨1, by omega⟩ - 1 / D) s := fun s hs' =>
        ((hd12 t s ht_abs hs').neg.sub ((hasDerivAt_id s).div_const D)).congr_deriv (by ring)
      have hmono := monotoneOn_of_deriv_nonneg (f := ψ) (convex_Icc y 0)
        (fun s hs => (((hφ_cont t ht_abs s ⟨by linarith [hs.1], by linarith [hs.2]⟩).mono
          (Set.Icc_subset_Icc hy0 (by linarith [δ₁_pos]))).neg).sub
          ((continuousAt_id.div_const D).continuousWithinAt))
        (fun s hs => by
          rw [interior_Icc] at hs
          exact (hψ_d s (abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2, δ₁_pos]⟩)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [interior_Icc] at hs
          have hs' : |s| < δ₁ := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2, δ₁_pos]⟩
          rw [(hψ_d s hs').deriv]
          linarith [hd12_ub t s ht_abs hs'])
        (Set.left_mem_Icc.mpr hy1) (Set.right_mem_Icc.mpr hy1) hy1
      dsimp only [ψ] at hmono; rw [zero_div, sub_zero] at hmono
      have : -y / D = -(y / D) := by ring
      linarith
    let G : ℝ → ℝ := fun t => finE t y m - finE t 0 m - finE 0 y m - t * (-y) / D
    have hG_d : ∀ t : ℝ, |t| < δ₁ →
        HasDerivAt G (dL1 t (finMin t y m ⟨1, by omega⟩) - dL1 t (finMin t 0 m ⟨1, by omega⟩) - (-y) / D) t := fun t ht' =>
      ((((finE_hasDerivAt_a hm ht' hy_abs).sub (finE_hasDerivAt_a hm ht' (by simp [δ₁_pos.le]))).sub_const (finE 0 y m)).sub
        (((hasDerivAt_id t).mul_const (-y)).div_const D)).congr_deriv (by ring)
    have hG_mono := monotoneOn_of_deriv_nonneg (f := G) (convex_Icc 0 x)
      (fun t ht => ((((hcont_a y hy_abs t ⟨by linarith [ht.1, δ₁_pos], by linarith [ht.2]⟩).mono
          (Set.Icc_subset_Icc (by linarith [δ₁_pos]) hx1)).sub
        ((hcont_a 0 (by simp [δ₁_pos.le]) t ⟨by linarith [ht.1, δ₁_pos], by linarith [ht.2]⟩).mono
          (Set.Icc_subset_Icc (by linarith [δ₁_pos]) hx1))).sub continuousWithinAt_const).sub
        (((continuousAt_id.mul_const (-y)).div_const D).continuousWithinAt))
      (fun t ht => by
        rw [interior_Icc] at ht
        exact (hG_d t (abs_lt.mpr ⟨by linarith [ht.1, δ₁_pos], by linarith [ht.2]⟩)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        have ht' : |t| < δ₁ := abs_lt.mpr ⟨by linarith [ht.1, δ₁_pos], by linarith [ht.2]⟩
        rw [(hG_d t ht').deriv]
        linarith [hstep_y t ht.1.le ht.2.le])
      (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
    have hE00 : finE 0 0 m = 0 := by
      have h0 := finMin_eq_of_min hm (by simp [δ₁_pos.le]) (by simp [δ₁_pos.le])
        (w := fun _ => 0) ⟨rfl, rfl, fun _ => by simp [δ₁_pos.le]⟩
        (fun w hw => by
          unfold finF
          rw [show ∑ i : Fin m, edgeL (0 : ℝ) 0 = 0 from Finset.sum_eq_zero fun _ _ => by simp [edgeL, rr_zero]]
          exact Finset.sum_nonneg fun i _ => le_trans (by positivity) (edgeL_bounds (hw.2.2 _) (hw.2.2 _)).1)
      unfold finE; rw [← h0]; exact Finset.sum_eq_zero fun _ _ => by simp [edgeL, rr_zero]
    dsimp [G] at hG_mono; rw [hE00, sub_zero, zero_mul, zero_div, sub_self, sub_zero] at hG_mono; linarith
  rcases le_or_gt 0 a with ha0 | han
  · rcases eq_or_lt_of_le ha0 with rfl | hap
    · have hE00 : finE 0 0 m = 0 := by
        have h0 := finMin_eq_of_min hm (by simp [δ₁_pos.le]) (by simp [δ₁_pos.le])
          (w := fun _ => 0) ⟨rfl, rfl, fun _ => by simp [δ₁_pos.le]⟩
          (fun w hw => by unfold finF; rw [show ∑ _ : Fin m, edgeL (0 : ℝ) 0 = 0 from Finset.sum_eq_zero fun _ _ => by simp [edgeL, rr_zero]]
                          exact Finset.sum_nonneg fun (i : Fin m) _ => le_trans (by positivity) (edgeL_bounds (hw.2.2 i.castSucc) (hw.2.2 i.succ)).1)
        unfold finE; rw [← h0]; exact Finset.sum_eq_zero fun _ _ => by simp [edgeL, rr_zero]
      simp [hE00]
    · have hb0 : b ≤ 0 := by nlinarith only [hap, hsgn]
      have hab : |a * b| = a * (-b) := by rw [abs_of_nonpos hsgn]; ring
      rw [hab]; exact hpos_case a b ha0 (by rwa [abs_of_nonneg ha0] at ha) (abs_le.mp hb).1 hb0
  · have hb0 : 0 ≤ b := by nlinarith only [han, hsgn]
    have hab : |a * b| = (-a) * b := by rw [abs_of_nonpos hsgn]; ring
    have he1 := finE_neg hm ha hb
    have he2 := finE_neg hm ha (by simp [δ₁_pos.le] : |(0 : ℝ)| ≤ δ₁)
    have he3 := finE_neg hm (by simp [δ₁_pos.le] : |(0 : ℝ)| ≤ δ₁) hb
    rw [neg_zero] at he2 he3
    rw [hab, ← he1, ← he2, ← he3]
    have h := hpos_case (-a) (-b) (by linarith) (by rwa [abs_of_neg han] at ha)
      (by linarith [(abs_le.mp hb).2]) (by linarith)
    rw [show -a * - -b = -a * b by ring] at h
    exact h

/-- `(U13)`: integrated second-order Taylor estimate on `finE a c n` near `z`:
    `|E_n(a, c) - E_n(a, z) - ∂_2 E_n(a, z) * (c - z) - (1/4) * (c - z)^2|
     ≤ 1500 * (n * qPow (2*n) + max |c| |z|^2) * (c - z)^2`. -/
lemma finE_d2_taylor {a z c : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (ha : |a| ≤ δ₁) (hz : |z| ≤ δ₁ / 2) (hc : |c| ≤ δ₁ / 2) :
    |finE a c n - finE a z n - dL2 (finMin a z n ⟨n - 1, by omega⟩) z * (c - z) - (1 / 4 : ℝ) * (c - z) ^ 2| ≤
      1500 * ((n : ℝ) * qPow (2 * n) + max |c| |z| ^ 2) * (c - z) ^ 2 := by
  have hq_pos : ∀ k : ℕ, 0 < qPow k := fun k => zpow_pos (by norm_num) _
  have hd22 : ∀ y : ℝ, |y| ≤ δ₁ / 2 →
      HasDerivAt (fun t => dL2 (finMin a t n ⟨n - 1, by omega⟩) t)
        (1 - kFun (finMin a y n ⟨n - 1, by omega⟩ + y) * (finWb a y n ⟨n - 1, by omega⟩ + 1)) y := by
    intro y hy
    have hy' : |y| < δ₁ := by linarith [δ₁_pos]
    have hv := (finMin_spec hn ha hy'.le).1.2.2 ⟨n - 1, by omega⟩
    have hab : |finMin a y n ⟨n - 1, by omega⟩ + y| < 1 :=
      (abs_add_le _ _).trans_lt (by unfold δ₁ at *; linarith)
    have hsum_d : HasDerivAt (fun t => finMin a t n ⟨n - 1, by omega⟩ + t)
        (finWb a y n ⟨n - 1, by omega⟩ + 1) y :=
      ((finMin_hasDerivAt_b_interior hn ha hy' ⟨n - 1, by omega⟩).add (hasDerivAt_id y)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => by simp [Pi.add_apply, id_eq])
    have h1 := HasDerivAt.comp (h₂ := fun s => (3 / 8 : ℝ) * gFun s)
      (h := fun t => finMin a t n ⟨n - 1, by omega⟩ + t) y
      (hasDerivAt_three_eighths_gFun hab) hsum_d
    have h2 : HasDerivAt (fun t => t - 3 / 8 * gFun (finMin a t n ⟨n - 1, by omega⟩ + t))
        (1 - kFun (finMin a y n ⟨n - 1, by omega⟩ + y) * (finWb a y n ⟨n - 1, by omega⟩ + 1)) y :=
      (((hasDerivAt_id y).sub h1).congr_deriv (by ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => by simp [Function.comp_def, Pi.sub_apply, id_eq])
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp [dL2])
  have hgeom_sum : ∑ r : Fin n, qPow (4 * (n - r.val)) ≤ 1 := by
    have hterm : ∀ r : Fin n, qPow (4 * (n - r.val)) ≤ (1 / 2 : ℝ) ^ (n - r.val) := by
      intro r
      have h1 : qPow (4 * (n - r.val)) ≤ qPow (n - r.val) := by
        unfold qPow; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2 : qPow (n - r.val) = (1 / 3 : ℝ) ^ (n - r.val) := by
        unfold qPow; rw [zpow_neg, zpow_natCast, one_div, inv_pow]
      have h3 : (1 / 3 : ℝ) ^ (n - r.val) ≤ (1 / 2 : ℝ) ^ (n - r.val) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      linarith
    have hsum_half : ∑ r : Fin n, (1 / 2 : ℝ) ^ (n - r.val) = 1 - (1 / 2 : ℝ) ^ n := by
      have hbij : ∑ r : Fin n, (1 / 2 : ℝ) ^ (n - r.val) = ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 1) :=
        Finset.sum_bij (fun r _ => n - 1 - r.val)
          (fun r _ => Finset.mem_range.mpr (by omega))
          (fun r1 _ r2 _ h => Fin.ext (by omega))
          (fun k hk => ⟨⟨n - 1 - k, by rw [Finset.mem_range] at hk; omega⟩, Finset.mem_univ _, by
            rw [Finset.mem_range] at hk; dsimp; omega⟩)
          (fun r _ => by congr 1; omega)
      rw [hbij]
      have hgs : ∀ k : ℕ, ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ (i + 1) = 1 - (1 / 2 : ℝ) ^ k := fun k => by
        induction k with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, ih]; ring
      exact hgs n
    exact (Finset.sum_le_sum fun r _ => hterm r).trans (by rw [hsum_half]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n])
  have hd22_err : ∀ y : ℝ, |y| ≤ δ₁ / 2 →
      |(1 - kFun (finMin a y n ⟨n - 1, by omega⟩ + y) * (finWb a y n ⟨n - 1, by omega⟩ + 1)) - 1 / 2| ≤
        3000 * ((n : ℝ) * qPow (2 * n) + y ^ 2) := by
    intro y hy
    have hy_le : |y| ≤ δ₁ := by linarith [δ₁_pos]
    set v := finMin a y n
    set w := finWb a y n
    set k := finK v
    have hvn := finMin_decay hn ha hy_le ⟨n - 1, by omega⟩
    have hvn_sq : (v ⟨n - 1, by omega⟩ + y) ^ 2 ≤ 72 * (qPow (2 * n) + y ^ 2) := by
      have hq1 : qPow (n - 1) = 3 * qPow n := by
        unfold qPow; rw [show -((n - 1 : ℕ) : ℤ) = -(n : ℤ) + 1 by omega, zpow_add₀ (by norm_num)]; norm_num; ring
      have hq2 : qPow (2 * n) = qPow n ^ 2 := by
        unfold qPow; rw [sq, ← zpow_add₀ (by norm_num)]; congr 1; omega
      have hqn1 : qPow 1 = 1 / 3 := by unfold qPow; norm_num
      dsimp only [v] at hvn ⊢
      rw [show n - (n - 1) = 1 by omega, hq1, hqn1] at hvn
      have hab : |finMin a y n ⟨n - 1, by omega⟩ + y| ≤ 6 * (qPow n + |y|) := by
        have htri := abs_add_le (finMin a y n ⟨n - 1, by omega⟩) y
        have ha1 : |a| ≤ 1 := by unfold δ₁ at ha; linarith
        nlinarith only [htri, hvn, ha1, hq_pos n, abs_nonneg y]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hab 2
      rw [sq_abs] at hsq
      have hsq_exp : (6 * (qPow n + |y|)) ^ 2 = 36 * (qPow n ^ 2 + 2 * qPow n * |y| + |y| ^ 2) := by ring
      nlinarith only [hsq, hsq_exp, hq2, sq_nonneg (qPow n - |y|), sq_abs y]
    have hkn := kFun_bounds ((abs_add_le (v ⟨n - 1, by omega⟩) y).trans
      (by have hvn' := (finMin_spec hn ha hy_le).1.2.2 ⟨n - 1, by omega⟩
          change |v ⟨n - 1, by omega⟩| ≤ δ₁ at hvn'
          unfold δ₁ at hvn' hy_le; linarith))
    have hk_err : |kFun (v ⟨n - 1, by omega⟩ + y) - 3 / 8| ≤ 44 * (qPow (2 * n) + y ^ 2) := by
      rw [abs_of_nonneg (by linarith [hkn.1])]; linarith [hkn.2.2, hvn_sq]
    have hw0_err : |w0Sol n (n - 1) - 1 / 3| ≤ 3 * qPow (2 * n) := by
      unfold w0Sol
      have hden_pos : 0 < (3 : ℝ) ^ (n : ℤ) - (3 : ℝ) ^ (-(n : ℤ)) := by
        linarith [one_lt_zpow₀ (by norm_num : (1 : ℝ) < 3) (show (0 : ℤ) < n by omega),
          zpow_lt_one_of_neg₀ (by norm_num : (1 : ℝ) < 3) (show -(n : ℤ) < 0 by omega)]
      have hden_lb : (8 / 9 : ℝ) * (3 : ℝ) ^ (n : ℤ) ≤ (3 : ℝ) ^ (n : ℤ) - (3 : ℝ) ^ (-(n : ℤ)) := by
        have h1 : (3 : ℝ) ^ (-(n : ℤ)) ≤ (1 / 9 : ℝ) * (3 : ℝ) ^ (n : ℤ) := by
          have : (3 : ℝ) ^ (-(n : ℤ)) * (3 : ℝ) ^ (2 : ℤ) ≤ (3 : ℝ) ^ (n : ℤ) := by
            rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)
          norm_num at this; rw [zpow_neg, zpow_natCast]; linarith
        linarith
      have hnum_eq : ((3 : ℝ) ^ ((n - 1 : ℕ) : ℤ) - (3 : ℝ) ^ (-((n - 1 : ℕ) : ℤ))) -
          (1 / 3 : ℝ) * ((3 : ℝ) ^ (n : ℤ) - (3 : ℝ) ^ (-(n : ℤ))) =
          -(8 / 3 : ℝ) * (3 : ℝ) ^ (-(n : ℤ)) := by
        have h1 : (3 : ℝ) ^ ((n - 1 : ℕ) : ℤ) = (3 : ℝ) ^ (n : ℤ) / 3 := by
          rw [show ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 by omega, zpow_sub₀ (by norm_num)]; norm_num
        have h2 : (3 : ℝ) ^ (-((n - 1 : ℕ) : ℤ)) = (3 : ℝ) ^ (-(n : ℤ)) * 3 := by
          rw [show -((n - 1 : ℕ) : ℤ) = -(n : ℤ) + 1 by omega, zpow_add₀ (by norm_num)]; norm_num
        rw [h1, h2]; ring
      have heq : (((3 : ℝ) ^ ((n - 1 : ℕ) : ℤ) - (3 : ℝ) ^ (-((n - 1 : ℕ) : ℤ))) /
          ((3 : ℝ) ^ (n : ℤ) - (3 : ℝ) ^ (-(n : ℤ)))) - 1 / 3 =
          -(8 / 3 : ℝ) * (3 : ℝ) ^ (-(n : ℤ)) / ((3 : ℝ) ^ (n : ℤ) - (3 : ℝ) ^ (-(n : ℤ))) := by
        field_simp [hden_pos.ne']; linarith [hnum_eq]
      rw [heq, abs_div, abs_of_pos hden_pos, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 3) _),
        show |-(8 / 3 : ℝ)| = 8 / 3 by norm_num, div_le_iff₀ hden_pos]
      have hq_eq : qPow (2 * n) * (3 : ℝ) ^ (n : ℤ) = (3 : ℝ) ^ (-(n : ℤ)) := by
        unfold qPow; rw [← zpow_add₀ (by norm_num)]; congr 1; omega
      nlinarith only [hden_lb, hq_eq, hq_pos (2 * n)]
    have hw_diff : |w ⟨n - 1, by omega⟩ - w0Sol n (n - 1)| ≤ 7680 * ((n : ℝ) * qPow (2 * n) + y ^ 2) := by
      have hwb := (finWb_bounds hn ha hy_le).2
      have hterm : ∀ r : Fin n,
          (k r - p0) * qPow (n - 1 - r.val) * (2 * qPow (n - r.val)) ≤
          480 * (qPow (2 * n) + y ^ 2 * qPow (4 * (n - r.val))) := by
        intro r
        have h1 := finMin_decay hn ha hy_le r.castSucc
        have h2 := finMin_decay hn ha hy_le r.succ
        simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
        have hqr : qPow (n - (r.val + 1)) = 3 * qPow (n - r.val) := by
          unfold qPow; rw [show -((n - (r.val + 1) : ℕ) : ℤ) = -((n - r.val : ℕ) : ℤ) + 1 by omega,
            zpow_add₀ (by norm_num)]; norm_num; ring
        have hqr2 : qPow (r.val + 1) = qPow r.val / 3 := by
          unfold qPow; rw [show -((r.val + 1 : ℕ) : ℤ) = -(r.val : ℤ) - 1 by omega,
            zpow_sub₀ (by norm_num)]; norm_num
        have hsum_abs : |v r.castSucc + v r.succ| ≤ 8 * (|a| * qPow r.val + |y| * qPow (n - r.val)) := by
          have := abs_add_le (v r.castSucc) (v r.succ)
          rw [hqr, hqr2] at h2; nlinarith only [this, h1, h2, hq_pos r.val, hq_pos (n - r.val), abs_nonneg a, abs_nonneg y]
        have hsum_sq : (v r.castSucc + v r.succ) ^ 2 ≤ 128 * (a ^ 2 * qPow (2 * r.val) + y ^ 2 * qPow (2 * (n - r.val))) := by
          have hsq := pow_le_pow_left₀ (abs_nonneg _) hsum_abs 2
          rw [sq_abs] at hsq
          have hqa : qPow r.val ^ 2 = qPow (2 * r.val) := by unfold qPow; rw [sq, ← zpow_add₀ (by norm_num)]; congr 1; omega
          have hqb : qPow (n - r.val) ^ 2 = qPow (2 * (n - r.val)) := by unfold qPow; rw [sq, ← zpow_add₀ (by norm_num)]; congr 1; omega
          nlinarith only [hsq, hqa, hqb, sq_nonneg (|a| * qPow r.val - |y| * qPow (n - r.val)), sq_abs a, sq_abs y]
        have hkr_ub : k r - p0 ≤ (3 / 5 : ℝ) * (v r.castSucc + v r.succ) ^ 2 := by
          have := (kFun_bounds ((abs_add_le (v r.castSucc) (v r.succ)).trans
            (by have h1' := (finMin_spec hn ha hy_le).1.2.2 r.castSucc
                have h2' := (finMin_spec hn ha hy_le).1.2.2 r.succ
                change |v r.castSucc| ≤ δ₁ at h1'; change |v r.succ| ≤ δ₁ at h2'
                unfold δ₁ at h1' h2'; linarith))).2.2
          unfold p0; exact this
        have hqp : qPow (n - 1 - r.val) * qPow (n - r.val) = 3 * qPow (2 * (n - r.val)) := by
          unfold qPow
          have h1' : (3 : ℝ) ^ (-((n - 1 - r.val : ℕ) : ℤ)) * (3 : ℝ) ^ (-((n - r.val : ℕ) : ℤ)) =
              (3 : ℝ) ^ ((1 : ℤ) + -((2 * (n - r.val) : ℕ) : ℤ)) := by
            rw [← zpow_add₀ (by norm_num)]; congr 1; omega
          rw [h1', zpow_add₀ (by norm_num), zpow_one]
        have hqp1 : qPow (2 * r.val) * qPow (2 * (n - r.val)) = qPow (2 * n) := by
          unfold qPow; rw [← zpow_add₀ (by norm_num)]; congr 1; omega
        have hqp2 : qPow (2 * (n - r.val)) * qPow (2 * (n - r.val)) = qPow (4 * (n - r.val)) := by
          unfold qPow; rw [← zpow_add₀ (by norm_num)]; congr 1; omega
        have ha1 : a ^ 2 ≤ 1 := by unfold δ₁ at ha; nlinarith only [sq_abs a, abs_nonneg a, ha]
        have hkr_ub2 : k r - p0 ≤ 80 * (qPow (2 * r.val) + y ^ 2 * qPow (2 * (n - r.val))) := by
          nlinarith only [hkr_ub, hsum_sq, ha1, hq_pos (2 * r.val), hq_pos (2 * (n - r.val)), sq_nonneg y]
        calc (k r - p0) * qPow (n - 1 - r.val) * (2 * qPow (n - r.val))
            = (k r - p0) * (2 * (qPow (n - 1 - r.val) * qPow (n - r.val))) := by ring
          _ = (k r - p0) * (6 * qPow (2 * (n - r.val))) := by rw [hqp]; ring
          _ ≤ 80 * (qPow (2 * r.val) + y ^ 2 * qPow (2 * (n - r.val))) * (6 * qPow (2 * (n - r.val))) :=
              mul_le_mul_of_nonneg_right hkr_ub2 (mul_nonneg (by norm_num) (hq_pos _).le)
          _ = 480 * (qPow (2 * r.val) * qPow (2 * (n - r.val)) +
                y ^ 2 * (qPow (2 * (n - r.val)) * qPow (2 * (n - r.val)))) := by ring
          _ = 480 * (qPow (2 * n) + y ^ 2 * qPow (4 * (n - r.val))) := by rw [hqp1, hqp2]
      have hsum_le : ∑ r : Fin n, (k r - p0) * qPow (n - 1 - r.val) * (2 * qPow (n - r.val)) ≤
          480 * ((n : ℝ) * qPow (2 * n) + y ^ 2) := by
        calc _ ≤ ∑ r : Fin n, 480 * (qPow (2 * n) + y ^ 2 * qPow (4 * (n - r.val))) :=
              Finset.sum_le_sum fun r _ => hterm r
          _ = 480 * ((n : ℝ) * qPow (2 * n) + y ^ 2 * ∑ r : Fin n, qPow (4 * (n - r.val))) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]; simp
          _ ≤ 480 * ((n : ℝ) * qPow (2 * n) + y ^ 2) := by nlinarith only [hgeom_sum, sq_nonneg y]
      linarith
    have hw_err : |w ⟨n - 1, by omega⟩ - 1 / 3| ≤ 7683 * ((n : ℝ) * qPow (2 * n) + y ^ 2) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have htri := abs_sub_le (w ⟨n - 1, by omega⟩) (w0Sol n (n - 1)) (1 / 3)
      nlinarith only [htri, hw_diff, hw0_err, hn1, hq_pos (2 * n)]
    have hw_ub : |w ⟨n - 1, by omega⟩ + 1| ≤ 2 := by
      have h1 := (finWb_bounds hn ha hy_le).1 ⟨n - 1, by omega⟩
      have h0 := (w0Sol_bounds hn (by omega : n - 1 ≤ n)).1
      have hq1 : qPow (n - (n - 1)) = 1 / 3 := by
        rw [show n - (n - 1) = 1 by omega]; unfold qPow; norm_num
      rw [hq1] at h1; rw [abs_le]; constructor <;> linarith
    have hid : (1 - kFun (v ⟨n - 1, by omega⟩ + y) * (w ⟨n - 1, by omega⟩ + 1)) - 1 / 2 =
        -(kFun (v ⟨n - 1, by omega⟩ + y) - 3 / 8) * (w ⟨n - 1, by omega⟩ + 1) -
        (3 / 8 : ℝ) * (w ⟨n - 1, by omega⟩ - 1 / 3) := by ring
    rw [hid]
    have htri := abs_sub (-(kFun (v ⟨n - 1, by omega⟩ + y) - 3 / 8) * (w ⟨n - 1, by omega⟩ + 1))
      ((3 / 8 : ℝ) * (w ⟨n - 1, by omega⟩ - 1 / 3))
    rw [abs_mul, abs_neg, abs_mul, show |(3 / 8 : ℝ)| = 3 / 8 by norm_num] at htri
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hMy_nn : 0 ≤ (n : ℝ) * qPow (2 * n) + y ^ 2 := by
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg n) (hq_pos (2 * n)).le) (sq_nonneg y)
    have hp1 : |kFun (v ⟨n - 1, by omega⟩ + y) - 3 / 8| * |w ⟨n - 1, by omega⟩ + 1| ≤
        88 * ((n : ℝ) * qPow (2 * n) + y ^ 2) := by
      have hnonneg : 0 ≤ 44 * (qPow (2 * n) + y ^ 2) := by
        nlinarith only [hq_pos (2 * n), sq_nonneg y]
      have := mul_le_mul hk_err hw_ub (abs_nonneg _) hnonneg
      nlinarith only [this, hn1, hq_pos (2 * n)]
    linarith
  set M := (n : ℝ) * qPow (2 * n) + max |c| |z| ^ 2
  have hM_nn : 0 ≤ M := add_nonneg (mul_nonneg (Nat.cast_nonneg n) (hq_pos (2 * n)).le) (sq_nonneg _)
  let f : ℝ → ℝ := fun t => dL2 (finMin a t n ⟨n - 1, by omega⟩) t -
    dL2 (finMin a z n ⟨n - 1, by omega⟩) z - (1 / 2 : ℝ) * (t - z)
  let F : ℝ → ℝ := fun t => finE a t n - finE a z n -
    dL2 (finMin a z n ⟨n - 1, by omega⟩) z * (t - z) - (1 / 4 : ℝ) * (t - z) ^ 2
  have hFd : ∀ t : ℝ, |t| ≤ δ₁ / 2 → HasDerivAt F (f t) t := by
    intro t ht
    have ht' : |t| < δ₁ := by linarith [δ₁_pos]
    have h1 := (((finE_hasDerivAt_b hn ha ht').sub_const (finE a z n)).sub
      (((hasDerivAt_id t).sub_const z).const_mul (dL2 (finMin a z n ⟨n - 1, by omega⟩) z))).sub
      ((((hasDerivAt_id t).sub_const z).pow 2).const_mul ((1 / 4 : ℝ)))
    exact (h1.congr_deriv (by dsimp only [f]; simp only [id_eq]; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun s => by simp [F, Pi.sub_apply, Pi.pow_apply, id_eq])
  have hfd : ∀ t : ℝ, |t| ≤ δ₁ / 2 →
      HasDerivAt f (1 - kFun (finMin a t n ⟨n - 1, by omega⟩ + t) * (finWb a t n ⟨n - 1, by omega⟩ + 1) - 1 / 2) t := by
    intro t ht
    have h1 := ((hd22 t ht).sub_const (dL2 (finMin a z n ⟨n - 1, by omega⟩) z)).sub
      (((hasDerivAt_id t).sub_const z).const_mul ((1 / 2 : ℝ)))
    exact (h1.congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun s => by simp [f, Pi.sub_apply, id_eq])
  have hy_bd : ∀ t : ℝ, (z ≤ t ∧ t ≤ c) ∨ (c ≤ t ∧ t ≤ z) → |t| ≤ δ₁ / 2 ∧ t ^ 2 ≤ max |c| |z| ^ 2 := by
    intro t ht
    have htabs : |t| ≤ max |c| |z| := by
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;>
        constructor <;> linarith [le_max_left |c| |z|, le_max_right |c| |z|, neg_abs_le c, le_abs_self c, neg_abs_le z, le_abs_self z]
    refine ⟨htabs.trans (max_le hc hz), ?_⟩
    have hsq := pow_le_pow_left₀ (abs_nonneg t) htabs 2
    rwa [sq_abs] at hsq
  have hlin_d : ∀ (K : ℝ) (s : ℝ), HasDerivAt (fun x => K * (x - z)) K s := fun K s =>
    (((hasDerivAt_id s).sub_const z).const_mul K).congr_deriv (by ring)
  have hsq1_d : ∀ (K : ℝ) (s : ℝ), HasDerivAt (fun x => K * (x - z) ^ 2) (2 * K * (s - z)) s := fun K s =>
    ((((hasDerivAt_id s).sub_const z).pow 2).const_mul K).congr_deriv (by norm_num; ring)
  have hsq2_d : ∀ (K : ℝ) (s : ℝ), HasDerivAt (fun x => K * (z - x) ^ 2) (-2 * K * (z - s)) s := fun K s =>
    ((((hasDerivAt_const s z).sub (hasDerivAt_id s)).pow 2).const_mul K).congr_deriv (by norm_num; ring)
  rcases le_or_gt z c with hzc | hcz
  · have hf_bd : ∀ t ∈ Set.Icc z c, |f t| ≤ 3000 * M * (t - z) := by
      intro t ht
      have hU : f t ≤ 3000 * M * (t - z) := by
        let g : ℝ → ℝ := fun x => 3000 * M * (x - z) - f x
        have hm := monotoneOn_of_deriv_nonneg (f := g) (convex_Icc z t)
          (fun s hs => ((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).sub
            (hfd s (hy_bd s (Or.inl ⟨hs.1, hs.2.trans ht.2⟩)).1).continuousAt).continuousWithinAt)
          (fun s hs => by
            have hs' := interior_subset hs
            exact ((hlin_d (3000 * M) s).sub (hfd s (hy_bd s (Or.inl ⟨hs'.1, hs'.2.trans ht.2⟩)).1)).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            have hs' := interior_subset hs
            have hsb := hy_bd s (Or.inl ⟨hs'.1, hs'.2.trans ht.2⟩)
            have hg_d : HasDerivAt g (3000 * M - (1 - kFun (finMin a s n ⟨n - 1, by omega⟩ + s) * (finWb a s n ⟨n - 1, by omega⟩ + 1) - 1 / 2)) s :=
              (hlin_d (3000 * M) s).sub (hfd s hsb.1)
            rw [hg_d.deriv]
            have he := hd22_err s hsb.1
            have : (n : ℝ) * qPow (2 * n) + s ^ 2 ≤ M := by dsimp [M]; linarith [hsb.2]
            linarith [(abs_le.mp he).2])
          (Set.left_mem_Icc.mpr ht.1) (Set.right_mem_Icc.mpr ht.1) ht.1
        dsimp only [g, f] at hm ⊢; norm_num at hm; linarith
      have hL : -(3000 * M * (t - z)) ≤ f t := by
        let g : ℝ → ℝ := fun x => f x + 3000 * M * (x - z)
        have hm := monotoneOn_of_deriv_nonneg (f := g) (convex_Icc z t)
          (fun s hs => ((hfd s (hy_bd s (Or.inl ⟨hs.1, hs.2.trans ht.2⟩)).1).continuousAt.add
            (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))).continuousWithinAt)
          (fun s hs => by
            have hs' := interior_subset hs
            exact ((hfd s (hy_bd s (Or.inl ⟨hs'.1, hs'.2.trans ht.2⟩)).1).add (hlin_d (3000 * M) s)).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            have hs' := interior_subset hs
            have hsb := hy_bd s (Or.inl ⟨hs'.1, hs'.2.trans ht.2⟩)
            have hg_d : HasDerivAt g ((1 - kFun (finMin a s n ⟨n - 1, by omega⟩ + s) * (finWb a s n ⟨n - 1, by omega⟩ + 1) - 1 / 2) + 3000 * M) s :=
              (hfd s hsb.1).add (hlin_d (3000 * M) s)
            rw [hg_d.deriv]
            have he := hd22_err s hsb.1
            have : (n : ℝ) * qPow (2 * n) + s ^ 2 ≤ M := by dsimp [M]; linarith [hsb.2]
            linarith [(abs_le.mp he).1])
          (Set.left_mem_Icc.mpr ht.1) (Set.right_mem_Icc.mpr ht.1) ht.1
        dsimp only [g, f] at hm ⊢; norm_num at hm; linarith
      exact abs_le.mpr ⟨hL, hU⟩
    have hU : F c ≤ 1500 * M * (c - z) ^ 2 := by
      let g : ℝ → ℝ := fun x => 1500 * M * (x - z) ^ 2 - F x
      have hm := monotoneOn_of_deriv_nonneg (f := g) (convex_Icc z c)
        (fun s hs => ((continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).pow 2)).sub
          (hFd s (hy_bd s (Or.inl hs)).1).continuousAt).continuousWithinAt)
        (fun s hs => by
          have hs' := interior_subset hs
          exact ((hsq1_d (1500 * M) s).sub (hFd s (hy_bd s (Or.inl hs')).1)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          have hs' := interior_subset hs
          have hg_d : HasDerivAt g (2 * (1500 * M) * (s - z) - f s) s :=
            (hsq1_d (1500 * M) s).sub (hFd s (hy_bd s (Or.inl hs')).1)
          rw [hg_d.deriv]
          linarith [(abs_le.mp (hf_bd s hs')).2])
        (Set.left_mem_Icc.mpr hzc) (Set.right_mem_Icc.mpr hzc) hzc
      dsimp only [g, F] at hm ⊢; norm_num at hm; linarith
    have hL : -(1500 * M * (c - z) ^ 2) ≤ F c := by
      let g : ℝ → ℝ := fun x => F x + 1500 * M * (x - z) ^ 2
      have hm := monotoneOn_of_deriv_nonneg (f := g) (convex_Icc z c)
        (fun s hs => ((hFd s (hy_bd s (Or.inl hs)).1).continuousAt.add
          (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).pow 2))).continuousWithinAt)
        (fun s hs => by
          have hs' := interior_subset hs
          exact ((hFd s (hy_bd s (Or.inl hs')).1).add (hsq1_d (1500 * M) s)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          have hs' := interior_subset hs
          have hg_d : HasDerivAt g (f s + 2 * (1500 * M) * (s - z)) s :=
            (hFd s (hy_bd s (Or.inl hs')).1).add (hsq1_d (1500 * M) s)
          rw [hg_d.deriv]
          linarith [(abs_le.mp (hf_bd s hs')).1])
        (Set.left_mem_Icc.mpr hzc) (Set.right_mem_Icc.mpr hzc) hzc
      dsimp only [g, F] at hm ⊢; norm_num at hm; linarith
    exact abs_le.mpr ⟨hL, hU⟩
  · have hf_bd : ∀ t ∈ Set.Icc c z, |f t| ≤ 3000 * M * (z - t) := by
      intro t ht
      have hU : f t ≤ 3000 * M * (z - t) := by
        let g : ℝ → ℝ := fun x => f x + 3000 * M * (x - z)
        have hm := monotoneOn_of_deriv_nonneg (f := g) (convex_Icc t z)
          (fun s hs => ((hfd s (hy_bd s (Or.inr ⟨ht.1.trans hs.1, hs.2⟩)).1).continuousAt.add
            (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))).continuousWithinAt)
          (fun s hs => by
            have hs' := interior_subset hs
            exact ((hfd s (hy_bd s (Or.inr ⟨ht.1.trans hs'.1, hs'.2⟩)).1).add (hlin_d (3000 * M) s)).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            have hs' := interior_subset hs
            have hsb := hy_bd s (Or.inr ⟨ht.1.trans hs'.1, hs'.2⟩)
            have hg_d : HasDerivAt g ((1 - kFun (finMin a s n ⟨n - 1, by omega⟩ + s) * (finWb a s n ⟨n - 1, by omega⟩ + 1) - 1 / 2) + 3000 * M) s :=
              (hfd s hsb.1).add (hlin_d (3000 * M) s)
            rw [hg_d.deriv]
            have he := hd22_err s hsb.1
            have : (n : ℝ) * qPow (2 * n) + s ^ 2 ≤ M := by dsimp [M]; linarith [hsb.2]
            linarith [(abs_le.mp he).1])
          (Set.left_mem_Icc.mpr ht.2) (Set.right_mem_Icc.mpr ht.2) ht.2
        dsimp only [g, f] at hm ⊢; norm_num at hm; linarith
      have hL : -f t ≤ 3000 * M * (z - t) := by
        let g : ℝ → ℝ := fun x => 3000 * M * (x - z) - f x
        have hm := monotoneOn_of_deriv_nonneg (f := g) (convex_Icc t z)
          (fun s hs => ((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).sub
            (hfd s (hy_bd s (Or.inr ⟨ht.1.trans hs.1, hs.2⟩)).1).continuousAt).continuousWithinAt)
          (fun s hs => by
            have hs' := interior_subset hs
            exact ((hlin_d (3000 * M) s).sub (hfd s (hy_bd s (Or.inr ⟨ht.1.trans hs'.1, hs'.2⟩)).1)).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            have hs' := interior_subset hs
            have hsb := hy_bd s (Or.inr ⟨ht.1.trans hs'.1, hs'.2⟩)
            have hg_d : HasDerivAt g (3000 * M - (1 - kFun (finMin a s n ⟨n - 1, by omega⟩ + s) * (finWb a s n ⟨n - 1, by omega⟩ + 1) - 1 / 2)) s :=
              (hlin_d (3000 * M) s).sub (hfd s hsb.1)
            rw [hg_d.deriv]
            have he := hd22_err s hsb.1
            have : (n : ℝ) * qPow (2 * n) + s ^ 2 ≤ M := by dsimp [M]; linarith [hsb.2]
            linarith [(abs_le.mp he).2])
          (Set.left_mem_Icc.mpr ht.2) (Set.right_mem_Icc.mpr ht.2) ht.2
        dsimp only [g, f] at hm ⊢; norm_num at hm; linarith
      exact abs_le.mpr ⟨by linarith, hU⟩
    have hU : F c ≤ 1500 * M * (z - c) ^ 2 := by
      let g : ℝ → ℝ := fun x => F x - 1500 * M * (z - x) ^ 2
      have hm := monotoneOn_of_deriv_nonneg (f := g) (convex_Icc c z)
        (fun s hs => ((hFd s (hy_bd s (Or.inr hs)).1).continuousAt.sub
          (continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).pow 2))).continuousWithinAt)
        (fun s hs => by
          have hs' := interior_subset hs
          exact ((hFd s (hy_bd s (Or.inr hs')).1).sub (hsq2_d (1500 * M) s)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          have hs' := interior_subset hs
          have hg_d : HasDerivAt g (f s - (-2 * (1500 * M) * (z - s))) s :=
            (hFd s (hy_bd s (Or.inr hs')).1).sub (hsq2_d (1500 * M) s)
          rw [hg_d.deriv]
          linarith [(abs_le.mp (hf_bd s hs')).1])
        (Set.left_mem_Icc.mpr hcz.le) (Set.right_mem_Icc.mpr hcz.le) hcz.le
      dsimp only [g, F] at hm ⊢; norm_num at hm; linarith
    have hL : -F c ≤ 1500 * M * (z - c) ^ 2 := by
      let g : ℝ → ℝ := fun x => -F x - 1500 * M * (z - x) ^ 2
      have hm := monotoneOn_of_deriv_nonneg (f := g) (convex_Icc c z)
        (fun s hs => ((hFd s (hy_bd s (Or.inr hs)).1).continuousAt.neg.sub
          (continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).pow 2))).continuousWithinAt)
        (fun s hs => by
          have hs' := interior_subset hs
          exact ((hFd s (hy_bd s (Or.inr hs')).1).neg.sub (hsq2_d (1500 * M) s)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          have hs' := interior_subset hs
          have hg_d : HasDerivAt g (-f s - (-2 * (1500 * M) * (z - s))) s :=
            (hFd s (hy_bd s (Or.inr hs')).1).neg.sub (hsq2_d (1500 * M) s)
          rw [hg_d.deriv]
          linarith [(abs_le.mp (hf_bd s hs')).2])
        (Set.left_mem_Icc.mpr hcz.le) (Set.right_mem_Icc.mpr hcz.le) hcz.le
      dsimp only [g, F] at hm ⊢; norm_num at hm; linarith
    rw [show (z - c) ^ 2 = (c - z) ^ 2 by ring] at hU hL
    dsimp only [F] at hU hL
    exact abs_le.mpr ⟨by linarith, hU⟩

end GeoHardJunction

