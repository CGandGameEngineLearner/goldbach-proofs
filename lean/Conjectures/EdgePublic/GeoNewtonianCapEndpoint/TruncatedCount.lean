import Mathlib
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaDiv

noncomputable section

open Set Function Metric MeasureTheory Real Filter
open scoped Topology Pointwise ENNReal NNReal BigOperators ContDiff
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaDiv

namespace Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedBivariate

/-! ### Helper Calculus & Lattice Utilities -/

private def edCoord (d : ℕ) (i : Fin d) : Ed d →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private lemma edCoord_apply (d : ℕ) (i : Fin d) (x : Ed d) : edCoord d i x = x.ofLp i := rfl

private lemma norm_edCoord_le_one (d : ℕ) (i : Fin d) : ‖edCoord d i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  exact PiLp.norm_apply_le x i

def latticePt (d : ℕ) (p : Fin d → ℤ) : Ed d :=
  WithLp.toLp 2 (fun i => (p i : ℝ))

lemma latticePt_apply (d : ℕ) (p : Fin d → ℤ) (i : Fin d) :
    (latticePt d p).ofLp i = (p i : ℝ) := rfl

private lemma norm_iteratedFDeriv_comp_affine_le_of_le
    {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} {f : E' → F} (hf : ContDiff ℝ m f) (L : E →L[ℝ] E') (b : E')
    {k : ℕ} (hk : k ≤ m) (x : E) :
    ‖iteratedFDeriv ℝ k (fun y => f (L y + b)) x‖ ≤ ‖iteratedFDeriv ℝ k f (L x + b)‖ * ‖L‖ ^ k := by
  have heq : (fun y => f (L y + b)) = (fun z => f (z + b)) ∘ L := rfl
  have hf_shift : ContDiff ℝ m (fun z => f (z + b)) :=
    hf.comp (contDiff_id.add contDiff_const)
  have hkm : ((k : ℕ∞) : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by exact_mod_cast hk
  rw [heq, L.iteratedFDeriv_comp_right hf_shift x hkm, iteratedFDeriv_comp_add_right]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans (by simp)

lemma iteratedFDeriv_eq_zero_of_eventuallyEq_zero
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x₀ : E} (hf : f =ᶠ[𝓝 x₀] 0) (j : ℕ) :
    iteratedFDeriv ℝ j f x₀ = 0 := by
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hf j).eq_of_nhds]
  ext v
  induction j with
  | zero => simp
  | succ k _ => simp

lemma norm_iteratedFDeriv_mul_scale_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    {A B s : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : 0 < s)
    (hf_bd : ∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ A * s ^ (-(k : ℤ)))
    (hg_bd : ∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k g x‖ ≤ B * s ^ (-(k : ℤ)))
    {k : ℕ} (hk : k ≤ 2) (x : E) :
    ‖iteratedFDeriv ℝ k (fun y => f y * g y) x‖ ≤ 4 * A * B * s ^ (-(k : ℤ)) := by
  have hk2 : ((k : ℕ∞) : WithTop ℕ∞) ≤ (2 : WithTop ℕ∞) := by
    change ((k : ℕ) : WithTop ℕ∞) ≤ ((2 : ℕ) : WithTop ℕ∞); exact_mod_cast hk
  refine (norm_iteratedFDeriv_mul_le hf hg x (n := k) hk2).trans ?_
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (k - i) g x‖ ≤
        (k.choose i : ℝ) * (A * B * s ^ (-(k : ℤ))) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : s ^ (-(i : ℤ)) * s ^ (-((k - i : ℕ) : ℤ)) = s ^ (-(k : ℤ)) := by
      rw [← zpow_add₀ hs.ne']
      congr 1
      omega
    have hmul : ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (k - i) g x‖ ≤
        A * B * s ^ (-(k : ℤ)) := by
      calc ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (k - i) g x‖
          ≤ (A * s ^ (-(i : ℤ))) * (B * s ^ (-((k - i : ℕ) : ℤ))) :=
            mul_le_mul (hf_bd i (by omega) x) (hg_bd (k - i) (by omega) x)
              (norm_nonneg _) (mul_nonneg hA (zpow_nonneg hs.le _))
        _ = A * B * (s ^ (-(i : ℤ)) * s ^ (-((k - i : ℕ) : ℤ))) := by ring
        _ = A * B * s ^ (-(k : ℤ)) := by rw [hpow]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hbin : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) = (2 ^ k : ℝ) := by
    exact_mod_cast Nat.sum_range_choose k
  rw [hbin]
  have h2k : (2 ^ k : ℝ) ≤ 4 := by
    have : (2 ^ k : ℝ) ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hk
    linarith
  have hnonneg : 0 ≤ A * B * s ^ (-(k : ℤ)) :=
    mul_nonneg (mul_nonneg hA hB) (zpow_nonneg hs.le _)
  calc (2 ^ k : ℝ) * (A * B * s ^ (-(k : ℤ)))
      ≤ 4 * (A * B * s ^ (-(k : ℤ))) := mul_le_mul_of_nonneg_right h2k hnonneg
    _ = 4 * A * B * s ^ (-(k : ℤ)) := by ring

private lemma norm_iteratedFDeriv_finset_prod_scale_le
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq ι]
    (S : Finset ι) (f : ι → E → ℝ) (hf : ∀ l ∈ S, ContDiff ℝ 2 (f l))
    {M s : ℝ} (hM : 1 ≤ M) (hs : 0 < s)
    (hbd : ∀ l ∈ S, ∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k (f l) x‖ ≤ M * s ^ (-(k : ℤ))) :
    ContDiff ℝ 2 (fun y => ∏ l ∈ S, f l y) ∧
      ∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k (fun y => ∏ l ∈ S, f l y) x‖ ≤
        (4 * M) ^ S.card * s ^ (-(k : ℤ)) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using (contDiff_const : ContDiff ℝ 2 fun _ : E => (1 : ℝ)), fun k hk x => ?_⟩
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, one_mul]
    cases k with
    | zero => simp [norm_iteratedFDeriv_zero]
    | succ k' =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k'), Pi.zero_apply, norm_zero]
      exact zpow_nonneg hs.le _
  | @insert a S ha ih =>
    have hf_a : ContDiff ℝ 2 (f a) := hf a (Finset.mem_insert_self a S)
    have hf_S : ∀ l ∈ S, ContDiff ℝ 2 (f l) := fun l hl => hf l (Finset.mem_insert_of_mem hl)
    have hbd_a : ∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k (f a) x‖ ≤ M * s ^ (-(k : ℤ)) :=
      hbd a (Finset.mem_insert_self a S)
    have hbd_S : ∀ l ∈ S, ∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k (f l) x‖ ≤ M * s ^ (-(k : ℤ)) :=
      fun l hl => hbd l (Finset.mem_insert_of_mem hl)
    obtain ⟨hS_cd, hS_bd⟩ := ih hf_S hbd_S
    have hfun : (fun y => ∏ l ∈ insert a S, f l y) = fun y => f a y * ∏ l ∈ S, f l y := by
      funext y; exact Finset.prod_insert ha
    rw [hfun, Finset.card_insert_of_notMem ha]
    refine ⟨hf_a.mul hS_cd, fun k hk x => ?_⟩
    have hmul := norm_iteratedFDeriv_mul_scale_le hf_a hS_cd (by linarith) (by positivity)
      hs hbd_a hS_bd hk x
    calc ‖iteratedFDeriv ℝ k (fun y => f a y * ∏ l ∈ S, f l y) x‖
        ≤ 4 * M * (4 * M) ^ S.card * s ^ (-(k : ℤ)) := hmul
      _ = (4 * M) ^ (S.card + 1) * s ^ (-(k : ℤ)) := by rw [pow_succ']

private lemma fin_prod_sub_prod_eq_sum {K : ℕ} (f g : Fin K → ℝ) :
    (∏ l : Fin K, f l) - (∏ l : Fin K, g l) =
      ∑ l : Fin K,
        (∏ m ∈ Finset.univ.filter (fun m : Fin K => m < l), f m) *
          (f l - g l) *
          (∏ m ∈ Finset.univ.filter (fun m : Fin K => l < m), g m) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have h0_lt : Finset.univ.filter (fun m : Fin (K + 1) => m < 0) = ∅ := by
      ext m; simp
    have h0_gt : ∏ m ∈ Finset.univ.filter (fun m : Fin (K + 1) => (0 : Fin (K + 1)) < m), g m =
        ∏ j : Fin K, g j.succ := by
      refine Finset.prod_bij (fun m hm => m.pred (Fin.pos_iff_ne_zero.mp (Finset.mem_filter.mp hm).2))
        (fun _ _ => Finset.mem_univ _)
        (fun m₁ hm₁ m₂ hm₂ h => by
          have h1 := Fin.succ_pred m₁ (Fin.pos_iff_ne_zero.mp (Finset.mem_filter.mp hm₁).2)
          have h2 := Fin.succ_pred m₂ (Fin.pos_iff_ne_zero.mp (Finset.mem_filter.mp hm₂).2)
          rw [← h1, ← h2, h])
        (fun j _ => ⟨j.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_pos j⟩, Fin.pred_succ j⟩)
        (fun m hm => by rw [Fin.succ_pred])
    rw [h0_lt, Finset.prod_empty, one_mul, h0_gt]
    have hsucc : ∀ l : Fin K,
        (∏ m ∈ Finset.univ.filter (fun m : Fin (K + 1) => m < l.succ), f m) *
            (f l.succ - g l.succ) *
            (∏ m ∈ Finset.univ.filter (fun m : Fin (K + 1) => l.succ < m), g m) =
          f 0 * ((∏ m ∈ Finset.univ.filter (fun m : Fin K => m < l), f m.succ) *
            (f l.succ - g l.succ) *
            (∏ m ∈ Finset.univ.filter (fun m : Fin K => l < m), g m.succ)) := by
      intro l
      have hlt : ∏ m ∈ Finset.univ.filter (fun m : Fin (K + 1) => m < l.succ), f m =
          f 0 * ∏ m ∈ Finset.univ.filter (fun m : Fin K => m < l), f m.succ := by
        have hmem0 : (0 : Fin (K + 1)) ∈ Finset.univ.filter (fun m : Fin (K + 1) => m < l.succ) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_pos l⟩
        rw [← Finset.mul_prod_erase _ _ hmem0]
        congr 1
        refine Finset.prod_bij (fun m hm => m.pred (Finset.mem_erase.mp hm).1)
          (fun m hm => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hml := (Finset.mem_filter.mp (Finset.mem_erase.mp hm).2).2
            rw [← Fin.succ_lt_succ_iff, Fin.succ_pred]
            exact hml⟩)
          (fun m₁ hm₁ m₂ hm₂ h => by
            have h1 := Fin.succ_pred m₁ (Finset.mem_erase.mp hm₁).1
            have h2 := Fin.succ_pred m₂ (Finset.mem_erase.mp hm₂).1
            rw [← h1, ← h2, h])
          (fun j hj => ⟨j.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_lt_succ_iff.mpr (Finset.mem_filter.mp hj).2⟩⟩,
            Fin.pred_succ j⟩)
          (fun m hm => by rw [Fin.succ_pred])
      have hgt : ∏ m ∈ Finset.univ.filter (fun m : Fin (K + 1) => l.succ < m), g m =
          ∏ m ∈ Finset.univ.filter (fun m : Fin K => l < m), g m.succ := by
        refine Finset.prod_bij (fun m hm => m.pred (by
            have hlm := (Finset.mem_filter.mp hm).2
            exact Fin.pos_iff_ne_zero.mp (lt_trans (Fin.succ_pos l) hlm)))
          (fun m hm => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hlm := (Finset.mem_filter.mp hm).2
            rw [← Fin.succ_lt_succ_iff, Fin.succ_pred]
            exact hlm⟩)
          (fun m₁ hm₁ m₂ hm₂ h => by
            have h1 := Fin.succ_pred m₁ (Fin.pos_iff_ne_zero.mp (lt_trans (Fin.succ_pos l) (Finset.mem_filter.mp hm₁).2))
            have h2 := Fin.succ_pred m₂ (Fin.pos_iff_ne_zero.mp (lt_trans (Fin.succ_pos l) (Finset.mem_filter.mp hm₂).2))
            rw [← h1, ← h2, h])
          (fun j hj => ⟨j.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Fin.succ_lt_succ_iff.mpr (Finset.mem_filter.mp hj).2⟩, Fin.pred_succ j⟩)
          (fun m hm => by rw [Fin.succ_pred])
      rw [hlt, hgt]; ring
    simp_rw [hsucc]
    rw [← Finset.mul_sum, ← ih (fun j => f j.succ) (fun j => g j.succ)]
    ring

/-! ### Section 1: Telescoping `ℤ^d` Smooth Partition of Unity and Slab Covering Count -/

def phi1D (θ : ℝ → ℝ) (t : ℝ) : ℝ := θ (t + 1) - θ t

def phiD (d : ℕ) (θ : ℝ → ℝ) (y : Ed d) : ℝ := ∏ i : Fin d, phi1D θ (y.ofLp i)

lemma phi1D_bounds {θ : ℝ → ℝ}
    (h01 : ∀ t, 0 ≤ θ t ∧ θ t ≤ 1) (h0 : ∀ t ≤ 0, θ t = 0) (h1 : ∀ t ≥ 1, θ t = 1)
    (t : ℝ) : 0 ≤ phi1D θ t ∧ phi1D θ t ≤ 1 := by
  unfold phi1D
  rcases le_or_gt t 0 with ht | ht
  · rw [h0 t ht, sub_zero]; exact h01 (t + 1)
  · rw [h1 (t + 1) (by linarith)]
    exact ⟨by linarith [(h01 t).2], by linarith [(h01 t).1]⟩

lemma phi1D_eq_zero_of_one_le_abs {θ : ℝ → ℝ}
    (h0 : ∀ t ≤ 0, θ t = 0) (h1 : ∀ t ≥ 1, θ t = 1)
    {t : ℝ} (ht : 1 ≤ |t|) : phi1D θ t = 0 := by
  unfold phi1D
  rcases le_or_gt 0 t with hpos | hneg
  · rw [abs_of_nonneg hpos] at ht
    rw [h1 (t + 1) (by linarith), h1 t ht, sub_self]
  · rw [abs_of_neg hneg] at ht
    rw [h0 (t + 1) (by linarith), h0 t hneg.le, sub_self]

lemma phi1D_ne_zero_imp_abs_lt_one {θ : ℝ → ℝ}
    (h0 : ∀ t ≤ 0, θ t = 0) (h1 : ∀ t ≥ 1, θ t = 1)
    {t : ℝ} (h : phi1D θ t ≠ 0) : |t| < 1 := by
  by_contra hge
  push Not at hge
  exact h (phi1D_eq_zero_of_one_le_abs h0 h1 hge)

lemma phi1D_sum_Icc_eq_one {θ : ℝ → ℝ}
    (h0 : ∀ t ≤ 0, θ t = 0) (h1 : ∀ t ≥ 1, θ t = 1)
    (t : ℝ) {L U : ℤ} (hL : L ≤ ⌊t⌋) (hU : ⌊t⌋ + 1 ≤ U) :
    ∑ n ∈ Finset.Icc L U, phi1D θ (t - (n : ℝ)) = 1 := by
  have hk_mem : ⌊t⌋ ∈ Finset.Icc L U := Finset.mem_Icc.mpr ⟨hL, by omega⟩
  have hk1_mem : ⌊t⌋ + 1 ∈ Finset.Icc L U := Finset.mem_Icc.mpr ⟨by omega, hU⟩
  have hsub : ({⌊t⌋, ⌊t⌋ + 1} : Finset ℤ) ⊆ Finset.Icc L U := by
    intro n hn
    rcases Finset.mem_insert.mp hn with rfl | hn'
    · exact hk_mem
    · rw [Finset.mem_singleton.mp hn']; exact hk1_mem
  have hzero : ∀ n ∈ Finset.Icc L U, n ∉ ({⌊t⌋, ⌊t⌋ + 1} : Finset ℤ) →
      phi1D θ (t - (n : ℝ)) = 0 := by
    intro n _ hnot
    have hne1 : n ≠ ⌊t⌋ := fun h => hnot (by rw [h]; exact Finset.mem_insert_self _ _)
    have hne2 : n ≠ ⌊t⌋ + 1 := fun h => hnot (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h))
    apply phi1D_eq_zero_of_one_le_abs h0 h1
    have hfl : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
    have hlt : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
    rcases lt_or_gt_of_ne hne1 with hlt_n | hgt_n
    · have hle : (n : ℝ) ≤ (⌊t⌋ : ℝ) - 1 := by exact_mod_cast (by omega : n ≤ ⌊t⌋ - 1)
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hge : (⌊t⌋ : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (by omega : ⌊t⌋ + 2 ≤ n)
      rw [abs_of_neg (by linarith)]; linarith
  rw [← Finset.sum_subset hsub hzero, Finset.sum_pair (by omega : ⌊t⌋ ≠ ⌊t⌋ + 1)]
  unfold phi1D
  have hfl : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
  have hlt : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
  have hterm1 : θ (t - (⌊t⌋ : ℝ) + 1) = 1 := h1 _ (by linarith)
  have hterm2 : θ (t - ((⌊t⌋ + 1 : ℤ) : ℝ)) = 0 := by
    apply h0; push_cast; linarith
  have hmid : t - ((⌊t⌋ + 1 : ℤ) : ℝ) + 1 = t - (⌊t⌋ : ℝ) := by push_cast; ring
  rw [hterm1, hmid, hterm2]; ring

theorem phi1D_sum_floor_Icc_eq_one {θ : ℝ → ℝ}
    (h0 : ∀ t ≤ 0, θ t = 0) (h1 : ∀ t ≥ 1, θ t = 1) (t : ℝ) :
    ∑ n ∈ Finset.Icc (⌊t⌋ - 1) (⌊t⌋ + 1), phi1D θ (t - (n : ℝ)) = 1 :=
  phi1D_sum_Icc_eq_one h0 h1 t (by omega) le_rfl

private lemma norm_le_dim_of_abs_le_one {d : ℕ} (hd : 1 ≤ d) {x : Ed d}
    (h : ∀ i : Fin d, |x.ofLp i| ≤ 1) : ‖x‖ ≤ (d : ℝ) := by
  have hsq : ‖x‖ ^ 2 ≤ (d : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ i : Fin d, ‖x.ofLp i‖ ^ 2 ≤ (d : ℝ) := by
      calc ∑ i : Fin d, ‖x.ofLp i‖ ^ 2
          ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
            rw [Real.norm_eq_abs]; nlinarith [h i, abs_nonneg (x.ofLp i)]
        _ = (d : ℝ) := by simp
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  exact le_of_sq_le_sq hsq (Nat.cast_nonneg d)

private lemma exists_abs_gt_of_dim_lt_norm {d : ℕ} (hd : 1 ≤ d) {x : Ed d} {s : ℝ}
    (hs : 0 < s) (hx : (d : ℝ) * s < ‖x‖) : ∃ i : Fin d, s < |x.ofLp i| := by
  by_contra h
  push Not at h
  have h1 : ∀ i : Fin d, |(s⁻¹ • x).ofLp i| ≤ 1 := by
    intro i
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hs),
      inv_mul_le_iff₀ hs, mul_one]
    exact h i
  have hnorm := norm_le_dim_of_abs_le_one hd h1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), inv_mul_le_iff₀ hs] at hnorm
  linarith

theorem exists_smooth_pou (d : ℕ) (hd : 1 ≤ d) :
    ∃ (φ : Ed d → ℝ) (C_pou : ℝ), 0 < C_pou ∧
      ContDiff ℝ (⊤ : ℕ∞) φ ∧
      (∀ y, 0 ≤ φ y ∧ φ y ≤ 1) ∧
      (∀ y, (∃ i : Fin d, 1 ≤ |y.ofLp i|) → φ y = 0) ∧
      (∀ k ≤ 2, ∀ y, ‖iteratedFDeriv ℝ k φ y‖ ≤ C_pou) ∧
      (∀ (t R : ℝ) (z0 : Ed d), 0 < t → 0 < R →
        ∃ G : Finset (Fin d → ℤ),
          (G.card : ℝ) ≤ (2 * (R / t + 3)) ^ d ∧
          (∀ y ∈ Metric.closedBall z0 R,
            ∑ p ∈ G, φ (t⁻¹ • (y - t • WithLp.toLp 2 (fun i => (p i : ℝ)))) = 1) ∧
          (∀ y ∈ Metric.closedBall z0 R, ∀ p : Fin d → ℤ, p ∉ G →
            φ (t⁻¹ • (y - t • WithLp.toLp 2 (fun i => (p i : ℝ)))) = 0)) := by
  obtain ⟨θ, hθ_s, hθ_01, hθ_0, hθ_1⟩ := exists_smooth_step
  let φ : Ed d → ℝ := phiD d θ
  have hφ_s : ContDiff ℝ (⊤ : ℕ∞) φ := by
    refine contDiff_prod fun i _ => ?_
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun y : Ed d => θ (edCoord d i y + 1)) :=
      hθ_s.comp ((edCoord d i).contDiff.add contDiff_const)
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun y : Ed d => θ (edCoord d i y)) :=
      hθ_s.comp (edCoord d i).contDiff
    exact h1.sub h2
  have hφ_01 : ∀ y, 0 ≤ φ y ∧ φ y ≤ 1 := fun y =>
    ⟨Finset.prod_nonneg fun i _ => (phi1D_bounds hθ_01 hθ_0 hθ_1 _).1,
     Finset.prod_le_one₀ (fun i _ => (phi1D_bounds hθ_01 hθ_0 hθ_1 _).1)
       (fun i _ => (phi1D_bounds hθ_01 hθ_0 hθ_1 _).2)⟩
  have hφ_supp : ∀ y, (∃ i : Fin d, 1 ≤ |y.ofLp i|) → φ y = 0 := by
    rintro y ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (phi1D_eq_zero_of_one_le_abs hθ_0 hθ_1 hi)
  have hexM : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ y : Ed d, ‖iteratedFDeriv ℝ k φ y‖ ≤ M := by
    intro k
    have hcont : Continuous (iteratedFDeriv ℝ k φ) := hφ_s.continuous_iteratedFDeriv (by simp)
    obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : Ed d) ((d : ℝ) + 1)).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨max M0 0, le_max_right _ _, fun y => ?_⟩
    by_cases hy : y ∈ Metric.closedBall (0 : Ed d) ((d : ℝ) + 1)
    · exact (hM0 y hy).trans (le_max_left _ _)
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
      have hopen : IsOpen {z : Ed d | (d : ℝ) < ‖z‖} := isOpen_lt continuous_const continuous_norm
      have hev : φ =ᶠ[𝓝 y] 0 := by
        filter_upwards [hopen.mem_nhds (by linarith : (d : ℝ) < ‖y‖)] with z hz
        obtain ⟨i, hi⟩ := exists_abs_gt_of_dim_lt_norm hd zero_lt_one (by simpa using hz)
        exact hφ_supp z ⟨i, hi.le⟩
      rw [iteratedFDeriv_eq_zero_of_eventuallyEq_zero hev k, norm_zero]
      exact le_max_right _ _
  choose Mk hMk0 hMk using hexM
  let C_pou : ℝ := max 1 (max (Mk 0) (max (Mk 1) (Mk 2)))
  have hC_pos : 0 < C_pou := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hφ_bd : ∀ k ≤ 2, ∀ y, ‖iteratedFDeriv ℝ k φ y‖ ≤ C_pou := by
    intro k hk y
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · exact (hMk 0 y).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hMk 1 y).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    · exact (hMk 2 y).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  refine ⟨φ, C_pou, hC_pos, hφ_s, hφ_01, hφ_supp, hφ_bd, fun t R z0 ht hR => ?_⟩
  let L : Fin d → ℤ := fun i => ⌊(z0.ofLp i - R) / t⌋
  let U : Fin d → ℤ := fun i => ⌊(z0.ofLp i + R) / t⌋ + 1
  let G : Finset (Fin d → ℤ) := Fintype.piFinset (fun i => Finset.Icc (L i) (U i))
  have hLU : ∀ i : Fin d, L i ≤ U i := fun i => by
    have hle : (z0.ofLp i - R) / t ≤ (z0.ofLp i + R) / t :=
      div_le_div_of_nonneg_right (by linarith) ht.le
    have := Int.floor_mono hle
    dsimp only [L, U]; omega
  have hcard_i : ∀ i : Fin d, ((Finset.Icc (L i) (U i)).card : ℝ) ≤ 2 * (R / t + 3) := by
    intro i
    rw [Int.card_Icc]
    have hnonneg : (0 : ℤ) ≤ U i + 1 - L i := by have := hLU i; omega
    have hcast : (((U i + 1 - L i).toNat : ℤ) : ℝ) = ((U i + 1 - L i : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg hnonneg]
    rw [← Int.cast_natCast, hcast]
    push_cast
    have hfl_U : (⌊(z0.ofLp i + R) / t⌋ : ℝ) ≤ (z0.ofLp i + R) / t := Int.floor_le _
    have hfl_L : (z0.ofLp i - R) / t - 1 < (⌊(z0.ofLp i - R) / t⌋ : ℝ) := Int.sub_one_lt_floor _
    have hdiff : (z0.ofLp i + R) / t - (z0.ofLp i - R) / t = 2 * (R / t) := by ring
    simp only [L, U]
    push_cast
    linarith
  have hG_card : (G.card : ℝ) ≤ (2 * (R / t + 3)) ^ d := by
    rw [show G.card = ∏ i : Fin d, (Finset.Icc (L i) (U i)).card from Fintype.card_piFinset _]
    rw [Nat.cast_prod]
    calc ∏ i : Fin d, ((Finset.Icc (L i) (U i)).card : ℝ)
        ≤ ∏ _i : Fin d, (2 * (R / t + 3)) :=
          Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => hcard_i i)
      _ = (2 * (R / t + 3)) ^ d := by simp
  have hcoord_eq : ∀ (y : Ed d) (p : Fin d → ℤ) (i : Fin d),
      (t⁻¹ • (y - t • WithLp.toLp 2 (fun j => (p j : ℝ)))).ofLp i = y.ofLp i / t - (p i : ℝ) := by
    intro y p i
    simp [PiLp.smul_apply, PiLp.sub_apply, mul_sub, inv_mul_cancel_left₀ ht.ne', div_eq_inv_mul]
  have hy_bounds : ∀ y ∈ Metric.closedBall z0 R, ∀ i : Fin d,
      L i ≤ ⌊y.ofLp i / t⌋ ∧ ⌊y.ofLp i / t⌋ + 1 ≤ U i := by
    intro y hy i
    have hdist : |y.ofLp i - z0.ofLp i| ≤ R := by
      have h1 : ‖y - z0‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
      have h2 := PiLp.norm_apply_le (y - z0) i
      rw [PiLp.sub_apply, Real.norm_eq_abs] at h2
      exact h2.trans h1
    rw [abs_le] at hdist
    have hlo : (z0.ofLp i - R) / t ≤ y.ofLp i / t :=
      div_le_div_of_nonneg_right (by linarith) ht.le
    have hhi : y.ofLp i / t ≤ (z0.ofLp i + R) / t :=
      div_le_div_of_nonneg_right (by linarith) ht.le
    exact ⟨Int.floor_mono hlo, by have := Int.floor_mono hhi; dsimp only [U]; omega⟩
  refine ⟨G, hG_card, fun y hy => ?_, fun y hy p hp => ?_⟩
  · have hsum : ∑ p ∈ G, φ (t⁻¹ • (y - t • WithLp.toLp 2 (fun i => (p i : ℝ)))) =
        ∑ p ∈ Fintype.piFinset (fun i => Finset.Icc (L i) (U i)),
          ∏ i : Fin d, phi1D θ (y.ofLp i / t - (p i : ℝ)) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      exact Finset.prod_congr rfl fun i _ => by rw [hcoord_eq]
    rw [hsum, ← Finset.prod_univ_sum (t := fun i => Finset.Icc (L i) (U i))
      (f := fun i n => phi1D θ (y.ofLp i / t - (n : ℝ)))]
    exact Finset.prod_eq_one fun i _ =>
      phi1D_sum_Icc_eq_one hθ_0 hθ_1 (y.ofLp i / t) (hy_bounds y hy i).1 (hy_bounds y hy i).2
  · have hnot : ¬ ∀ i : Fin d, p i ∈ Finset.Icc (L i) (U i) := by
      intro hall; exact hp (Fintype.mem_piFinset.mpr hall)
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hi
    apply hφ_supp
    refine ⟨i, ?_⟩
    rw [hcoord_eq]
    have hfl : (⌊y.ofLp i / t⌋ : ℝ) ≤ y.ofLp i / t := Int.floor_le _
    have hlt : y.ofLp i / t < (⌊y.ofLp i / t⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hLUi := hy_bounds y hy i
    rcases hi with hlt_L | hgt_U
    · have hle : (p i : ℝ) ≤ (⌊y.ofLp i / t⌋ : ℝ) - 1 := by exact_mod_cast (by omega : p i ≤ ⌊y.ofLp i / t⌋ - 1)
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hge : (⌊y.ofLp i / t⌋ : ℝ) + 2 ≤ (p i : ℝ) := by exact_mod_cast (by omega : ⌊y.ofLp i / t⌋ + 2 ≤ p i)
      rw [abs_of_neg (by linarith)]; linarith

private lemma exists_large_coord_of_unit {d : ℕ} (hd : 1 ≤ d) {u : Ed d} (hu : ‖u‖ = 1) :
    ∃ i0 : Fin d, (1 : ℝ) / (d : ℝ) ≤ |u.ofLp i0| := by
  have hsum : ∑ i : Fin d, ‖u.ofLp i‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hu, one_pow]
  have hex : ∃ i0 : Fin d, (1 : ℝ) / (d : ℝ) ≤ ‖u.ofLp i0‖ ^ 2 := by
    by_contra hall
    push Not at hall
    have hlt : ∑ i : Fin d, ‖u.ofLp i‖ ^ 2 < ∑ _i : Fin d, ((1 : ℝ) / (d : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) (fun i _ => hall i)
    have hsum_c : ∑ _i : Fin d, ((1 : ℝ) / (d : ℝ)) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
    linarith
  obtain ⟨i0, hi0⟩ := hex
  refine ⟨i0, ?_⟩
  rw [Real.norm_eq_abs] at hi0
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
  have hsq : ((1 : ℝ) / (d : ℝ)) ^ 2 ≤ |u.ofLp i0| ^ 2 := by
    have h1 : ((1 : ℝ) / (d : ℝ)) ^ 2 ≤ (1 : ℝ) / (d : ℝ) := by
      rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) hdpos]
      nlinarith
    exact h1.trans hi0
  exact le_of_sq_le_sq hsq (abs_nonneg _)

private lemma slab_lattice_card_le_width (d : ℕ) (hd : 1 ≤ d) (κ : ℕ) :
    ∃ C_slab > 0, ∀ (u z0 : Ed d) (c a t : ℝ),
      ‖u‖ = 1 → 0 < a → a ≤ t →
      ∀ (S : Finset (Fin d → ℤ)),
        (∀ p ∈ S, ∃ y : Ed d, ‖y - z0‖ ≤ t ∧
          c - (κ : ℝ) * a ≤ inner ℝ u y ∧ inner ℝ u y ≤ c ∧
          ∀ i : Fin d, |y.ofLp i - a * (p i : ℝ)| < a) →
        (S.card : ℝ) ≤ C_slab * (t / a) ^ (d - 1) := by
  let M_fib : ℕ := d * (κ + 2 * d)
  let C_slab : ℝ := ((2 * M_fib + 1 : ℕ) : ℝ) * (7 : ℝ) ^ (d - 1)
  refine ⟨C_slab, by positivity, fun u z0 c a t hu ha hat S hS => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  obtain ⟨i0, hi0⟩ := exists_large_coord_of_unit hd hu
  let proj : (Fin (m + 1) → ℤ) → (Fin m → ℤ) := fun p j => p (i0.succAbove j)
  let L : Fin m → ℤ := fun j => ⌊z0.ofLp (i0.succAbove j) / a - (1 + t / a)⌋
  let U : Fin m → ℤ := fun j => ⌊z0.ofLp (i0.succAbove j) / a + (1 + t / a)⌋ + 1
  let B : Finset (Fin m → ℤ) := Fintype.piFinset (fun j => Finset.Icc (L j) (U j))
  have hmaps : ∀ p ∈ S, proj p ∈ B := by
    intro p hp
    obtain ⟨y, hy_ball, _, _, hy_box⟩ := hS p hp
    rw [Fintype.mem_piFinset]
    intro j
    let i := i0.succAbove j
    have hyz : |y.ofLp i - z0.ofLp i| ≤ t := by
      have h1 := PiLp.norm_apply_le (y - z0) i
      rw [PiLp.sub_apply, Real.norm_eq_abs] at h1
      exact h1.trans hy_ball
    have hpy : |a * (p i : ℝ) - y.ofLp i| < a := by
      rw [abs_sub_comm]; exact hy_box i
    have hpz : |a * (p i : ℝ) - z0.ofLp i| < a + t := by
      calc |a * (p i : ℝ) - z0.ofLp i|
          = |(a * (p i : ℝ) - y.ofLp i) + (y.ofLp i - z0.ofLp i)| := by ring_nf
        _ ≤ |a * (p i : ℝ) - y.ofLp i| + |y.ofLp i - z0.ofLp i| := abs_add_le _ _
        _ < a + t := by linarith
    have hpz_div : |(p i : ℝ) - z0.ofLp i / a| < 1 + t / a := by
      have h1 : |a * ((p i : ℝ) - z0.ofLp i / a)| < a * (1 + t / a) := by
        have hl : a * ((p i : ℝ) - z0.ofLp i / a) = a * (p i : ℝ) - z0.ofLp i := by
          field_simp [ha.ne']
        have hr : a * (1 + t / a) = a + t := by field_simp [ha.ne']
        rw [hl, hr]; exact hpz
      rw [abs_mul, abs_of_pos ha] at h1
      exact lt_of_mul_lt_mul_left h1 ha.le
    rw [abs_lt] at hpz_div
    rw [Finset.mem_Icc]
    have h1 : (L j : ℝ) ≤ (p i : ℝ) := by
      have hfl := Int.floor_le (z0.ofLp i / a - (1 + t / a))
      change (⌊z0.ofLp i / a - (1 + t / a)⌋ : ℝ) ≤ (p i : ℝ)
      linarith
    have h2 : (p i : ℝ) ≤ (U j : ℝ) := by
      have hfl := Int.lt_floor_add_one (z0.ofLp i / a + (1 + t / a))
      change (p i : ℝ) ≤ ((⌊z0.ofLp i / a + (1 + t / a)⌋ + 1 : ℤ) : ℝ)
      push_cast; linarith
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hfib : ∀ q ∈ B, (S.filter (fun p => proj p = q)).card ≤ 2 * M_fib + 1 := by
    intro q _
    by_cases hne : (S.filter (fun p => proj p = q)).Nonempty
    · obtain ⟨p0, hp0⟩ := hne
      have hp0_S : p0 ∈ S := (Finset.mem_filter.mp hp0).1
      have hp0_q : proj p0 = q := (Finset.mem_filter.mp hp0).2
      have hinner_bd : ∀ p ∈ S,
          c - ((κ : ℝ) + ((m + 1 : ℕ) : ℝ)) * a ≤ inner ℝ u (a • latticePt (m + 1) p) ∧
          inner ℝ u (a • latticePt (m + 1) p) ≤ c + ((m + 1 : ℕ) : ℝ) * a := by
        intro p hp
        obtain ⟨y, _, hlo, hhi, hbox⟩ := hS p hp
        have hnorm_diff : ‖a • latticePt (m + 1) p - y‖ ≤ ((m + 1 : ℕ) : ℝ) * a := by
          have h1 : ∀ i : Fin (m + 1), |(a⁻¹ • (a • latticePt (m + 1) p - y)).ofLp i| ≤ 1 := by
            intro i
            rw [PiLp.smul_apply, PiLp.sub_apply, PiLp.smul_apply, latticePt_apply,
              smul_eq_mul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr ha),
              inv_mul_le_iff₀ ha, mul_one, abs_sub_comm]
            exact (hbox i).le
          have hn := norm_le_dim_of_abs_le_one (by omega : 1 ≤ m + 1) h1
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), inv_mul_le_iff₀ ha] at hn
          linarith
        have hcs : |inner ℝ u (a • latticePt (m + 1) p) - inner ℝ u y| ≤ ((m + 1 : ℕ) : ℝ) * a := by
          rw [← inner_sub_right]
          calc |inner ℝ u (a • latticePt (m + 1) p - y)|
              ≤ ‖u‖ * ‖a • latticePt (m + 1) p - y‖ := abs_real_inner_le_norm _ _
            _ = ‖a • latticePt (m + 1) p - y‖ := by rw [hu, one_mul]
            _ ≤ ((m + 1 : ℕ) : ℝ) * a := hnorm_diff
        rw [abs_le] at hcs
        exact ⟨by linarith, by linarith⟩
      have hcoord_diff : ∀ p ∈ S.filter (fun p => proj p = q),
          p i0 ∈ Finset.Icc (p0 i0 - (M_fib : ℤ)) (p0 i0 + (M_fib : ℤ)) := by
        intro p hp
        have hp_S : p ∈ S := (Finset.mem_filter.mp hp).1
        have hp_q : proj p = q := (Finset.mem_filter.mp hp).2
        have hother : ∀ i : Fin (m + 1), i ≠ i0 → p i = p0 i := by
          intro i hi
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
          have h1 : proj p j = proj p0 j := by rw [hp_q, hp0_q]
          exact h1
        have hdiff_inner : inner ℝ u (a • latticePt (m + 1) p) - inner ℝ u (a • latticePt (m + 1) p0) =
            a * ((p i0 : ℝ) - (p0 i0 : ℝ)) * u.ofLp i0 := by
          rw [← inner_sub_right, PiLp.inner_apply]
          have hzero : ∀ i ∈ Finset.univ, i ≠ i0 →
              inner ℝ (u.ofLp i) ((a • latticePt (m + 1) p - a • latticePt (m + 1) p0).ofLp i) = 0 := by
            intro i _ hi
            simp [PiLp.sub_apply, PiLp.smul_apply, latticePt_apply, hother i hi]
          rw [Finset.sum_eq_single i0 hzero (fun h => absurd (Finset.mem_univ i0) h)]
          simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, PiLp.smul_apply,
            latticePt_apply, smul_eq_mul]
          ring
        have hbd1 := hinner_bd p hp_S
        have hbd0 := hinner_bd p0 hp0_S
        have habs_inner : |a * ((p i0 : ℝ) - (p0 i0 : ℝ)) * u.ofLp i0| ≤
            ((κ : ℝ) + 2 * ((m + 1 : ℕ) : ℝ)) * a := by
          rw [← hdiff_inner, abs_le]
          constructor <;> linarith
        rw [abs_mul, abs_mul, abs_of_pos ha] at habs_inner
        have hdiv_a : |(p i0 : ℝ) - (p0 i0 : ℝ)| * |u.ofLp i0| ≤ (κ : ℝ) + 2 * ((m + 1 : ℕ) : ℝ) := by
          nlinarith
        have hstep : |(p i0 : ℝ) - (p0 i0 : ℝ)| * ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤
            (κ : ℝ) + 2 * ((m + 1 : ℕ) : ℝ) :=
          (mul_le_mul_of_nonneg_left hi0 (abs_nonneg _)).trans hdiv_a
        have hstep2 : |(p i0 : ℝ) - (p0 i0 : ℝ)| ≤ (M_fib : ℝ) := by
          have hdpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
          have hmul := mul_le_mul_of_nonneg_right hstep hdpos.le
          have hl : |(p i0 : ℝ) - (p0 i0 : ℝ)| * ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) =
              |(p i0 : ℝ) - (p0 i0 : ℝ)| := by field_simp [hdpos.ne']
          rw [hl] at hmul
          have hr : ((κ : ℝ) + 2 * ((m + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) = (M_fib : ℝ) := by
            simp only [M_fib]; push_cast; ring
          linarith
        rw [abs_le] at hstep2
        rw [Finset.mem_Icc]
        exact ⟨by exact_mod_cast (by linarith : (p0 i0 : ℝ) - (M_fib : ℝ) ≤ (p i0 : ℝ)),
               by exact_mod_cast (by linarith : (p i0 : ℝ) ≤ (p0 i0 : ℝ) + (M_fib : ℝ))⟩
      have hinj : Set.InjOn (fun p : Fin (m + 1) → ℤ => p i0)
          (S.filter (fun p => proj p = q) : Set (Fin (m + 1) → ℤ)) := by
        intro p1 hp1 p2 hp2 heq
        funext i
        by_cases hi : i = i0
        · rw [hi]; exact heq
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
          have h1 : proj p1 j = q j := congrFun (Finset.mem_filter.mp hp1).2 j
          have h2 : proj p2 j = q j := congrFun (Finset.mem_filter.mp hp2).2 j
          exact h1.trans h2.symm
      calc (S.filter (fun p => proj p = q)).card
          ≤ (Finset.Icc (p0 i0 - (M_fib : ℤ)) (p0 i0 + (M_fib : ℤ))).card :=
            Finset.card_le_card_of_injOn (fun p => p i0) hcoord_diff hinj
        _ = 2 * M_fib + 1 := by
            rw [Int.card_Icc]
            have h1 : p0 i0 + (M_fib : ℤ) + 1 - (p0 i0 - (M_fib : ℤ)) = ((2 * M_fib + 1 : ℕ) : ℤ) := by
              push_cast; ring
            rw [h1, Int.toNat_natCast]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  have hB_card : (B.card : ℝ) ≤ (7 * (t / a)) ^ m := by
    rw [show B.card = ∏ j : Fin m, (Finset.Icc (L j) (U j)).card from Fintype.card_piFinset _]
    rw [Nat.cast_prod]
    calc ∏ j : Fin m, ((Finset.Icc (L j) (U j)).card : ℝ)
        ≤ ∏ _j : Fin m, (7 * (t / a)) := Finset.prod_le_prod₀ (fun j _ => Nat.cast_nonneg _) (fun j _ => ?_)
      _ = (7 * (t / a)) ^ m := by simp
    have hta : 1 ≤ t / a := (one_le_div ha).mpr hat
    have hLU : L j ≤ U j := by
      have hle : z0.ofLp (i0.succAbove j) / a - (1 + t / a) ≤
          z0.ofLp (i0.succAbove j) / a + (1 + t / a) := by linarith
      have := Int.floor_mono hle
      dsimp only [L, U]; omega
    rw [Int.card_Icc]
    have hnonneg : (0 : ℤ) ≤ U j + 1 - L j := by omega
    have hcast : (((U j + 1 - L j).toNat : ℤ) : ℝ) = ((U j + 1 - L j : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg hnonneg]
    rw [← Int.cast_natCast, hcast]
    simp only [L, U]
    push_cast
    have hfl_U := Int.floor_le (z0.ofLp (i0.succAbove j) / a + (1 + t / a))
    have hfl_L := Int.sub_one_lt_floor (z0.ofLp (i0.succAbove j) / a - (1 + t / a))
    linarith
  have hS_nat : S.card ≤ B.card * (2 * M_fib + 1) := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ q ∈ B, (S.filter (fun p => proj p = q)).card
        ≤ ∑ _q ∈ B, (2 * M_fib + 1) := Finset.sum_le_sum hfib
      _ = B.card * (2 * M_fib + 1) := by simp
  have hS_real : (S.card : ℝ) ≤ (B.card : ℝ) * ((2 * M_fib + 1 : ℕ) : ℝ) := by
    exact_mod_cast hS_nat
  calc (S.card : ℝ)
      ≤ (B.card : ℝ) * ((2 * M_fib + 1 : ℕ) : ℝ) := hS_real
    _ ≤ (7 * (t / a)) ^ m * ((2 * M_fib + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hB_card (Nat.cast_nonneg _)
    _ = C_slab * (t / a) ^ (m + 1 - 1) := by
        simp only [C_slab, Nat.add_sub_cancel, mul_pow]; ring

theorem slab_lattice_card_le (d : ℕ) (hd : 1 ≤ d) :
    ∃ C_slab > 0, ∀ (u z0 : Ed d) (c a t : ℝ),
      ‖u‖ = 1 → 0 < a → a ≤ t →
      ∀ (S : Finset (Fin d → ℤ)),
        (∀ p ∈ S, ∃ y : Ed d, ‖y - z0‖ ≤ t ∧
          c - 2 * a ≤ inner ℝ u y ∧ inner ℝ u y ≤ c ∧
          ∀ i : Fin d, |y.ofLp i - a * (p i : ℝ)| < a) →
        (S.card : ℝ) ≤ C_slab * (t / a) ^ (d - 1) := by
  obtain ⟨C_slab, hC, h⟩ := slab_lattice_card_le_width d hd 2
  refine ⟨C_slab, hC, fun u z0 c a t hu ha hat S hS => ?_⟩
  exact h u z0 c a t hu ha hat S (by simpa using hS)

/-! ### Section 2: Point Packing, Polyhedral Regions, and Signed Measure Setup -/

def PolyRegion (d K : ℕ) (u : Fin K → Ed d) (c : Fin K → ℝ) (closed : Fin K → Bool) : Set (Ed d) :=
  {y | ∀ l, if closed l then inner ℝ (u l) y ≤ c l else inner ℝ (u l) y < c l}

lemma measurableSet_polyRegion (d K : ℕ) (u : Fin K → Ed d) (c : Fin K → ℝ)
    (closed : Fin K → Bool) : MeasurableSet (PolyRegion d K u c closed) := by
  have heq : PolyRegion d K u c closed =
      ⋂ l : Fin K, {y : Ed d | if closed l then inner ℝ (u l) y ≤ c l else inner ℝ (u l) y < c l} := by
    ext y; simp [PolyRegion]
  rw [heq]
  refine MeasurableSet.iInter fun l => ?_
  have hcont : Continuous (fun y : Ed d => inner ℝ (u l) y) := continuous_const.inner continuous_id
  cases hc : closed l
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (isOpen_lt hcont continuous_const).measurableSet
  · simp only [↓reduceIte]
    exact (isClosed_le hcont continuous_const).measurableSet

def eucSigned (d M : ℕ) (pts : Fin M → Ed d) (ρ : ℝ) (S : Set (Ed d)) (f : Ed d → ℝ) : ℝ :=
  letI := Classical.decPred (fun p : Fin M => pts p ∈ S)
  (∑ p ∈ Finset.univ.filter (fun p => pts p ∈ S), f (pts p)) - ρ * ∫ y in S, f y

def CoarseCountHyp (d M : ℕ) (pts : Fin M → Ed d) (ρ R_dom R_max C12 : ℝ) : Prop :=
  ∀ (z0 : Ed d) (t B : ℝ), 1 ≤ t → t ≤ R_max → ‖z0‖ + 2 * t ≤ R_dom → 0 ≤ B →
    ∀ (φ : Ed d → ℝ), ContDiff ℝ 2 φ →
      (∀ x, 2 * t < ‖x - z0‖ → φ x = 0) →
      (∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k φ x‖ ≤ B * t ^ (-(k : ℤ))) →
      |eucSigned d M pts ρ Set.univ φ| ≤ C12 * B * t ^ (d - 1)

lemma eucSigned_zero (d M : ℕ) (pts : Fin M → Ed d) (ρ : ℝ) (S : Set (Ed d)) :
    eucSigned d M pts ρ S (fun _ => 0) = 0 := by
  simp [eucSigned]

lemma eucSigned_congr {d M : ℕ} {pts : Fin M → Ed d} {ρ : ℝ} {S : Set (Ed d)}
    {f g : Ed d → ℝ} (hS : MeasurableSet S) (hfg : ∀ x ∈ S, f x = g x) :
    eucSigned d M pts ρ S f = eucSigned d M pts ρ S g := by
  classical
  unfold eucSigned
  have hsum : ∑ p ∈ Finset.univ.filter (fun p => pts p ∈ S), f (pts p) =
      ∑ p ∈ Finset.univ.filter (fun p => pts p ∈ S), g (pts p) :=
    Finset.sum_congr rfl fun p hp => hfg (pts p) (Finset.mem_filter.mp hp).2
  have hint : ∫ y in S, f y = ∫ y in S, g y := setIntegral_congr_fun hS hfg
  rw [hsum, hint]

lemma eucSigned_add {d M : ℕ} {pts : Fin M → Ed d} {ρ : ℝ} {S : Set (Ed d)}
    {f g : Ed d → ℝ} (hf : IntegrableOn f S volume) (hg : IntegrableOn g S volume) :
    eucSigned d M pts ρ S (fun x => f x + g x) =
      eucSigned d M pts ρ S f + eucSigned d M pts ρ S g := by
  classical
  unfold eucSigned
  rw [Finset.sum_add_distrib, integral_add hf hg]; ring

lemma eucSigned_sub {d M : ℕ} {pts : Fin M → Ed d} {ρ : ℝ} {S : Set (Ed d)}
    {f g : Ed d → ℝ} (hf : IntegrableOn f S volume) (hg : IntegrableOn g S volume) :
    eucSigned d M pts ρ S (fun x => f x - g x) =
      eucSigned d M pts ρ S f - eucSigned d M pts ρ S g := by
  classical
  unfold eucSigned
  rw [Finset.sum_sub_distrib, integral_sub hf hg]; ring

lemma eucSigned_finset_sum {d M : ℕ} {pts : Fin M → Ed d} {ρ : ℝ} {S : Set (Ed d)}
    {ι : Type*} (I : Finset ι) (f : ι → Ed d → ℝ)
    (hf : ∀ i ∈ I, IntegrableOn (f i) S volume) :
    eucSigned d M pts ρ S (fun x => ∑ i ∈ I, f i x) =
      ∑ i ∈ I, eucSigned d M pts ρ S (f i) := by
  classical
  unfold eucSigned
  rw [Finset.sum_comm, integral_finsetSum I hf, Finset.mul_sum, Finset.sum_sub_distrib]

theorem separated_ball_card_le {d M : ℕ} {pts : Fin M → Ed d} {c_sep : ℝ}
    (hc : 0 < c_sep) (hsep : ∀ p q : Fin M, p ≠ q → c_sep ≤ ‖pts p - pts q‖)
    (z0 : Ed d) {r : ℝ} (hr : 0 < r) :
    ((Finset.univ.filter (fun p => ‖pts p - z0‖ ≤ r)).card : ℝ) ≤
      ((2 * r + c_sep) / c_sep) ^ d := by
  let S := Finset.univ.filter (fun p : Fin M => ‖pts p - z0‖ ≤ r)
  cases d with
  | zero =>
    simp only [pow_zero]
    have hcard : S.card ≤ 1 := Finset.card_le_one.mpr fun p _ q _ => by
      by_contra hne
      have h1 := hsep p q hne
      have h0 : ‖pts p - pts q‖ = 0 := by
        rw [Subsingleton.elim (pts p) (pts q), sub_self, norm_zero]
      linarith
    exact_mod_cast hcard
  | succ m =>
    have : Nontrivial (Ed (m + 1)) :=
      ⟨⟨0, EuclideanSpace.single 0 1, fun h => by
        have h0 := congrArg (fun x : Ed (m + 1) => x.ofLp 0) h
        simp [EuclideanSpace.single] at h0⟩⟩
    have hdisj : (S : Set (Fin M)).PairwiseDisjoint (fun p => Metric.ball (pts p) (c_sep / 2)) := by
      intro p _ q _ hpq
      change Disjoint _ _
      rw [Set.disjoint_left]
      intro x hxp hxq
      rw [Metric.mem_ball] at hxp hxq
      have htri : dist (pts p) (pts q) < c_sep := by
        calc dist (pts p) (pts q)
            ≤ dist (pts p) x + dist x (pts q) := dist_triangle _ _ _
          _ = dist x (pts p) + dist x (pts q) := by rw [dist_comm]
          _ < c_sep / 2 + c_sep / 2 := by linarith
          _ = c_sep := by ring
      rw [dist_eq_norm] at htri
      linarith [hsep p q hpq]
    have hsub : (⋃ p ∈ S, Metric.ball (pts p) (c_sep / 2)) ⊆ Metric.ball z0 (r + c_sep / 2) := by
      intro x hx
      simp only [Set.mem_iUnion, Metric.mem_ball] at hx ⊢
      obtain ⟨p, hp, hxp⟩ := hx
      have hpz : dist (pts p) z0 ≤ r := by
        rw [dist_eq_norm]; exact (Finset.mem_filter.mp hp).2
      calc dist x z0 ≤ dist x (pts p) + dist (pts p) z0 := dist_triangle _ _ _
        _ < c_sep / 2 + r := by linarith
        _ = r + c_sep / 2 := by ring
    have hvol_union : ∑ p ∈ S, volume (Metric.ball (pts p) (c_sep / 2)) ≤
        volume (Metric.ball z0 (r + c_sep / 2)) := by
      rw [← measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)]
      exact measure_mono hsub
    have hball_p : ∀ p : Fin M, volume (Metric.ball (pts p) (c_sep / 2)) =
        ENNReal.ofReal ((c_sep / 2) ^ (m + 1)) * volume (Metric.ball (0 : Ed (m + 1)) 1) := by
      intro p
      rw [Measure.addHaar_ball volume (pts p) (by positivity : 0 ≤ c_sep / 2),
        finrank_euclideanSpace_fin]
    have hball_z : volume (Metric.ball z0 (r + c_sep / 2)) =
        ENNReal.ofReal ((r + c_sep / 2) ^ (m + 1)) * volume (Metric.ball (0 : Ed (m + 1)) 1) := by
      rw [Measure.addHaar_ball volume z0 (by positivity : 0 ≤ r + c_sep / 2),
        finrank_euclideanSpace_fin]
    simp_rw [hball_p] at hvol_union
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hball_z] at hvol_union
    have hunit_pos : (0 : ℝ≥0∞) < volume (Metric.ball (0 : Ed (m + 1)) 1) :=
      measure_ball_pos volume 0 zero_lt_one
    have hunit_top : volume (Metric.ball (0 : Ed (m + 1)) 1) ≠ ⊤ := measure_ball_lt_top.ne
    have hcancel := (ENNReal.mul_le_mul_iff_left hunit_pos.ne' hunit_top).mp hvol_union
    have hreal : (S.card : ℝ) * (c_sep / 2) ^ (m + 1) ≤ (r + c_sep / 2) ^ (m + 1) := by
      have hl : (S.card : ℝ≥0∞) * ENNReal.ofReal ((c_sep / 2) ^ (m + 1)) =
          ENNReal.ofReal ((S.card : ℝ) * (c_sep / 2) ^ (m + 1)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      rw [hl] at hcancel
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcancel
    have hdiv : (S.card : ℝ) ≤ (r + c_sep / 2) ^ (m + 1) / (c_sep / 2) ^ (m + 1) :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < (c_sep / 2) ^ (m + 1))).mpr hreal
    rw [← div_pow] at hdiv
    have hrat : (r + c_sep / 2) / (c_sep / 2) = (2 * r + c_sep) / c_sep := by
      field_simp [hc.ne']
    rwa [hrat] at hdiv

/-! ### Section 3: Truncated Count Bound (eq. 13) and Polyhedral Box Count -/

private lemma exists_dyadic_scale {t : ℝ} (ht : 1 ≤ t) :
    ∃ J : ℕ, (2 : ℝ) ^ J ≤ t ∧ t < (2 : ℝ) ^ (J + 1) := by
  have hex : ∃ n : ℕ, t < (2 : ℝ) ^ n := by
    obtain ⟨n, hn⟩ := exists_nat_gt t
    refine ⟨n, hn.trans_le ?_⟩
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  let n0 := Nat.find hex
  have hn0 : t < (2 : ℝ) ^ n0 := Nat.find_spec hex
  have hn0_pos : 0 < n0 := by
    by_contra h0
    have : n0 = 0 := by omega
    rw [this, pow_zero] at hn0
    linarith
  refine ⟨n0 - 1, ?_, by rwa [Nat.sub_add_cancel hn0_pos]⟩
  by_contra hlt
  push Not at hlt
  exact Nat.find_min hex (by omega : n0 - 1 < n0) hlt

private lemma unitCube_volume_eq_one (d : ℕ) (p : Fin d → ℤ) :
    volume {x : Ed d | ∀ i : Fin d, (p i : ℝ) ≤ x.ofLp i ∧ x.ofLp i ≤ (p i : ℝ) + 1} = 1 := by
  let e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin d)
  let box : Set (Fin d → ℝ) := Set.univ.pi fun i => Set.Icc (p i : ℝ) ((p i : ℝ) + 1)
  have hpre : e ⁻¹' {x : Ed d | ∀ i : Fin d, (p i : ℝ) ≤ x.ofLp i ∧ x.ofLp i ≤ (p i : ℝ) + 1} = box := by
    ext f; simp [e, box, Set.mem_Icc, Pi.le_def, forall_and]
  have hmeas : MeasurableSet {x : Ed d | ∀ i : Fin d, (p i : ℝ) ≤ x.ofLp i ∧ x.ofLp i ≤ (p i : ℝ) + 1} := by
    have heq : {x : Ed d | ∀ i : Fin d, (p i : ℝ) ≤ x.ofLp i ∧ x.ofLp i ≤ (p i : ℝ) + 1} =
        ⋂ i : Fin d, {x : Ed d | (p i : ℝ) ≤ x.ofLp i} ∩ {x : Ed d | x.ofLp i ≤ (p i : ℝ) + 1} := by
      ext x; simp
    rw [heq]
    refine MeasurableSet.iInter fun i =>
      (isClosed_le continuous_const (edCoord d i).continuous).measurableSet.inter
        (isClosed_le (edCoord d i).continuous continuous_const).measurableSet
  rw [← hmp.measure_preimage hmeas.nullMeasurableSet, hpre]
  simp only [box, volume_pi_pi, Real.volume_Icc, add_sub_cancel_left,
    ENNReal.ofReal_one, Finset.prod_const_one]

private lemma exists_step_deriv_bound :
    ∃ (θ : ℝ → ℝ) (M_θ : ℝ), 1 ≤ M_θ ∧
      ContDiff ℝ (⊤ : ℕ∞) θ ∧
      (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) ∧
      (∀ t ≤ 0, θ t = 0) ∧
      (∀ t ≥ 1, θ t = 1) ∧
      (∀ k ≤ 2, ∀ t, ‖iteratedFDeriv ℝ k θ t‖ ≤ M_θ) := by
  obtain ⟨θ, hθ_s, hθ_01, hθ_0, hθ_1⟩ := exists_smooth_step
  have hexM : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖iteratedFDeriv ℝ k θ t‖ ≤ M := by
    intro k
    have hcont : Continuous (iteratedFDeriv ℝ k θ) := hθ_s.continuous_iteratedFDeriv (by simp)
    obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨max M0 1, by positivity, fun t => ?_⟩
    by_cases ht : t ∈ Set.Icc (-1 : ℝ) 2
    · exact (hM0 t ht).trans (le_max_left _ _)
    · rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
      cases k with
      | zero =>
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (hθ_01 t).1]
        exact (hθ_01 t).2.trans (le_max_right _ _)
      | succ k' =>
        rcases ht with hlt | hgt
        · have hev : θ =ᶠ[𝓝 t] 0 := by
            filter_upwards [gt_mem_nhds hlt] with s hs
            exact hθ_0 s (by linarith)
          rw [iteratedFDeriv_eq_zero_of_eventuallyEq_zero hev (k' + 1), norm_zero]
          positivity
        · have hev : θ =ᶠ[𝓝 t] (fun _ => (1 : ℝ)) := by
            filter_upwards [lt_mem_nhds hgt] with s hs
            exact hθ_1 s (by linarith)
          rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev (k' + 1)).eq_of_nhds,
            iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k'), Pi.zero_apply, norm_zero]
          positivity
  choose Mk hMk0 hMk using hexM
  let M_θ : ℝ := max 1 (max (Mk 0) (max (Mk 1) (Mk 2)))
  refine ⟨θ, M_θ, le_max_left _ _, hθ_s, hθ_01, hθ_0, hθ_1, fun k hk t => ?_⟩
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · exact (hMk 0 t).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hMk 1 t).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  · exact (hMk 2 t).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))

private lemma norm_iteratedFDeriv_step_le {d : ℕ} {θ : ℝ → ℝ} {M_θ : ℝ}
    (hθ_s : ContDiff ℝ (⊤ : ℕ∞) θ) (hθ_bd : ∀ k ≤ 2, ∀ s, ‖iteratedFDeriv ℝ k θ s‖ ≤ M_θ)
    (hM_θ : 0 ≤ M_θ) {u : Ed d} (hu : ‖u‖ = 1) (c : ℝ) {a : ℝ} (ha : 0 < a)
    {k : ℕ} (hk : k ≤ 2) (x : Ed d) :
    ‖iteratedFDeriv ℝ k (fun y : Ed d => θ ((c - inner ℝ u y) / a)) x‖ ≤
      M_θ * a ^ (-(k : ℤ)) := by
  let L : Ed d →L[ℝ] ℝ := (-a⁻¹) • innerSL ℝ u
  have hL_norm : ‖L‖ ≤ a⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr ha.le) fun v => ?_
    simp only [L, smul_apply, innerSL_apply_apply, smul_eq_mul,
      Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr ha)]
    calc a⁻¹ * |inner ℝ u v| ≤ a⁻¹ * (‖u‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u v) (inv_nonneg.mpr ha.le)
      _ = a⁻¹ * ‖v‖ := by rw [hu, one_mul]
  have hfun : (fun y : Ed d => θ ((c - inner ℝ u y) / a)) = fun y => θ (L y + c / a) := by
    funext y
    congr 1
    simp only [L, smul_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [ha.ne']
    ring
  rw [hfun]
  have hcomp := norm_iteratedFDeriv_comp_affine_le_of_le (hθ_s.of_le (by simp : ((2 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞)))
    L (c / a) hk x
  have hpow : (a⁻¹) ^ k = a ^ (-(k : ℤ)) := by rw [zpow_neg, zpow_natCast, inv_pow]
  calc ‖iteratedFDeriv ℝ k (fun y => θ (L y + c / a)) x‖
      ≤ ‖iteratedFDeriv ℝ k θ (L x + c / a)‖ * ‖L‖ ^ k := hcomp
    _ ≤ M_θ * (a⁻¹) ^ k := mul_le_mul (hθ_bd k hk _)
        (pow_le_pow_left₀ (norm_nonneg _) hL_norm k) (by positivity) hM_θ
    _ = M_θ * a ^ (-(k : ℤ)) := by rw [hpow]

lemma norm_iteratedFDeriv_pou_bump_le {d : ℕ} (hd : 1 ≤ d)
    {φ : Ed d → ℝ} {C_pou : ℝ} (hC_pou : 0 ≤ C_pou)
    (hφ_s : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_bd : ∀ k ≤ 2, ∀ y, ‖iteratedFDeriv ℝ k φ y‖ ≤ C_pou)
    {a : ℝ} (ha : 0 < a) (p : Fin d → ℤ) {k : ℕ} (hk : k ≤ 2) (x : Ed d) :
    let a_s := a / (d : ℝ)
    ‖iteratedFDeriv ℝ k (fun y : Ed d => φ (a_s⁻¹ • (y - a_s • latticePt d p))) x‖ ≤
      (C_pou * (d : ℝ) ^ 2) * a ^ (-(k : ℤ)) := by
  intro a_s
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have has_pos : 0 < a_s := div_pos ha hd_pos
  let L : Ed d →L[ℝ] Ed d := a_s⁻¹ • ContinuousLinearMap.id ℝ (Ed d)
  have hfun : (fun y : Ed d => φ (a_s⁻¹ • (y - a_s • latticePt d p))) =
      fun y => φ (L y + (-latticePt d p)) := by
    funext y
    congr 1
    simp only [L, smul_apply, ContinuousLinearMap.id_apply]
    rw [smul_sub, smul_smul, inv_mul_cancel₀ has_pos.ne', one_smul, sub_eq_add_neg]
  rw [hfun]
  have hL_norm : ‖L‖ ≤ a_s⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr has_pos.le) fun v => by
      simp [L, norm_smul, abs_of_pos has_pos]
  have hcomp := norm_iteratedFDeriv_comp_affine_le_of_le
    (hφ_s.of_le (by simp : ((2 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))) L (-latticePt d p) hk x
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hpow_d : (d : ℝ) ^ k ≤ (d : ℝ) ^ 2 := pow_le_pow_right₀ hd1 hk
  have hpow_as : (a_s⁻¹) ^ k = (d : ℝ) ^ k * a ^ (-(k : ℤ)) := by
    simp only [a_s, zpow_neg, zpow_natCast]
    rw [inv_div, div_pow, div_eq_mul_inv]
  calc ‖iteratedFDeriv ℝ k (fun y => φ (L y + -latticePt d p)) x‖
      ≤ ‖iteratedFDeriv ℝ k φ (L x + -latticePt d p)‖ * ‖L‖ ^ k := hcomp
    _ ≤ C_pou * (a_s⁻¹) ^ k := mul_le_mul (hφ_bd k hk _)
        (pow_le_pow_left₀ (norm_nonneg _) hL_norm k) (by positivity) hC_pou
    _ = C_pou * ((d : ℝ) ^ k * a ^ (-(k : ℤ))) := by rw [hpow_as]
    _ ≤ (C_pou * (d : ℝ) ^ 2) * a ^ (-(k : ℤ)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpow_d (zpow_nonneg ha.le _)) hC_pou

lemma pou_bump_eq_zero_of_norm_gt {d : ℕ} (hd : 1 ≤ d)
    {φ : Ed d → ℝ} (hφ_supp : ∀ y, (∃ i : Fin d, 1 ≤ |y.ofLp i|) → φ y = 0)
    {a : ℝ} (ha : 0 < a) (p : Fin d → ℤ) {x : Ed d}
    (hx : a < ‖x - (a / (d : ℝ)) • latticePt d p‖) :
    φ ((a / (d : ℝ))⁻¹ • (x - (a / (d : ℝ)) • latticePt d p)) = 0 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have has_pos : 0 < a / (d : ℝ) := div_pos ha hd_pos
  have hx' : (d : ℝ) * (a / (d : ℝ)) < ‖x - (a / (d : ℝ)) • latticePt d p‖ := by
    rwa [mul_div_cancel₀ _ hd_pos.ne']
  obtain ⟨i, hi⟩ := exists_abs_gt_of_dim_lt_norm hd has_pos hx'
  apply hφ_supp
  refine ⟨i, ?_⟩
  rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr has_pos),
    inv_mul_eq_div, one_le_div has_pos]
  exact hi.le

lemma continuous_integrable_of_ball_supp {d : ℕ} {f : Ed d → ℝ}
    (hf : Continuous f) (z0 : Ed d) (r : ℝ) (hsupp : ∀ x, r < ‖x - z0‖ → f x = 0) :
    Integrable f volume := by
  refine hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z0 r) fun x hx => ?_)
  rw [Metric.mem_closedBall, dist_eq_norm]
  by_contra hlt
  push Not at hlt
  exact hx (hsupp x hlt)

theorem truncated_count_bound (d : ℕ) (hd : 2 ≤ d) (K : ℕ)
    {c_sep ρ C12 : ℝ} (hc_sep : 0 < c_sep) (hρ : 0 < ρ) (hC12 : 0 < C12) :
    ∃ C13 > 0, ∀ (M : ℕ) (pts : Fin M → Ed d),
      (∀ p q : Fin M, p ≠ q → c_sep ≤ ‖pts p - pts q‖) →
      ∀ (R_dom R_max : ℝ), 1 ≤ R_max →
      CoarseCountHyp d M pts ρ R_dom R_max C12 →
      ∀ (u : Fin K → Ed d), (∀ l, ‖u l‖ = 1) →
      ∀ (c : Fin K → ℝ) (closed : Fin K → Bool)
        (z0 : Ed d) (t B : ℝ), 1 ≤ t → t ≤ R_max → ‖z0‖ + 4 * t ≤ R_dom → 0 ≤ B →
      ∀ (ψ : Ed d → ℝ),
        ContDiff ℝ 2 ψ →
        (∀ x, t < ‖x - z0‖ → ψ x = 0) →
        (∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k ψ x‖ ≤ B * t ^ (-(k : ℤ))) →
        |eucSigned d M pts ρ (PolyRegion d K u c closed) ψ| ≤
          C13 * B * t ^ (d - 1) * Real.log (2 * t) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨θ, M_θ, hM_θ_ge1, hθ_s, hθ_01, hθ_0, hθ_1, hθ_bd⟩ := exists_step_deriv_bound
  obtain ⟨φ, C_pou, hC_pou_pos, hφ_s, _, hφ_supp, hφ_bd, hφ_cover⟩ := exists_smooth_pou d hd1
  obtain ⟨C_slab_2d, hC_slab_2d_pos, h_slab_2d⟩ := slab_lattice_card_le_width d hd1 (2 * d)
  obtain ⟨C_slab_2, hC_slab_2_pos, h_slab_2⟩ := slab_lattice_card_le d hd1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C_top : ℝ := C12 * (4 * (4 * (4 * M_θ)) ^ K)
  let C_mid_H : ℝ := 64 * ((4 * (2 * M_θ)) ^ K * (4 * (2 * M_θ)) ^ K) * (2 * M_θ)
  let C_mid_prod : ℝ := 4 * (C_pou * (d : ℝ) ^ 2) * C_mid_H
  let C_mid_layer : ℝ := C_slab_2d * (d : ℝ) ^ (d - 1) * (C12 * C_mid_prod)
  let C_fine : ℝ := (K : ℝ) * C_slab_2 * (((2 * (d : ℝ) + c_sep) / c_sep) ^ d + ρ)
  let C13 : ℝ := (C_top + (K : ℝ) * C_mid_layer + C_fine) / Real.log 2
  have hC13_pos : 0 < C13 := by
    have hCtop_pos : 0 < C_top := by positivity
    have hCmid_nn : 0 ≤ (K : ℝ) * C_mid_layer := by positivity
    have hCfine_nn : 0 ≤ C_fine := by positivity
    exact div_pos (by linarith) hlog2_pos
  refine ⟨C13, hC13_pos, fun M pts hsep R_dom R_max _hR_max hCoarse u hu c closed z0 t B ht1 htR hdom hB ψ hψ_s hψ_supp hψ_bd => ?_⟩
  have ht_pos : 0 < t := by linarith
  have hlog2t_ge : Real.log 2 ≤ Real.log (2 * t) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlog2t_pos : 0 < Real.log (2 * t) := lt_of_lt_of_le hlog2_pos hlog2t_ge
  let P := PolyRegion d K u c closed
  have hP_meas : MeasurableSet P := measurableSet_polyRegion d K u c closed
  let stepFn : ℝ → Fin K → Ed d → ℝ := fun a l y => θ ((c l - inner ℝ (u l) y) / a)
  let chi : ℝ → Ed d → ℝ := fun a y => ∏ l : Fin K, stepFn a l y
  have hstep_s : ∀ a > 0, ∀ l : Fin K, ContDiff ℝ 2 (stepFn a l) := fun a _ l =>
    (hθ_s.of_le (by simp : ((2 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp
      ((contDiff_const.sub ((innerSL ℝ (u l)).contDiff)).div_const a)
  have hstep_bd : ∀ a > 0, ∀ l : Fin K, ∀ k ≤ 2, ∀ x,
      ‖iteratedFDeriv ℝ k (stepFn a l) x‖ ≤ M_θ * a ^ (-(k : ℤ)) := fun a ha l k hk x =>
    norm_iteratedFDeriv_step_le hθ_s hθ_bd (by linarith) (hu l) (c l) ha hk x
  have hchi_s : ∀ a > 0, ContDiff ℝ 2 (chi a) := fun a ha =>
    contDiff_prod fun l _ => hstep_s a ha l
  have hchi_01 : ∀ a > 0, ∀ y, 0 ≤ chi a y ∧ chi a y ≤ 1 := fun a _ y =>
    ⟨Finset.prod_nonneg fun l _ => (hθ_01 _).1,
     Finset.prod_le_one₀ (fun l _ => (hθ_01 _).1) (fun l _ => (hθ_01 _).2)⟩
  have hchi_psi_int : ∀ a > 0, Integrable (fun y => chi a y * ψ y) volume := fun a ha =>
    continuous_integrable_of_ball_supp ((hchi_s a ha).continuous.mul hψ_s.continuous) z0 t
      (fun x hx => by simp [hψ_supp x hx])
  obtain ⟨J, h2J_le, ht_lt_2J1⟩ := exists_dyadic_scale ht1
  let aSeq : ℕ → ℝ := fun j => (2 : ℝ) ^ j
  have ha_pos : ∀ j, 0 < aSeq j := fun j => by simp only [aSeq]; positivity
  have ha_ge1 : ∀ j, 1 ≤ aSeq j := fun j => by simp only [aSeq]; exact one_le_pow₀ (by norm_num)
  have ha_le_t : ∀ j ≤ J, aSeq j ≤ t := fun j hj =>
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj).trans h2J_le
  -- Telescoping identity
  have hteles : eucSigned d M pts ρ P ψ =
      eucSigned d M pts ρ Set.univ (fun y => chi (aSeq J) y * ψ y) +
        (∑ j ∈ Finset.range J,
          eucSigned d M pts ρ Set.univ (fun y => (chi (aSeq j) y - chi (aSeq (j + 1)) y) * ψ y)) +
        (eucSigned d M pts ρ P ψ - eucSigned d M pts ρ Set.univ (fun y => chi (aSeq 0) y * ψ y)) := by
    have hsum_tel : ∑ j ∈ Finset.range J,
        eucSigned d M pts ρ Set.univ (fun y => (chi (aSeq j) y - chi (aSeq (j + 1)) y) * ψ y) =
        eucSigned d M pts ρ Set.univ (fun y => chi (aSeq 0) y * ψ y) -
          eucSigned d M pts ρ Set.univ (fun y => chi (aSeq J) y * ψ y) := by
      have hterm : ∀ j ∈ Finset.range J,
          eucSigned d M pts ρ Set.univ (fun y => (chi (aSeq j) y - chi (aSeq (j + 1)) y) * ψ y) =
            eucSigned d M pts ρ Set.univ (fun y => chi (aSeq j) y * ψ y) -
              eucSigned d M pts ρ Set.univ (fun y => chi (aSeq (j + 1)) y * ψ y) := by
        intro j _
        have hsub_fn : (fun y => (chi (aSeq j) y - chi (aSeq (j + 1)) y) * ψ y) =
            fun y => chi (aSeq j) y * ψ y - chi (aSeq (j + 1)) y * ψ y := by funext y; ring
        rw [hsub_fn]
        exact eucSigned_sub (hchi_psi_int _ (ha_pos j)).integrableOn
          (hchi_psi_int _ (ha_pos (j + 1))).integrableOn
      rw [Finset.sum_congr rfl hterm]
      have hrev := Finset.sum_range_sub' (fun j => eucSigned d M pts ρ Set.univ (fun y => chi (aSeq j) y * ψ y)) J
      exact hrev
    rw [hsum_tel]; ring
  -- Piece A: Top scale j = J
  have hPieceA : |eucSigned d M pts ρ Set.univ (fun y => chi (aSeq J) y * ψ y)| ≤
      C_top * B * t ^ (d - 1) := by
    have haJ_pos : 0 < aSeq J := ha_pos J
    have ht_le_2aJ : t ≤ 2 * aSeq J := by
      have h1 : (2 : ℝ) ^ (J + 1) = 2 * aSeq J := by simp only [aSeq, pow_succ']
      linarith
    have hstep_t : ∀ l ∈ (Finset.univ : Finset (Fin K)), ∀ k ≤ 2, ∀ x,
        ‖iteratedFDeriv ℝ k (stepFn (aSeq J) l) x‖ ≤ (4 * M_θ) * t ^ (-(k : ℤ)) := by
      intro l _ k hk x
      have hinv : aSeq J ^ (-(k : ℤ)) ≤ (2 : ℝ) ^ k * t ^ (-(k : ℤ)) := by
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← div_eq_mul_inv]
        rw [inv_eq_one_div, div_le_div_iff₀ (pow_pos haJ_pos k) (pow_pos ht_pos k)]
        calc 1 * t ^ k = t ^ k := one_mul _
          _ ≤ (2 * aSeq J) ^ k := pow_le_pow_left₀ ht_pos.le ht_le_2aJ k
          _ = 2 ^ k * aSeq J ^ k := mul_pow _ _ _
      have h2k : (2 : ℝ) ^ k ≤ 4 := by
        have : (2 : ℝ) ^ k ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hk
        linarith
      calc ‖iteratedFDeriv ℝ k (stepFn (aSeq J) l) x‖
          ≤ M_θ * aSeq J ^ (-(k : ℤ)) := hstep_bd (aSeq J) haJ_pos l k hk x
        _ ≤ M_θ * ((2 : ℝ) ^ k * t ^ (-(k : ℤ))) :=
            mul_le_mul_of_nonneg_left hinv (by linarith)
        _ ≤ M_θ * (4 * t ^ (-(k : ℤ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h2k (zpow_nonneg ht_pos.le _)) (by linarith)
        _ = (4 * M_θ) * t ^ (-(k : ℤ)) := by ring
    obtain ⟨hchiJ_s, hchiJ_bd⟩ := norm_iteratedFDeriv_finset_prod_scale_le Finset.univ
      (stepFn (aSeq J)) (fun l _ => hstep_s (aSeq J) haJ_pos l) (by linarith : 1 ≤ 4 * M_θ)
      ht_pos hstep_t
    simp only [Finset.card_univ, Fintype.card_fin] at hchiJ_bd
    have hprod_bd : ∀ k ≤ 2, ∀ x,
        ‖iteratedFDeriv ℝ k (fun y => chi (aSeq J) y * ψ y) x‖ ≤
          (4 * (4 * (4 * M_θ)) ^ K * B) * t ^ (-(k : ℤ)) := fun k hk x => by
      have h1 := norm_iteratedFDeriv_mul_scale_le hchiJ_s hψ_s (by positivity) hB ht_pos
        hchiJ_bd hψ_bd hk x
      linarith
    have hsupp_2t : ∀ x, 2 * t < ‖x - z0‖ → chi (aSeq J) x * ψ x = 0 := fun x hx => by
      rw [hψ_supp x (by linarith), mul_zero]
    have hres := hCoarse z0 t (4 * (4 * (4 * M_θ)) ^ K * B) ht1 htR (by linarith) (by positivity)
      (fun y => chi (aSeq J) y * ψ y) (hchiJ_s.mul hψ_s) hsupp_2t hprod_bd
    calc |eucSigned d M pts ρ Set.univ (fun y => chi (aSeq J) y * ψ y)|
        ≤ C12 * (4 * (4 * (4 * M_θ)) ^ K * B) * t ^ (d - 1) := hres
      _ = C_top * B * t ^ (d - 1) := by simp only [C_top]; ring
  -- Piece B: Intermediate dyadic layers j < J
  have hPieceB_layer : ∀ j ∈ Finset.range J,
      |eucSigned d M pts ρ Set.univ (fun y => (chi (aSeq j) y - chi (aSeq (j + 1)) y) * ψ y)| ≤
        (K : ℝ) * C_mid_layer * B * t ^ (d - 1) := by
    intro j hj
    have hj_lt : j < J := Finset.mem_range.mp hj
    let a := aSeq j
    have ha_p : 0 < a := ha_pos j
    have ha_1 : 1 ≤ a := ha_ge1 j
    have ha_t : a ≤ t := ha_le_t j hj_lt.le
    have ha_R : a ≤ R_max := ha_t.trans htR
    have ha2 : aSeq (j + 1) = 2 * a := by simp only [a, aSeq, pow_succ']
    let H : Fin K → Ed d → ℝ := fun l y =>
      (∏ m ∈ Finset.univ.filter (fun m : Fin K => m < l), stepFn a m y) *
        (stepFn a l y - stepFn (2 * a) l y) *
        (∏ m ∈ Finset.univ.filter (fun m : Fin K => l < m), stepFn (2 * a) m y) * ψ y
    have hdecomp : (fun y => (chi a y - chi (aSeq (j + 1)) y) * ψ y) = fun y => ∑ l : Fin K, H l y := by
      funext y
      rw [ha2, fin_prod_sub_prod_eq_sum (fun l => stepFn a l y) (fun l => stepFn (2 * a) l y),
        Finset.sum_mul]
    have hstep_a_bd : ∀ m : Fin K, ∀ k ≤ 2, ∀ x,
        ‖iteratedFDeriv ℝ k (stepFn a m) x‖ ≤ (2 * M_θ) * a ^ (-(k : ℤ)) := fun m k hk x => by
      calc ‖iteratedFDeriv ℝ k (stepFn a m) x‖
          ≤ M_θ * a ^ (-(k : ℤ)) := hstep_bd a ha_p m k hk x
        _ ≤ (2 * M_θ) * a ^ (-(k : ℤ)) :=
            mul_le_mul_of_nonneg_right (by linarith) (zpow_nonneg ha_p.le _)
    have hstep_2a_bd : ∀ m : Fin K, ∀ k ≤ 2, ∀ x,
        ‖iteratedFDeriv ℝ k (stepFn (2 * a) m) x‖ ≤ (2 * M_θ) * a ^ (-(k : ℤ)) := fun m k hk x => by
      have hpow_le : (2 * a) ^ (-(k : ℤ)) ≤ a ^ (-(k : ℤ)) := by
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        exact inv_anti₀ (pow_pos ha_p k) (pow_le_pow_left₀ ha_p.le (by linarith) k)
      calc ‖iteratedFDeriv ℝ k (stepFn (2 * a) m) x‖
          ≤ M_θ * (2 * a) ^ (-(k : ℤ)) := hstep_bd (2 * a) (by linarith) m k hk x
        _ ≤ (2 * M_θ) * a ^ (-(k : ℤ)) :=
            mul_le_mul (by linarith) hpow_le (zpow_nonneg (by linarith) _) (by linarith)
    have hpsi_a_bd : ∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k ψ x‖ ≤ B * a ^ (-(k : ℤ)) := fun k hk x => by
      have hpow_le : t ^ (-(k : ℤ)) ≤ a ^ (-(k : ℤ)) := by
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        exact inv_anti₀ (pow_pos ha_p k) (pow_le_pow_left₀ ha_p.le ha_t k)
      exact (hψ_bd k hk x).trans (mul_le_mul_of_nonneg_left hpow_le hB)
    have hH_props : ∀ l : Fin K,
        ContDiff ℝ 2 (H l) ∧
        (∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k (H l) x‖ ≤ (C_mid_H * B) * a ^ (-(k : ℤ))) ∧
        (∀ x, (t < ‖x - z0‖ ∨ inner ℝ (u l) x < c l - 2 * a ∨ c l < inner ℝ (u l) x) → H l x = 0) := by
      intro l
      let P1 := Finset.univ.filter (fun m : Fin K => m < l)
      let P2 := Finset.univ.filter (fun m : Fin K => l < m)
      obtain ⟨hP1_s, hP1_bd⟩ := norm_iteratedFDeriv_finset_prod_scale_le P1 (stepFn a)
        (fun m _ => hstep_s a ha_p m) (by linarith : 1 ≤ 2 * M_θ) ha_p (fun m _ => hstep_a_bd m)
      obtain ⟨hP2_s, hP2_bd⟩ := norm_iteratedFDeriv_finset_prod_scale_le P2 (stepFn (2 * a))
        (fun m _ => hstep_s (2 * a) (by linarith) m) (by linarith : 1 ≤ 2 * M_θ) ha_p
        (fun m _ => hstep_2a_bd m)
      have hP1_bd' : ∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k (fun y => ∏ m ∈ P1, stepFn a m y) x‖ ≤
          (4 * (2 * M_θ)) ^ K * a ^ (-(k : ℤ)) := fun k hk x => by
        refine (hP1_bd k hk x).trans (mul_le_mul_of_nonneg_right ?_ (zpow_nonneg ha_p.le _))
        exact pow_le_pow_right₀ (by linarith) ((Finset.card_le_univ P1).trans (by simp))
      have hP2_bd' : ∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k (fun y => ∏ m ∈ P2, stepFn (2 * a) m y) x‖ ≤
          (4 * (2 * M_θ)) ^ K * a ^ (-(k : ℤ)) := fun k hk x => by
        refine (hP2_bd k hk x).trans (mul_le_mul_of_nonneg_right ?_ (zpow_nonneg ha_p.le _))
        exact pow_le_pow_right₀ (by linarith) ((Finset.card_le_univ P2).trans (by simp))
      let diff_l : Ed d → ℝ := fun y => stepFn a l y - stepFn (2 * a) l y
      have hdiff_s : ContDiff ℝ 2 diff_l := (hstep_s a ha_p l).sub (hstep_s (2 * a) (by linarith) l)
      have hdiff_bd : ∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k diff_l x‖ ≤ (2 * M_θ) * a ^ (-(k : ℤ)) := by
        intro k hk x
        have hsub_fd : iteratedFDeriv ℝ k diff_l x =
            iteratedFDeriv ℝ k (stepFn a l) x - iteratedFDeriv ℝ k (stepFn (2 * a) l) x :=
          iteratedFDeriv_sub_apply ((hstep_s a ha_p l).contDiffAt.of_le (by norm_cast))
            ((hstep_s (2 * a) (by linarith) l).contDiffAt.of_le (by norm_cast))
        rw [hsub_fd]
        have hpow_le : (2 * a) ^ (-(k : ℤ)) ≤ a ^ (-(k : ℤ)) := by
          rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (pow_pos ha_p k) (pow_le_pow_left₀ ha_p.le (by linarith) k)
        calc ‖iteratedFDeriv ℝ k (stepFn a l) x - iteratedFDeriv ℝ k (stepFn (2 * a) l) x‖
            ≤ ‖iteratedFDeriv ℝ k (stepFn a l) x‖ + ‖iteratedFDeriv ℝ k (stepFn (2 * a) l) x‖ :=
              norm_sub_le _ _
          _ ≤ M_θ * a ^ (-(k : ℤ)) + M_θ * (2 * a) ^ (-(k : ℤ)) := by
              have h1 := hstep_bd a ha_p l k hk x
              have h2 := hstep_bd (2 * a) (by linarith) l k hk x
              linarith
          _ ≤ M_θ * a ^ (-(k : ℤ)) + M_θ * a ^ (-(k : ℤ)) := by
              have := mul_le_mul_of_nonneg_left hpow_le (by linarith : 0 ≤ M_θ)
              linarith
          _ = (2 * M_θ) * a ^ (-(k : ℤ)) := by ring
      let Q12 : Ed d → ℝ := fun y => (∏ m ∈ P1, stepFn a m y) * (∏ m ∈ P2, stepFn (2 * a) m y)
      have hQ12_s : ContDiff ℝ 2 Q12 := hP1_s.mul hP2_s
      have hQ12_bd : ∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k Q12 x‖ ≤
          (4 * ((4 * (2 * M_θ)) ^ K * (4 * (2 * M_θ)) ^ K)) * a ^ (-(k : ℤ)) := fun k hk x => by
        have h1 := norm_iteratedFDeriv_mul_scale_le hP1_s hP2_s (by positivity) (by positivity)
          ha_p hP1_bd' hP2_bd' hk x
        linarith
      have hQdiff_s : ContDiff ℝ 2 (fun y => Q12 y * diff_l y) := hQ12_s.mul hdiff_s
      have hQdiff_bd : ∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k (fun y => Q12 y * diff_l y) x‖ ≤
          (16 * ((4 * (2 * M_θ)) ^ K * (4 * (2 * M_θ)) ^ K) * (2 * M_θ)) * a ^ (-(k : ℤ)) := fun k hk x => by
        have h1 := norm_iteratedFDeriv_mul_scale_le hQ12_s hdiff_s (by positivity) (by positivity)
          ha_p hQ12_bd hdiff_bd hk x
        linarith
      have hH_eq : H l = fun y => (Q12 y * diff_l y) * ψ y := by
        funext y; simp only [H, Q12, diff_l, P1, P2]; ring
      refine ⟨by rw [hH_eq]; exact hQdiff_s.mul hψ_s, fun k hk x => ?_, fun x hx => ?_⟩
      · rw [hH_eq]
        have h1 := norm_iteratedFDeriv_mul_scale_le hQdiff_s hψ_s (by positivity) hB ha_p
          hQdiff_bd hpsi_a_bd hk x
        have heq : 4 * (16 * ((4 * (2 * M_θ)) ^ K * (4 * (2 * M_θ)) ^ K) * (2 * M_θ)) * B =
            C_mid_H * B := by simp only [C_mid_H]; ring
        linarith
      · rcases hx with hball | hlo | hhi
        · simp [H, hψ_supp x hball]
        · have h1 : stepFn a l x = 1 := hθ_1 _ (show 1 ≤ (c l - inner ℝ (u l) x) / a by rw [le_div_iff₀ ha_p]; linarith)
          have h2 : stepFn (2 * a) l x = 1 := hθ_1 _ (show 1 ≤ (c l - inner ℝ (u l) x) / (2 * a) by rw [le_div_iff₀ (by linarith)]; linarith)
          simp [H, h1, h2]
        · have h1 : stepFn a l x = 0 := hθ_0 _ (div_nonpos_of_nonpos_of_nonneg (by linarith) ha_p.le)
          have h2 : stepFn (2 * a) l x = 0 := hθ_0 _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
          simp [H, h1, h2]
    have hH_int : ∀ l : Fin K, IntegrableOn (H l) Set.univ volume := fun l =>
      (continuous_integrable_of_ball_supp (hH_props l).1.continuous z0 t
        (fun x hx => (hH_props l).2.2 x (Or.inl hx))).integrableOn
    rw [hdecomp, eucSigned_finset_sum Finset.univ H (fun l _ => hH_int l)]
    have hHl_bd : ∀ l : Fin K, |eucSigned d M pts ρ Set.univ (H l)| ≤
        C_mid_layer * B * t ^ (d - 1) := by
      intro l
      let a_s : ℝ := a / (d : ℝ)
      have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
      have has_pos : 0 < a_s := div_pos ha_p hd_pos
      have has_le_t : a_s ≤ t := (div_le_self ha_p.le (by exact_mod_cast hd1)).trans ha_t
      obtain ⟨G, _, hG_sum, _⟩ := hφ_cover a_s t z0 has_pos ht_pos
      let bump : (Fin d → ℤ) → Ed d → ℝ := fun p y =>
        φ (a_s⁻¹ • (y - a_s • latticePt d p))
      have hbump_s : ∀ p, ContDiff ℝ 2 (bump p) := fun p =>
        (hφ_s.of_le (by simp : ((2 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp
          ((contDiff_id.sub contDiff_const).const_smul a_s⁻¹)
      have hHl_eq_sum : H l = fun y => ∑ p ∈ G, bump p y * H l y := by
        funext y
        by_cases hy : y ∈ Metric.closedBall z0 t
        · rw [← Finset.sum_mul]
          have hsum1 : ∑ p ∈ G, bump p y = 1 := hG_sum y hy
          rw [hsum1, one_mul]
        · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hy
          have h0 : H l y = 0 := (hH_props l).2.2 y (Or.inl hy)
          simp [h0]
      have hprod_int : ∀ p ∈ G, IntegrableOn (fun y => bump p y * H l y) Set.univ volume := fun p _ =>
        (continuous_integrable_of_ball_supp ((hbump_s p).continuous.mul (hH_props l).1.continuous) z0 t
          (fun x hx => by simp [(hH_props l).2.2 x (Or.inl hx)])).integrableOn
      rw [hHl_eq_sum, eucSigned_finset_sum G (fun p y => bump p y * H l y) hprod_int]
      classical
      let G_act := G.filter (fun p : Fin d → ℤ =>
        ∃ y : Ed d, ‖y - z0‖ ≤ t ∧
          c l - ((2 * d : ℕ) : ℝ) * a_s ≤ inner ℝ (u l) y ∧ inner ℝ (u l) y ≤ c l ∧
          ∀ i : Fin d, |y.ofLp i - a_s * (p i : ℝ)| < a_s)
      have hzero_outside : ∀ p ∈ G, p ∉ G_act →
          eucSigned d M pts ρ Set.univ (fun y => bump p y * H l y) = 0 := by
        intro p hp hp_not
        have hfn0 : (fun y => bump p y * H l y) = fun _ => 0 := by
          funext y
          by_contra hne
          have hbp : bump p y ≠ 0 := left_ne_zero_of_mul hne
          have hhl : H l y ≠ 0 := right_ne_zero_of_mul hne
          have hball : ‖y - z0‖ ≤ t := by
            by_contra hgt; push Not at hgt; exact hhl ((hH_props l).2.2 y (Or.inl hgt))
          have hlo : c l - 2 * a ≤ inner ℝ (u l) y := by
            by_contra hlt; push Not at hlt; exact hhl ((hH_props l).2.2 y (Or.inr (Or.inl hlt)))
          have hhi : inner ℝ (u l) y ≤ c l := by
            by_contra hgt; push Not at hgt; exact hhl ((hH_props l).2.2 y (Or.inr (Or.inr hgt)))
          have hbox : ∀ i : Fin d, |y.ofLp i - a_s * (p i : ℝ)| < a_s := by
            intro i
            by_contra hge
            push Not at hge
            apply hbp
            apply hφ_supp
            refine ⟨i, ?_⟩
            rw [PiLp.smul_apply, PiLp.sub_apply, PiLp.smul_apply, latticePt_apply,
              smul_eq_mul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr has_pos),
              inv_mul_eq_div, one_le_div has_pos]
            exact hge
          have h2a_eq : ((2 * d : ℕ) : ℝ) * a_s = 2 * a := by
            simp only [a_s, Nat.cast_mul, Nat.cast_ofNat]
            field_simp [hd_pos.ne']
          exact hp_not (Finset.mem_filter.mpr ⟨hp, ⟨y, hball, by linarith, hhi, hbox⟩⟩)
        rw [hfn0, eucSigned_zero]
      rw [← Finset.sum_subset (Finset.filter_subset _ G) hzero_outside]
      have hterm_bd : ∀ p ∈ G_act,
          |eucSigned d M pts ρ Set.univ (fun y => bump p y * H l y)| ≤
            C12 * (C_mid_prod * B) * a ^ (d - 1) := by
        intro p hp_act
        have hsupp_p : ∀ x, 2 * a < ‖x - a_s • latticePt d p‖ → bump p x * H l x = 0 := fun x hx => by
          have hb0 : bump p x = 0 := pou_bump_eq_zero_of_norm_gt hd1 hφ_supp ha_p p (by linarith)
          rw [hb0, zero_mul]
        have hbd_p : ∀ k ≤ 2, ∀ x,
            ‖iteratedFDeriv ℝ k (fun y => bump p y * H l y) x‖ ≤
              (C_mid_prod * B) * a ^ (-(k : ℤ)) := fun k hk x => by
          have h1 := norm_iteratedFDeriv_mul_scale_le (hbump_s p) (hH_props l).1 (by positivity)
            (by positivity) ha_p
            (fun r hr y => norm_iteratedFDeriv_pou_bump_le hd1 hC_pou_pos.le hφ_s hφ_bd ha_p p hr y)
            (hH_props l).2.1 hk x
          have heq : 4 * (C_pou * (d : ℝ) ^ 2) * (C_mid_H * B) = C_mid_prod * B := by
            simp only [C_mid_prod]; ring
          linarith
        have hdom_p : ‖a_s • latticePt d p‖ + 2 * a ≤ R_dom := by
          obtain ⟨y, hy_ball, _, _, hy_box⟩ := (Finset.mem_filter.mp hp_act).2
          have hpy : ‖a_s • latticePt d p - y‖ ≤ a := by
            have hsq : ‖a_s • latticePt d p - y‖ ^ 2 ≤ a ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              have hpt : ∀ i : Fin d, ‖(a_s • latticePt d p - y).ofLp i‖ ^ 2 ≤ a_s ^ 2 := fun i => by
                rw [Real.norm_eq_abs, PiLp.sub_apply, PiLp.smul_apply, latticePt_apply,
                  smul_eq_mul, abs_sub_comm]
                exact pow_le_pow_left₀ (abs_nonneg _) (hy_box i).le 2
              calc ∑ i : Fin d, ‖(a_s • latticePt d p - y).ofLp i‖ ^ 2
                  ≤ ∑ _i : Fin d, a_s ^ 2 := Finset.sum_le_sum fun i _ => hpt i
                _ = (d : ℝ) * a_s ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                _ ≤ (d : ℝ) ^ 2 * a_s ^ 2 := by
                    have hd1r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
                    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg a_s)
                _ = a ^ 2 := by simp only [a_s]; field_simp [hd_pos.ne']
            exact le_of_sq_le_sq hsq ha_p.le
          have htri : ‖a_s • latticePt d p‖ ≤ ‖a_s • latticePt d p - y‖ + ‖y - z0‖ + ‖z0‖ := by
            calc ‖a_s • latticePt d p‖ = ‖(a_s • latticePt d p - y) + (y - z0) + z0‖ := by abel_nf
              _ ≤ ‖(a_s • latticePt d p - y) + (y - z0)‖ + ‖z0‖ := norm_add_le _ _
              _ ≤ ‖a_s • latticePt d p - y‖ + ‖y - z0‖ + ‖z0‖ := by
                  linarith [norm_add_le (a_s • latticePt d p - y) (y - z0)]
          linarith
        exact hCoarse (a_s • latticePt d p) a (C_mid_prod * B) ha_1 ha_R hdom_p (by positivity)
          (fun y => bump p y * H l y) ((hbump_s p).mul (hH_props l).1) hsupp_p hbd_p
      have hcard_act : (G_act.card : ℝ) ≤ C_slab_2d * (d : ℝ) ^ (d - 1) * (t / a) ^ (d - 1) := by
        have h1 := h_slab_2d (u l) z0 (c l) a_s t (hu l) has_pos has_le_t G_act
          (fun p hp => (Finset.mem_filter.mp hp).2)
        have hrat : t / a_s = (d : ℝ) * (t / a) := by
          simp only [a_s]; field_simp [hd_pos.ne', ha_p.ne']
        rw [hrat, mul_pow] at h1
        linarith
      calc |∑ p ∈ G_act, eucSigned d M pts ρ Set.univ (fun y => bump p y * H l y)|
          ≤ ∑ p ∈ G_act, |eucSigned d M pts ρ Set.univ (fun y => bump p y * H l y)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ G_act, (C12 * (C_mid_prod * B) * a ^ (d - 1)) :=
            Finset.sum_le_sum hterm_bd
        _ = (G_act.card : ℝ) * (C12 * (C_mid_prod * B) * a ^ (d - 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C_slab_2d * (d : ℝ) ^ (d - 1) * (t / a) ^ (d - 1)) *
              (C12 * (C_mid_prod * B) * a ^ (d - 1)) :=
            mul_le_mul_of_nonneg_right hcard_act (by positivity)
        _ = C_mid_layer * B * t ^ (d - 1) := by
            rw [div_pow]
            have ha_pow_ne : a ^ (d - 1) ≠ 0 := pow_ne_zero _ ha_p.ne'
            simp only [C_mid_layer]
            field_simp [ha_pow_ne]
    calc |∑ l : Fin K, eucSigned d M pts ρ Set.univ (H l)|
        ≤ ∑ l : Fin K, |eucSigned d M pts ρ Set.univ (H l)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : Fin K, (C_mid_layer * B * t ^ (d - 1)) := Finset.sum_le_sum fun l _ => hHl_bd l
      _ = (K : ℝ) * C_mid_layer * B * t ^ (d - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- Piece C: Finest scale aSeq 0 = 1
  have hPieceC : |eucSigned d M pts ρ P ψ -
      eucSigned d M pts ρ Set.univ (fun y => chi (aSeq 0) y * ψ y)| ≤
      C_fine * B * t ^ (d - 1) := by
    have ha0 : aSeq 0 = 1 := by simp [aSeq]
    rw [ha0]
    classical
    let δ : Ed d → ℝ := fun y => (P.indicator (fun _ => (1 : ℝ)) y - chi 1 y) * ψ y
    have hδ_le_B : ∀ y, |δ y| ≤ B := by
      intro y
      have hdiff_le1 : |P.indicator (fun _ => (1 : ℝ)) y - chi 1 y| ≤ 1 := by
        have hchi := hchi_01 1 zero_lt_one y
        by_cases hy : y ∈ P
        · simp only [Set.indicator_of_mem hy]
          rw [abs_of_nonneg (by linarith)]; linarith
        · simp only [Set.indicator_of_notMem hy, zero_sub, abs_neg, abs_of_nonneg hchi.1]
          exact hchi.2
      have hpsi_leB : |ψ y| ≤ B := by
        have h0 := hψ_bd 0 (by omega) y
        simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h0
      calc |δ y| = |P.indicator (fun _ => (1 : ℝ)) y - chi 1 y| * |ψ y| := abs_mul _ _
        _ ≤ 1 * B := mul_le_mul hdiff_le1 hpsi_leB (abs_nonneg _) zero_le_one
        _ = B := one_mul B
    have hψ_int : Integrable ψ volume :=
      continuous_integrable_of_ball_supp hψ_s.continuous z0 t hψ_supp
    have hδ_eq_diff : eucSigned d M pts ρ P ψ - eucSigned d M pts ρ Set.univ (fun y => chi 1 y * ψ y) =
        (∑ q : Fin M, δ (pts q)) - ρ * ∫ y : Ed d, δ y ∂volume := by
      unfold eucSigned
      have hsum_P : ∑ q ∈ Finset.univ.filter (fun q : Fin M => pts q ∈ P), ψ (pts q) =
          ∑ q : Fin M, P.indicator (fun _ => (1 : ℝ)) (pts q) * ψ (pts q) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hq : pts q ∈ P <;> simp [hq]
      have hsum_univ : ∑ q ∈ Finset.univ.filter (fun q : Fin M => pts q ∈ (Set.univ : Set (Ed d))),
          chi 1 (pts q) * ψ (pts q) = ∑ q : Fin M, chi 1 (pts q) * ψ (pts q) := by
        simp
      have hint_P : ∫ y in P, ψ y ∂volume =
          ∫ y : Ed d, P.indicator (fun _ => (1 : ℝ)) y * ψ y ∂volume := by
        rw [← integral_indicator hP_meas]
        congr 1; funext y
        by_cases hy : y ∈ P <;> simp [hy]
      have hint_P_int : Integrable (fun y => P.indicator (fun _ => (1 : ℝ)) y * ψ y) volume := by
        have heq : (fun y => P.indicator (fun _ => (1 : ℝ)) y * ψ y) = P.indicator ψ := by
          funext y; by_cases hy : y ∈ P <;> simp [hy]
        rw [heq]; exact hψ_int.indicator hP_meas
      have hint_sub : ∫ y : Ed d, δ y ∂volume =
          (∫ y : Ed d, P.indicator (fun _ => (1 : ℝ)) y * ψ y ∂volume) -
            ∫ y : Ed d, chi 1 y * ψ y ∂volume := by
        have heq : δ = fun y => P.indicator (fun _ => (1 : ℝ)) y * ψ y - chi 1 y * ψ y := by
          funext y; simp only [δ]; ring
        rw [heq, integral_sub hint_P_int (hchi_psi_int 1 zero_lt_one)]
      have hsum_diff : (∑ q : Fin M, P.indicator (fun _ => (1 : ℝ)) (pts q) * ψ (pts q)) -
          (∑ q : Fin M, chi 1 (pts q) * ψ (pts q)) = ∑ q : Fin M, δ (pts q) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [δ]; ring
      dsimp only
      simp only [Set.mem_univ, Finset.filter_true]
      rw [hsum_P, hint_P, Measure.restrict_univ, hint_sub]
      linarith [hsum_diff]
    let U_grid : Finset (Fin d → ℤ) :=
      Fintype.piFinset fun i : Fin d => Finset.Icc (⌊z0.ofLp i - t⌋ - 1) (⌊z0.ofLp i + t⌋ + 1)
    let Q : Fin K → Finset (Fin d → ℤ) := fun l =>
      U_grid.filter fun p => ∃ y : Ed d, ‖y - z0‖ ≤ t ∧
        c l - 2 * 1 ≤ inner ℝ (u l) y ∧ inner ℝ (u l) y ≤ c l ∧
        ∀ i : Fin d, |y.ofLp i - 1 * (p i : ℝ)| < 1
    have hQ_card : ∀ l : Fin K, (Q l).card ≤ C_slab_2 * t ^ (d - 1) := fun l => by
      have h1 := h_slab_2 (u l) z0 (c l) 1 t (hu l) zero_lt_one ht1 (Q l)
        (fun p hp => (Finset.mem_filter.mp hp).2)
      simpa using h1
    let unitCube : (Fin d → ℤ) → Set (Ed d) := fun p =>
      {x : Ed d | ∀ i : Fin d, (p i : ℝ) ≤ x.ofLp i ∧ x.ofLp i ≤ (p i : ℝ) + 1}
    have hδ_cover : ∀ y : Ed d, δ y ≠ 0 →
        ∃ l : Fin K, ∃ p ∈ Q l, y ∈ unitCube p ∧ ‖y - latticePt d p‖ ≤ (d : ℝ) := by
      intro y hy
      have hpsi_ne : ψ y ≠ 0 := right_ne_zero_of_mul hy
      have hind_ne : P.indicator (fun _ => (1 : ℝ)) y ≠ chi 1 y := sub_ne_zero.mp (left_ne_zero_of_mul hy)
      have hball : ‖y - z0‖ ≤ t := by
        by_contra hgt; push Not at hgt; exact hpsi_ne (hψ_supp y hgt)
      have hnot_gt : ∀ l : Fin K, inner ℝ (u l) y ≤ c l := by
        intro l
        by_contra hgt
        push Not at hgt
        have hyP : y ∉ P := by
          intro hmem
          have hl := hmem l
          cases hcl : closed l
          · simp only [hcl, Bool.false_eq_true, ↓reduceIte] at hl; linarith
          · simp only [hcl, ↓reduceIte] at hl; linarith
        have hstep0 : stepFn 1 l y = 0 := hθ_0 _ (by linarith)
        have hchi0 : chi 1 y = 0 := Finset.prod_eq_zero (Finset.mem_univ l) hstep0
        exact hind_ne (by simp [Set.indicator_of_notMem hyP, hchi0])
      have hex_slab : ∃ l : Fin K, c l - 1 < inner ℝ (u l) y := by
        by_contra hall
        push Not at hall
        have hyP : y ∈ P := by
          intro l
          have hl := hall l
          cases hcl : closed l
          · simp only [Bool.false_eq_true, ↓reduceIte]; linarith
          · simp only [↓reduceIte]; linarith
        have hchi1 : chi 1 y = 1 := Finset.prod_eq_one fun l _ => hθ_1 _ (by linarith [hall l])
        exact hind_ne (by simp [Set.indicator_of_mem hyP, hchi1])
      obtain ⟨l, hl_slab⟩ := hex_slab
      let p : Fin d → ℤ := fun i => ⌊y.ofLp i⌋
      have hp_U : p ∈ U_grid := by
        rw [Fintype.mem_piFinset]
        intro i
        have hdist : |y.ofLp i - z0.ofLp i| ≤ t := by
          have h1 := PiLp.norm_apply_le (y - z0) i
          rw [PiLp.sub_apply, Real.norm_eq_abs] at h1
          exact h1.trans hball
        rw [abs_le] at hdist
        rw [Finset.mem_Icc]
        have hlo := Int.floor_mono (by linarith : z0.ofLp i - t ≤ y.ofLp i)
        have hhi := Int.floor_mono (by linarith : y.ofLp i ≤ z0.ofLp i + t)
        dsimp only [p]; exact ⟨by omega, by omega⟩
      have hp_box : ∀ i : Fin d, |y.ofLp i - 1 * (p i : ℝ)| < 1 := fun i => by
        rw [one_mul, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le (y.ofLp i)))]
        linarith [Int.lt_floor_add_one (y.ofLp i)]
      have hp_Q : p ∈ Q l :=
        Finset.mem_filter.mpr ⟨hp_U, ⟨y, hball, by linarith, hnot_gt l, hp_box⟩⟩
      have hy_cube : y ∈ unitCube p := fun i =>
        ⟨Int.floor_le (y.ofLp i), (Int.lt_floor_add_one (y.ofLp i)).le⟩
      have hy_norm : ‖y - latticePt d p‖ ≤ (d : ℝ) :=
        norm_le_dim_of_abs_le_one hd1 fun i => by
          rw [PiLp.sub_apply, latticePt_apply]
          have := hp_box i
          rw [one_mul] at this
          exact this.le
      exact ⟨l, p, hp_Q, hy_cube, hy_norm⟩
    -- Discrete sum bound
    have hdisc_bd : |∑ q : Fin M, δ (pts q)| ≤
        (K : ℝ) * C_slab_2 * ((2 * (d : ℝ) + c_sep) / c_sep) ^ d * B * t ^ (d - 1) := by
      let Act := Finset.univ.filter (fun q : Fin M => δ (pts q) ≠ 0)
      have hsum_act : ∑ q : Fin M, |δ (pts q)| = ∑ q ∈ Act, |δ (pts q)| := by
        rw [← Finset.sum_subset (Finset.filter_subset (fun q : Fin M => δ (pts q) ≠ 0) Finset.univ)]
        intro q _ hnot
        have h0 : δ (pts q) = 0 := by
          by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hne⟩)
        simp [h0]
      have hAct_sub : Act ⊆ Finset.univ.biUnion (fun l : Fin K =>
          (Q l).biUnion (fun p => Finset.univ.filter (fun q : Fin M => ‖pts q - latticePt d p‖ ≤ (d : ℝ)))) := by
        intro q hq
        obtain ⟨l, p, hpQ, _, hnorm⟩ := hδ_cover (pts q) (Finset.mem_filter.mp hq).2
        rw [Finset.mem_biUnion]
        refine ⟨l, Finset.mem_univ l, Finset.mem_biUnion.mpr ⟨p, hpQ, ?_⟩⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, hnorm⟩
      have hAct_card_nat : Act.card ≤ ∑ l : Fin K, ∑ p ∈ Q l,
          (Finset.univ.filter (fun q : Fin M => ‖pts q - latticePt d p‖ ≤ (d : ℝ))).card :=
        (Finset.card_le_card hAct_sub).trans
          ((Finset.card_biUnion_le).trans (Finset.sum_le_sum fun l _ => Finset.card_biUnion_le))
      have hAct_card_real : (Act.card : ℝ) ≤
          (K : ℝ) * C_slab_2 * ((2 * (d : ℝ) + c_sep) / c_sep) ^ d * t ^ (d - 1) := by
        have hcast : (Act.card : ℝ) ≤ ∑ l : Fin K, ∑ p ∈ Q l,
            ((Finset.univ.filter (fun q : Fin M => ‖pts q - latticePt d p‖ ≤ (d : ℝ))).card : ℝ) := by
          exact_mod_cast hAct_card_nat
        refine hcast.trans ?_
        have hinner : ∀ l : Fin K, ∑ p ∈ Q l,
            ((Finset.univ.filter (fun q : Fin M => ‖pts q - latticePt d p‖ ≤ (d : ℝ))).card : ℝ) ≤
            C_slab_2 * t ^ (d - 1) * ((2 * (d : ℝ) + c_sep) / c_sep) ^ d := by
          intro l
          calc ∑ p ∈ Q l, ((Finset.univ.filter (fun q : Fin M => ‖pts q - latticePt d p‖ ≤ (d : ℝ))).card : ℝ)
              ≤ ∑ _p ∈ Q l, ((2 * (d : ℝ) + c_sep) / c_sep) ^ d :=
                Finset.sum_le_sum fun p _ => separated_ball_card_le hc_sep hsep (latticePt d p) (by positivity)
            _ = ((Q l).card : ℝ) * ((2 * (d : ℝ) + c_sep) / c_sep) ^ d := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (C_slab_2 * t ^ (d - 1)) * ((2 * (d : ℝ) + c_sep) / c_sep) ^ d :=
                mul_le_mul_of_nonneg_right (hQ_card l) (by positivity)
        calc ∑ l : Fin K, ∑ p ∈ Q l,
              ((Finset.univ.filter (fun q : Fin M => ‖pts q - latticePt d p‖ ≤ (d : ℝ))).card : ℝ)
            ≤ ∑ _l : Fin K, (C_slab_2 * t ^ (d - 1) * ((2 * (d : ℝ) + c_sep) / c_sep) ^ d) :=
              Finset.sum_le_sum fun l _ => hinner l
          _ = (K : ℝ) * C_slab_2 * ((2 * (d : ℝ) + c_sep) / c_sep) ^ d * t ^ (d - 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      calc |∑ q : Fin M, δ (pts q)|
          ≤ ∑ q : Fin M, |δ (pts q)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ q ∈ Act, |δ (pts q)| := hsum_act
        _ ≤ ∑ _q ∈ Act, B := Finset.sum_le_sum fun q _ => hδ_le_B (pts q)
        _ = (Act.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((K : ℝ) * C_slab_2 * ((2 * (d : ℝ) + c_sep) / c_sep) ^ d * t ^ (d - 1)) * B :=
            mul_le_mul_of_nonneg_right hAct_card_real hB
        _ = (K : ℝ) * C_slab_2 * ((2 * (d : ℝ) + c_sep) / c_sep) ^ d * B * t ^ (d - 1) := by ring
    -- Continuous integral bound
    have hcont_bd : |∫ y : Ed d, δ y ∂volume| ≤ (K : ℝ) * C_slab_2 * B * t ^ (d - 1) := by
      let Cover : Set (Ed d) := ⋃ l : Fin K, ⋃ p ∈ Q l, unitCube p
      have hcompl : ∀ y : Ed d, y ∉ Cover → δ y = 0 := by
        intro y hy
        by_contra hne
        obtain ⟨l, p, hpQ, hyc, _⟩ := hδ_cover y hne
        exact hy (Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hpQ, hyc⟩⟩⟩)
      have hvol_le : volume Cover ≤ ENNReal.ofReal ((K : ℝ) * C_slab_2 * t ^ (d - 1)) := by
        have h1 : volume Cover ≤ ∑ l : Fin K, volume (⋃ p ∈ Q l, unitCube p) :=
          measure_iUnion_fintype_le _ _
        have h2 : ∀ l : Fin K, volume (⋃ p ∈ Q l, unitCube p) ≤ ((Q l).card : ℝ≥0∞) := by
          intro l
          calc volume (⋃ p ∈ Q l, unitCube p)
              ≤ ∑ p ∈ Q l, volume (unitCube p) := measure_biUnion_finset_le _ _
            _ = ∑ _p ∈ Q l, (1 : ℝ≥0∞) := Finset.sum_congr rfl fun p _ => unitCube_volume_eq_one d p
            _ = ((Q l).card : ℝ≥0∞) := by simp
        have h3 : ∑ l : Fin K, ((Q l).card : ℝ≥0∞) ≤ ENNReal.ofReal ((K : ℝ) * C_slab_2 * t ^ (d - 1)) := by
          calc ∑ l : Fin K, ((Q l).card : ℝ≥0∞)
              = ENNReal.ofReal (∑ l : Fin K, ((Q l).card : ℝ)) := by
                rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _)]
                exact Finset.sum_congr rfl fun l _ => (ENNReal.ofReal_natCast _).symm
            _ ≤ ENNReal.ofReal ((K : ℝ) * C_slab_2 * t ^ (d - 1)) := by
                refine ENNReal.ofReal_le_ofReal ?_
                calc ∑ l : Fin K, ((Q l).card : ℝ)
                    ≤ ∑ _l : Fin K, (C_slab_2 * t ^ (d - 1)) := Finset.sum_le_sum fun l _ => hQ_card l
                  _ = (K : ℝ) * C_slab_2 * t ^ (d - 1) := by
                      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        exact h1.trans ((Finset.sum_le_sum fun l _ => h2 l).trans h3)
      have hvol_lt : volume Cover < ⊤ := lt_of_le_of_lt hvol_le ENNReal.ofReal_lt_top
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
      have hnorm_int := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Cover) (C := B)
        hvol_lt (fun y _ => by rw [Real.norm_eq_abs]; exact hδ_le_B y)
      rw [Real.norm_eq_abs] at hnorm_int
      have hvol_real : volume.real Cover ≤ (K : ℝ) * C_slab_2 * t ^ (d - 1) := by
        rw [Measure.real]
        exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hvol_le).trans
          (by rw [ENNReal.toReal_ofReal (by positivity)])
      calc |∫ y in Cover, δ y ∂volume|
          ≤ B * volume.real Cover := hnorm_int
        _ ≤ B * ((K : ℝ) * C_slab_2 * t ^ (d - 1)) := mul_le_mul_of_nonneg_left hvol_real hB
        _ = (K : ℝ) * C_slab_2 * B * t ^ (d - 1) := by ring
    rw [hδ_eq_diff]
    calc |(∑ q : Fin M, δ (pts q)) - ρ * ∫ y : Ed d, δ y ∂volume|
        ≤ |∑ q : Fin M, δ (pts q)| + |ρ * ∫ y : Ed d, δ y ∂volume| := abs_sub _ _
      _ = |∑ q : Fin M, δ (pts q)| + ρ * |∫ y : Ed d, δ y ∂volume| := by
          rw [abs_mul, abs_of_pos hρ]
      _ ≤ (K : ℝ) * C_slab_2 * ((2 * (d : ℝ) + c_sep) / c_sep) ^ d * B * t ^ (d - 1) +
            ρ * ((K : ℝ) * C_slab_2 * B * t ^ (d - 1)) := by
          have h1 := mul_le_mul_of_nonneg_left hcont_bd hρ.le
          linarith
      _ = C_fine * B * t ^ (d - 1) := by simp only [C_fine]; ring
  -- Combine Pieces A, B, C
  have hJ_le_log : (J : ℝ) ≤ Real.log (2 * t) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    have h1 : (J : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ J) := by rw [Real.log_pow]
    rw [h1]
    exact Real.log_le_log (by positivity) (by linarith)
  have hPieceB : |∑ j ∈ Finset.range J,
      eucSigned d M pts ρ Set.univ (fun y => (chi (aSeq j) y - chi (aSeq (j + 1)) y) * ψ y)| ≤
      ((K : ℝ) * C_mid_layer / Real.log 2) * B * t ^ (d - 1) * Real.log (2 * t) := by
    calc |∑ j ∈ Finset.range J,
            eucSigned d M pts ρ Set.univ (fun y => (chi (aSeq j) y - chi (aSeq (j + 1)) y) * ψ y)|
        ≤ ∑ j ∈ Finset.range J,
            |eucSigned d M pts ρ Set.univ (fun y => (chi (aSeq j) y - chi (aSeq (j + 1)) y) * ψ y)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range J, ((K : ℝ) * C_mid_layer * B * t ^ (d - 1)) :=
          Finset.sum_le_sum hPieceB_layer
      _ = (J : ℝ) * ((K : ℝ) * C_mid_layer * B * t ^ (d - 1)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (Real.log (2 * t) / Real.log 2) * ((K : ℝ) * C_mid_layer * B * t ^ (d - 1)) :=
          mul_le_mul_of_nonneg_right hJ_le_log (by positivity)
      _ = ((K : ℝ) * C_mid_layer / Real.log 2) * B * t ^ (d - 1) * Real.log (2 * t) := by ring
  have hA_log : C_top * B * t ^ (d - 1) ≤ (C_top / Real.log 2) * B * t ^ (d - 1) * Real.log (2 * t) := by
    have h1 : 1 ≤ Real.log (2 * t) / Real.log 2 := (one_le_div hlog2_pos).mpr hlog2t_ge
    calc C_top * B * t ^ (d - 1)
        = 1 * (C_top * B * t ^ (d - 1)) := (one_mul _).symm
      _ ≤ (Real.log (2 * t) / Real.log 2) * (C_top * B * t ^ (d - 1)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (C_top / Real.log 2) * B * t ^ (d - 1) * Real.log (2 * t) := by ring
  have hC_log : C_fine * B * t ^ (d - 1) ≤ (C_fine / Real.log 2) * B * t ^ (d - 1) * Real.log (2 * t) := by
    have h1 : 1 ≤ Real.log (2 * t) / Real.log 2 := (one_le_div hlog2_pos).mpr hlog2t_ge
    calc C_fine * B * t ^ (d - 1)
        = 1 * (C_fine * B * t ^ (d - 1)) := (one_mul _).symm
      _ ≤ (Real.log (2 * t) / Real.log 2) * (C_fine * B * t ^ (d - 1)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (C_fine / Real.log 2) * B * t ^ (d - 1) * Real.log (2 * t) := by ring
  rw [hteles]
  calc |eucSigned d M pts ρ Set.univ (fun y => chi (aSeq J) y * ψ y) +
          (∑ j ∈ Finset.range J,
            eucSigned d M pts ρ Set.univ (fun y => (chi (aSeq j) y - chi (aSeq (j + 1)) y) * ψ y)) +
          (eucSigned d M pts ρ P ψ - eucSigned d M pts ρ Set.univ (fun y => chi (aSeq 0) y * ψ y))|
      ≤ |eucSigned d M pts ρ Set.univ (fun y => chi (aSeq J) y * ψ y)| +
          |∑ j ∈ Finset.range J,
            eucSigned d M pts ρ Set.univ (fun y => (chi (aSeq j) y - chi (aSeq (j + 1)) y) * ψ y)| +
          |eucSigned d M pts ρ P ψ - eucSigned d M pts ρ Set.univ (fun y => chi (aSeq 0) y * ψ y)| :=
        (abs_add_le _ _).trans (by
          have h1 := abs_add_le (eucSigned d M pts ρ Set.univ (fun y => chi (aSeq J) y * ψ y))
            (∑ j ∈ Finset.range J, eucSigned d M pts ρ Set.univ (fun y => (chi (aSeq j) y - chi (aSeq (j + 1)) y) * ψ y))
          linarith)
    _ ≤ (C_top / Real.log 2) * B * t ^ (d - 1) * Real.log (2 * t) +
          ((K : ℝ) * C_mid_layer / Real.log 2) * B * t ^ (d - 1) * Real.log (2 * t) +
          (C_fine / Real.log 2) * B * t ^ (d - 1) * Real.log (2 * t) := by
        have hA' := hPieceA.trans hA_log
        have hC' := hPieceC.trans hC_log
        linarith [hA', hPieceB, hC']
    _ = C13 * B * t ^ (d - 1) * Real.log (2 * t) := by simp only [C13]; ring

theorem polyRegion_count_bound (d : ℕ) (hd : 2 ≤ d) (K : ℕ)
    {c_sep ρ C12 : ℝ} (hc_sep : 0 < c_sep) (hρ : 0 < ρ) (hC12 : 0 < C12) :
    ∃ C13' > 0, ∀ (M : ℕ) (pts : Fin M → Ed d),
      (∀ p q : Fin M, p ≠ q → c_sep ≤ ‖pts p - pts q‖) →
      ∀ (R_dom R_max : ℝ), 1 ≤ R_max →
      CoarseCountHyp d M pts ρ R_dom R_max C12 →
      ∀ (u : Fin K → Ed d), (∀ l, ‖u l‖ = 1) →
      ∀ (c : Fin K → ℝ) (closed : Fin K → Bool)
        (z0 : Ed d) (W : ℝ), 1 ≤ W → W ≤ R_max → ‖z0‖ + 6 * W ≤ R_dom →
      PolyRegion d K u c closed ⊆ Metric.closedBall z0 W →
      |eucSigned d M pts ρ (PolyRegion d K u c closed) (fun _ => 1)| ≤
        C13' * W ^ (d - 1) * Real.log (2 * W) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨φ, C_pou, hC_pou_pos, hφ_s, _, hφ_supp, hφ_bd, hφ_cover⟩ := exists_smooth_pou d hd1
  obtain ⟨C13, hC13_pos, htrunc⟩ := truncated_count_bound d hd K hc_sep hρ hC12
  let C13' : ℝ := (2 * ((d : ℝ) + 3)) ^ d * (C13 * (C_pou * (d : ℝ) ^ 2))
  refine ⟨C13', by positivity, fun M pts hsep R_dom R_max hR_max hCoarse u hu c closed z0 W hW1 hWR hdom hP_sub => ?_⟩
  have hW_pos : 0 < W := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  let a_s : ℝ := W / (d : ℝ)
  have has_pos : 0 < a_s := div_pos hW_pos hd_pos
  obtain ⟨G, hG_card, hG_sum, _⟩ := hφ_cover a_s W z0 has_pos hW_pos
  have hG_card' : (G.card : ℝ) ≤ (2 * ((d : ℝ) + 3)) ^ d := by
    have hrat : W / a_s = (d : ℝ) := by simp only [a_s]; field_simp [hd_pos.ne', hW_pos.ne']
    rwa [hrat] at hG_card
  let bump : (Fin d → ℤ) → Ed d → ℝ := fun p y => φ (a_s⁻¹ • (y - a_s • latticePt d p))
  have hbump_s : ∀ p, ContDiff ℝ 2 (bump p) := fun p =>
    (hφ_s.of_le (by simp : ((2 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).comp
      ((contDiff_id.sub contDiff_const).const_smul a_s⁻¹)
  let P := PolyRegion d K u c closed
  have hP_meas : MeasurableSet P := measurableSet_polyRegion d K u c closed
  have hcongr : eucSigned d M pts ρ P (fun _ => 1) =
      eucSigned d M pts ρ P (fun y => ∑ p ∈ G, bump p y) :=
    eucSigned_congr hP_meas fun y hy => (hG_sum y (hP_sub hy)).symm
  have hbump_int : ∀ p ∈ G, IntegrableOn (bump p) P volume := fun p _ =>
    (continuous_integrable_of_ball_supp (hbump_s p).continuous (a_s • latticePt d p) W
      (fun x hx => pou_bump_eq_zero_of_norm_gt hd1 hφ_supp hW_pos p hx)).integrableOn
  rw [hcongr, eucSigned_finset_sum G bump hbump_int]
  have hlog_nn : 0 ≤ Real.log (2 * W) := Real.log_nonneg (by linarith)
  have hterm : ∀ p ∈ G, |eucSigned d M pts ρ P (bump p)| ≤
      C13 * (C_pou * (d : ℝ) ^ 2) * W ^ (d - 1) * Real.log (2 * W) := by
    intro p _
    by_cases hp_near : ‖a_s • latticePt d p - z0‖ ≤ 2 * W
    · have hdom_p : ‖a_s • latticePt d p‖ + 4 * W ≤ R_dom := by
        have htri : ‖a_s • latticePt d p‖ ≤ ‖a_s • latticePt d p - z0‖ + ‖z0‖ := by
          simpa using norm_add_le (a_s • latticePt d p - z0) z0
        linarith
      exact htrunc M pts hsep R_dom R_max hR_max hCoarse u hu c closed (a_s • latticePt d p) W
        (C_pou * (d : ℝ) ^ 2) hW1 hWR hdom_p (by positivity) (bump p) (hbump_s p)
        (fun x hx => pou_bump_eq_zero_of_norm_gt hd1 hφ_supp hW_pos p hx)
        (fun k hk x => norm_iteratedFDeriv_pou_bump_le hd1 hC_pou_pos.le hφ_s hφ_bd hW_pos p hk x)
    · push Not at hp_near
      have h0 : ∀ y ∈ P, bump p y = 0 := fun y hy => by
        have hyW : ‖y - z0‖ ≤ W := by simpa [Metric.mem_closedBall, dist_eq_norm] using hP_sub hy
        have hgt : W < ‖y - a_s • latticePt d p‖ := by
          have htri : ‖a_s • latticePt d p - z0‖ ≤ ‖a_s • latticePt d p - y‖ + ‖y - z0‖ := by
            have := norm_add_le (a_s • latticePt d p - y) (y - z0); rwa [sub_add_sub_cancel] at this
          rw [norm_sub_rev (a_s • latticePt d p) y] at htri
          linarith
        exact pou_bump_eq_zero_of_norm_gt hd1 hφ_supp hW_pos p hgt
      rw [eucSigned_congr hP_meas h0, eucSigned_zero, abs_zero]
      positivity
  calc |∑ p ∈ G, eucSigned d M pts ρ P (bump p)|
      ≤ ∑ p ∈ G, |eucSigned d M pts ρ P (bump p)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ G, (C13 * (C_pou * (d : ℝ) ^ 2) * W ^ (d - 1) * Real.log (2 * W)) :=
        Finset.sum_le_sum hterm
    _ = (G.card : ℝ) * (C13 * (C_pou * (d : ℝ) ^ 2) * W ^ (d - 1) * Real.log (2 * W)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * ((d : ℝ) + 3)) ^ d * (C13 * (C_pou * (d : ℝ) ^ 2) * W ^ (d - 1) * Real.log (2 * W)) :=
        mul_le_mul_of_nonneg_right hG_card' (by positivity)
    _ = C13' * W ^ (d - 1) * Real.log (2 * W) := by simp only [C13']; ring

end Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedBivariate
