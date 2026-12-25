import Mathlib
import Conjectures.Bsd.ClosureUpperAirMidV1

noncomputable section

namespace UpperAmFlagsMeanCurvatureProof

open Conjectures.Bsd.UpperAirMidV1.FlagsRichTally

private lemma mean_value (a b : ℝ) (f : ℝ → ℝ) (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hslope : ∀ x, a < x → x ≤ b → ∀ δ : ℝ, 0 < δ →
      ∃ y, a ≤ y ∧ y < x ∧ f x ≤ f y + δ * (x - y)) :
    f b ≤ f a := by
  by_contra hlt
  have hlt' : f a < f b := not_le.mp hlt
  have hab_lt : a < b := by
    rcases eq_or_lt_of_le hab with rfl | h
    · linarith
    · exact h
  set ε : ℝ := (f b - f a) / (2 * (b - a))
  have hε : 0 < ε := div_pos (by linarith) (by linarith)
  let g : ℝ → ℝ := fun t => f t - ε * (t - a)
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    hcont.sub (Continuous.continuousOn (continuous_const.mul (continuous_id.sub continuous_const)))
  obtain ⟨x, hx_mem, hx_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) hg_cont
  rcases eq_or_lt_of_le hx_mem.1 with hxa | hax
  · have hgb : g b ≤ g x := hx_max (Set.right_mem_Icc.mpr hab)
    have hgx : g x = f a := by
      dsimp only [g]
      rw [← hxa]
      ring
    have hεba : ε * (b - a) = (f b - f a) / 2 := by
      have hba : b - a ≠ 0 := by linarith
      dsimp only [ε]
      field_simp [hba]
    have hgb_eq : g b = f b - (f b - f a) / 2 := by
      dsimp only [g]
      rw [hεba]
    linarith
  · obtain ⟨y, hay, hyx, hfy⟩ := hslope x hax hx_mem.2 (ε / 2) (by linarith)
    have hy_mem : y ∈ Set.Icc a b := ⟨hay, hyx.le.trans hx_mem.2⟩
    have hgy : g y ≤ g x := hx_max hy_mem
    dsimp only [g] at hgy
    nlinarith

private lemma mean_value_sq (a b c : ℝ) (f : ℝ → ℝ) (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hsq : ∀ x y, a ≤ x → x ≤ y → y ≤ b → f y ≤ f x + c * (y - x) ^ 2) :
    f b ≤ f a := by
  refine mean_value a b f hab hcont ?_
  intro x hax hxb δ hδ
  by_cases hc : c ≤ 0
  · refine ⟨a, le_rfl, hax, ?_⟩
    have h := hsq a x le_rfl hax.le hxb
    nlinarith [sq_nonneg (x - a)]
  · have hc' : 0 < c := not_le.mp hc
    let y : ℝ := max a (x - δ / c)
    have hay : a ≤ y := le_max_left _ _
    have hyx : y < x := max_lt hax (by have : 0 < δ / c := div_pos hδ hc'; linarith)
    have hxy_le : x - y ≤ δ / c := by
      have : x - δ / c ≤ y := le_max_right _ _
      linarith
    have hcxy : c * (x - y) ≤ δ := by
      have h1 : c * (x - y) ≤ c * (δ / c) := mul_le_mul_of_nonneg_left hxy_le hc'.le
      rwa [mul_div_cancel₀ δ hc'.ne'] at h1
    have h := hsq y x hay hyx.le hxb
    refine ⟨y, hay, hyx, ?_⟩
    nlinarith

section Arena

variable {V : Type*} [AddCommMonoid V] [Lattice V] (A : QuasiArena V)

private lemma pair_self (X : V) : A.pair X X = A.norm X ^ 2 := by
  have h := A.d_sq X X
  rw [A.d_self] at h
  linarith

private lemma pair_superadd_right (X Y Z : V) :
    A.pair X Y + A.pair X Z ≤ A.pair X (Y + Z) := by
  rw [A.pair_comm X Y, A.pair_comm X Z, A.pair_comm X (Y + Z)]
  exact A.pair_superadd Y Z X

private lemma pair_add_add_ge (X Y Z W : V) :
    A.pair X Z + A.pair X W + A.pair Y Z + A.pair Y W ≤ A.pair (X + Y) (Z + W) := by
  have h1 := A.pair_superadd X Y (Z + W)
  have h2 := pair_superadd_right A X Z W
  have h3 := pair_superadd_right A Y Z W
  linarith

private lemma pair_smul_right (t : ℝ) (X Y : V) :
    A.pair X (A.smul t Y) = max t 0 * A.pair X Y := by
  rw [A.pair_comm, A.pair_smul, A.pair_comm]

private lemma d_add_sq_le (X Y Z W : V) :
    A.d (X + Z) (Y + W) ^ 2 ≤
      A.d X Y ^ 2 + A.d Z W ^ 2 + 2 * (A.pair X Z + A.pair Y W - A.pair X W - A.pair Y Z) := by
  have h1 := A.d_sq (X + Z) (Y + W)
  have h2 := A.norm_add_sq X Z
  have h3 := A.norm_add_sq Y W
  have h4 := pair_add_add_ge A X Z Y W
  have hzy := A.pair_comm Z Y
  have h5 := A.d_sq X Y
  have h6 := A.d_sq Z W
  linarith

private lemma d_smul_sq (t : ℝ) (ht : 0 ≤ t) (X Y : V) :
    A.d (A.smul t X) (A.smul t Y) ^ 2 = t ^ 2 * A.d X Y ^ 2 := by
  have hm : max t 0 = t := max_eq_left ht
  have h1 := A.d_sq (A.smul t X) (A.smul t Y)
  rw [A.norm_smul, A.norm_smul, A.pair_smul, pair_smul_right, hm] at h1
  have h2 := A.d_sq X Y
  nlinarith

private lemma pair_diff_cs (X Y Z W : V) :
    A.pair X Z + A.pair Y W - A.pair X W - A.pair Y Z ≤ A.d X Y * A.d Z W := by
  by_cases hxy : A.d X Y = 0
  · have heq : X = Y := A.d_eq_zero X Y hxy
    subst heq
    rw [hxy]
    linarith
  · by_cases hzw : A.d Z W = 0
    · have heq : Z = W := A.d_eq_zero Z W hzw
      subst heq
      rw [hzw]
      linarith
    · have hxy_pos : 0 < A.d X Y := lt_of_le_of_ne (A.d_nonneg X Y) (Ne.symm hxy)
      have hzw_pos : 0 < A.d Z W := lt_of_le_of_ne (A.d_nonneg Z W) (Ne.symm hzw)
      set u : ℝ := A.d Z W
      set v : ℝ := A.d X Y
      have hu : 0 < u := hzw_pos
      have hv : 0 < v := hxy_pos
      have hmain := d_add_sq_le A (A.smul u X) (A.smul u Y) (A.smul v W) (A.smul v Z)
      have hnn : 0 ≤ A.d (A.smul u X + A.smul v W) (A.smul u Y + A.smul v Z) ^ 2 := sq_nonneg _
      have hd1 := d_smul_sq A u hu.le X Y
      have hd2 := d_smul_sq A v hv.le W Z
      rw [A.d_comm W Z] at hd2
      have hmu : max u 0 = u := max_eq_left hu.le
      have hmv : max v 0 = v := max_eq_left hv.le
      rw [hd1, hd2, A.pair_smul, pair_smul_right, A.pair_smul, pair_smul_right,
          A.pair_smul, pair_smul_right, A.pair_smul, pair_smul_right, hmu, hmv] at hmain
      have huv_pos : 0 < u * v := mul_pos hu hv
      nlinarith

private lemma d_quad (X Y Z W : V) :
    A.d X W ^ 2 + A.d Y Z ^ 2 ≤ A.d X Z ^ 2 + A.d Y W ^ 2 + 2 * A.d X Y * A.d Z W := by
  have h1 := A.d_sq X W
  have h2 := A.d_sq Y Z
  have h3 := A.d_sq X Z
  have h4 := A.d_sq Y W
  have hcs := pair_diff_cs A X Y Z W
  linarith

private lemma d_triangle (X Y Z : V) : A.d X Z ≤ A.d X Y + A.d Y Z := by
  have hcs := pair_diff_cs A X Y Y Z
  have hself := pair_self A Y
  have h1 := A.d_sq X Z
  have h2 := A.d_sq X Y
  have h3 := A.d_sq Y Z
  have hsq : A.d X Z ^ 2 ≤ (A.d X Y + A.d Y Z) ^ 2 := by nlinarith
  nlinarith [A.d_nonneg X Z, A.d_nonneg X Y, A.d_nonneg Y Z]

private lemma d_add_le (X Y Z W : V) : A.d (X + Z) (Y + W) ≤ A.d X Y + A.d Z W := by
  have h1 := d_add_sq_le A X Y Z W
  have h2 := pair_diff_cs A X Y Z W
  have hsq : A.d (X + Z) (Y + W) ^ 2 ≤ (A.d X Y + A.d Z W) ^ 2 := by nlinarith
  nlinarith [A.d_nonneg (X + Z) (Y + W), A.d_nonneg X Y, A.d_nonneg Z W]

private lemma abs_pair_diff_cs (X Y Z W : V) :
    |A.pair X Z + A.pair Y W - A.pair X W - A.pair Y Z| ≤ A.d X Y * A.d Z W := by
  rw [abs_le]
  refine ⟨?_, pair_diff_cs A X Y Z W⟩
  have h := pair_diff_cs A X Y W Z
  rw [A.d_comm W Z] at h
  linarith

private lemma abs_d_sub_le (X Y Z : V) : |A.d X Z - A.d Y Z| ≤ A.d X Y := by
  rw [abs_le]
  have h1 := d_triangle A X Y Z
  have h2 := d_triangle A Y X Z
  rw [A.d_comm Y X] at h2
  constructor <;> linarith

private lemma d_sort_sq (X Y Z W : V) :
    A.d (X ⊓ Y) (Z ⊓ W) ^ 2 + A.d (X ⊔ Y) (Z ⊔ W) ^ 2 ≤ A.d X Z ^ 2 + A.d Y W ^ 2 := by
  have h1 := A.d_sq (X ⊓ Y) (Z ⊓ W)
  have h2 := A.d_sq (X ⊔ Y) (Z ⊔ W)
  have h3 := A.d_sq X Z
  have h4 := A.d_sq Y W
  have hn1 := A.norm_sort_sq X Y
  have hn2 := A.norm_sort_sq Z W
  have hp := A.pair_sort X Z Y W
  linarith

private lemma d_sup_le (X Y Z : V) : A.d (X ⊔ Z) (Y ⊔ Z) ≤ A.d X Y := by
  have h := d_sort_sq A X Z Y Z
  rw [A.d_self Z] at h
  have hsq : A.d (X ⊔ Z) (Y ⊔ Z) ^ 2 ≤ A.d X Y ^ 2 := by nlinarith [sq_nonneg (A.d (X ⊓ Z) (Y ⊓ Z))]
  nlinarith [A.d_nonneg (X ⊔ Z) (Y ⊔ Z), A.d_nonneg X Y]

private lemma d_inf_le (X Y Z : V) : A.d (X ⊓ Z) (Y ⊓ Z) ≤ A.d X Y := by
  have h := d_sort_sq A X Z Y Z
  rw [A.d_self Z] at h
  have hsq : A.d (X ⊓ Z) (Y ⊓ Z) ^ 2 ≤ A.d X Y ^ 2 := by nlinarith [sq_nonneg (A.d (X ⊔ Z) (Y ⊔ Z))]
  nlinarith [A.d_nonneg (X ⊓ Z) (Y ⊓ Z), A.d_nonneg X Y]

private lemma d_seg_sq (X Y Z : V) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    A.d (A.seg X Y t) Z ^ 2 ≤
      (1 - t) * A.d X Z ^ 2 + t * A.d Y Z ^ 2 - t * (1 - t) * A.d X Y ^ 2 := by
  unfold QuasiArena.seg
  have h1 := A.d_sq (A.smul (1 - t) X + A.smul t Y) Z
  have h2 := A.norm_seg_sq X Y t ht0 ht1
  have h3 := A.pair_superadd (A.smul (1 - t) X) (A.smul t Y) Z
  rw [A.pair_smul, A.pair_smul, max_eq_left (sub_nonneg.mpr ht1), max_eq_left ht0] at h3
  have h4 := A.d_sq X Z
  have h5 := A.d_sq Y Z
  rw [h1, h2, h4, h5]
  linarith

private lemma d_seg_diag_sq_gap (X Y Z W : V) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    A.d (A.seg X Y t) (A.seg Z W t) ^ 2 ≤
      (1 - t) * A.d X Z ^ 2 + t * A.d Y W ^ 2 - t * (1 - t) * (A.d X Y - A.d Z W) ^ 2 := by
  have h1 := d_seg_sq A X Y (A.seg Z W t) t ht0 ht1
  have h2 := d_seg_sq A Z W X t ht0 ht1
  rw [A.d_comm (A.seg Z W t) X, A.d_comm Z X, A.d_comm W X] at h2
  have h3 := d_seg_sq A Z W Y t ht0 ht1
  rw [A.d_comm (A.seg Z W t) Y, A.d_comm Z Y, A.d_comm W Y] at h3
  have hq := d_quad A X Y Z W
  have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have ht1mt : 0 ≤ t * (1 - t) := mul_nonneg ht0 h1mt
  have h2m := mul_le_mul_of_nonneg_left h2 h1mt
  have h3m := mul_le_mul_of_nonneg_left h3 ht0
  have hqm := mul_le_mul_of_nonneg_left hq ht1mt
  nlinarith

end Arena

end UpperAmFlagsMeanCurvatureProof

theorem Conjectures.Bsd.UpperAmFlagsMeanCurvature :
    (Conjectures.Bsd.UpperAirMidV1.FlagsRichTally.AmFlagsMeanCurvature) := by
  refine ⟨UpperAmFlagsMeanCurvatureProof.mean_value,
    UpperAmFlagsMeanCurvatureProof.mean_value_sq, ?_, ?_⟩
  · intro V _ _ A X Y Z W
    exact ⟨UpperAmFlagsMeanCurvatureProof.pair_diff_cs A X Y Z W,
      UpperAmFlagsMeanCurvatureProof.d_quad A X Y Z W,
      UpperAmFlagsMeanCurvatureProof.d_triangle A X Y Z,
      UpperAmFlagsMeanCurvatureProof.d_add_le A X Y Z W,
      UpperAmFlagsMeanCurvatureProof.abs_pair_diff_cs A X Y Z W,
      UpperAmFlagsMeanCurvatureProof.abs_d_sub_le A X Y Z,
      UpperAmFlagsMeanCurvatureProof.d_sort_sq A X Y Z W,
      UpperAmFlagsMeanCurvatureProof.d_sup_le A X Y Z,
      UpperAmFlagsMeanCurvatureProof.d_inf_le A X Y Z⟩
  · intro V _ _ A X Y Z W t ht0 ht1
    exact ⟨UpperAmFlagsMeanCurvatureProof.d_seg_sq A X Y Z t ht0 ht1,
      UpperAmFlagsMeanCurvatureProof.d_seg_diag_sq_gap A X Y Z W t ht0 ht1⟩
