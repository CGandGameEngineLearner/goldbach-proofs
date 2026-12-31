import Conjectures.TriangleLogSaving.Gi03.MoveCuts

noncomputable section
open Finset Filter FB11
open scoped Classical
namespace GIB
namespace Move

private lemma theta_pos (q : ℕ) : 0 ≤ theta q := by
  unfold theta
  split
  · exact Real.log_natCast_nonneg q
  · exact le_rfl

private lemma theta_upper {X n : ℕ} (hX : 1 ≤ X) (hn : n ≤ 2*X) (v : ℕ) :
    theta (n-v) ≤ L X + 1 := by
  unfold theta
  split
  · exact upper_log hX ((Nat.sub_le n v).trans hn)
  · exact add_nonneg (Real.log_natCast_nonneg X) zero_le_one

private lemma diff_weight {R S : Rows} {X n j : ℕ} (hR : R ⊆ rows j)
    (hX : 1 ≤ X) (hn : n ≤ 2*X) {V : Finset ℕ}
    (hc : ∀ u ∈ R \ S, u.1*u.2 ∈ V) :
    actual R n - actual S n ≤ (2:ℝ) * V.card * (L X + 1) := by
  have hd : Disjoint (R \ S) S := by
    exact disjoint_left.mpr fun _ hx => (mem_sdiff.mp hx).2
  have hu : R ⊆ (R \ S) ∪ S := by
    intro u hx
    by_cases hm : u ∈ S
    · exact mem_union_right _ hm
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hm⟩)
  have hsum : actual R n ≤ actual (R \ S) n + actual S n := by
    unfold actual
    rw [← sum_union hd]
    exact sum_le_sum_of_subset_of_nonneg hu fun _ _ _ => theta_pos _
  have hcard : (R \ S).card ≤ 2*V.card :=
    card_le_mul_card_image_of_maps_to (f := fun u : ℕ × ℕ => u.1*u.2) hc 2
      (fun v _ => fiber_le (sdiff_subset.trans hR) v)
  calc
    _ ≤ actual (R \ S) n := sub_le_iff_le_add.mpr hsum
    _ ≤ ∑ _u ∈ R \ S, (L X + 1) := sum_le_sum fun u _ => theta_upper hX hn (u.1*u.2)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
        (add_nonneg (Real.log_natCast_nonneg X) zero_le_one)

private lemma height (δ : ℝ) (hd : 0 < δ) : ∀ᶠ X : ℕ in atTop,
    1 ≤ X ∧ 1 ≤ H X ∧ H X ^ 4 ≤ X ∧ 1 ≤ L X ∧
      20*(L X)^2 ≤ δ*(H X:ℝ) := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop ((40:ℕ):ℝ) (by norm_num : (0:ℝ) < 1)).def
    (show 0 < (1:ℝ)/16 by norm_num)
  have hlog : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually hsmall,
    hlog.eventually (eventually_ge_atTop 1),hlog.eventually (eventually_ge_atTop (20/δ))]
    with X hX ht hl hx
  have hlo : 0 ≤ Real.log X := Real.log_natCast_nonneg X
  have hh : L X ^ 10 ≤ (H X:ℝ) := Nat.le_ceil _
  have hu : (H X:ℝ) ≤ 2 * L X ^ 10 := by
    have h₁ : 1 ≤ L X ^ 10 := one_le_pow₀ hl
    have h₂ : (H X:ℝ) < L X ^ 10 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  refine ⟨hX,?_,?_,hl,?_⟩
  · exact_mod_cast (one_le_pow₀ hl (n := 10)).trans hh
  · rw [Real.rpow_natCast, Real.rpow_one, Real.norm_of_nonneg (pow_nonneg hlo 40),
      Real.norm_of_nonneg (Nat.cast_nonneg X)] at ht
    have hl₄₀ : L X ^ 40 ≤ 1/16 * (X:ℝ) := ht
    have hhx : (H X:ℝ)^4 ≤ X := by
      calc
        _ ≤ (2*L X^10)^4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hu 4
        _ = 16 * L X^40 := by ring
        _ ≤ _ := by linarith only [hl₄₀]
    exact_mod_cast hhx
  · calc
      _ ≤ (L X * δ)*L X^2 :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp hx) (sq_nonneg _)
      _ = δ * L X^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((pow_le_pow_right₀ hl (show 3 ≤ 10 by decide)).trans hh) hd.le

private lemma scale {δ : ℝ} (hd : 0 < δ) {X h k : ℕ} (hh : 1 ≤ h)
    (hl : 1 ≤ L X) (ha : h^4 ≤ X) (hk : k ≤ 2*h + 3*(X/h))
    (hδ : 20*(L X)^2 ≤ δ*(h:ℝ)) :
    (2:ℝ) * k * (L X + 1) ≤ δ * X / L X := by
  have hle : h ≤ X/h := by
    rw [Nat.le_div_iff_mul_le hh,← sq]
    exact (Nat.pow_le_pow_right hh (by decide : 2 ≤ 4)).trans ha
  have hl' : 0 < L X := zero_lt_one.trans_le hl
  have hq : (k:ℝ) ≤ 5*((X/h:ℕ):ℝ) := by exact_mod_cast (show k ≤ 5*(X/h) by omega)
  have hdv : (h:ℝ)*((X/h:ℕ):ℝ) ≤ X := by
    exact_mod_cast Nat.mul_div_le X h
  rw [le_div_iff₀ hl']
  calc
    _ ≤ 2 * (5*((X/h:ℕ):ℝ)) * (2 * L X) * L X := by
      have : L X + 1 ≤ 2 * L X := by linarith
      gcongr
    _ = 20*(L X)^2 * ((X/h:ℕ):ℝ) := by ring
    _ ≤ δ*(h:ℝ) * ((X/h:ℕ):ℝ) := mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hdv hd.le

theorem finish : MoveBound := by
  intro δ hd
  filter_upwards [height δ hd] with X hx
  obtain ⟨hX,hh,ha,hl,hδ⟩ := hx
  intro Y hv n hn s hs
  obtain ⟨h₀,h₁,h₂,h₃⟩ := from_window hv hn
  obtain ⟨V,hV,hc⟩ := change_cover h₀ h₁ h₃.le
    (h₂.le.trans (Nat.add_le_add_right (anchor_low Y) _)) hh ha hs
  have hscale := scale hd hh hl ha hV hδ
  rw [abs_sub_le_iff]
  constructor
  · apply le_trans _ hscale
    apply diff_weight (family_sub hs _) hX h₃.le
    intro u hu
    obtain ⟨h,hh'⟩ := mem_sdiff.mp hu
    exact hc u (fun hiff => hh' (hiff.mp h))
  · apply le_trans _ hscale
    apply diff_weight (family_sub hs _) hX h₃.le
    intro u hu
    obtain ⟨h,hh'⟩ := mem_sdiff.mp hu
    exact hc u (fun hiff => hh' (hiff.mpr h))

end Move

theorem move_bound : MoveBound := Move.finish

end GIB
end
