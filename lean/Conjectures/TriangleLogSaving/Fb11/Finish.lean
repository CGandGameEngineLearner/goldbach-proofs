import Conjectures.TriangleLogSaving.Fb11.Compare
import Conjectures.TriangleLogSaving.Fb11.Blocks
import Conjectures.TriangleLogSaving.Fb11.Twist

noncomputable section
namespace FB11
open Filter Finset
open scoped Classical

private lemma height_small (ε : ℝ) (he : 0 < ε) : ∀ᶠ X : ℕ in atTop,
    4 * H X ≤ X ∧ 8 * (H X:ℝ) * L X ^ 2 ≤ ε * X := by
  have little := (isLittleO_log_rpow_rpow_atTop (12:ℝ) (by norm_num : (0:ℝ)<1)).def
    (show 0 < min (ε/16) (1/8) by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually little,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)] with X h hx
  change 1 ≤ Real.log X at hx
  have hpos : 0 < Real.log X := by linarith
  have heq : Real.log X ^ (12:ℝ) = Real.log X ^ (12:ℕ) := by
    exact_mod_cast (Real.rpow_natCast (Real.log X) 12)
  rw [heq,Real.rpow_one,Real.norm_of_nonneg (pow_nonneg hpos.le 12),
    Real.norm_of_nonneg (Nat.cast_nonneg X)] at h
  have hlim : L X ^ 12 ≤ min (ε/16) (1/8) * (X:ℝ) := h
  have hu : (H X:ℝ) ≤ 2 * L X ^ 10 := by
    have h₁ : 1 ≤ L X ^ 10 := one_le_pow₀ hx
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.log X ^ 10)).le.trans
      (show L X ^ 10 + 1 ≤ _ by linarith)
  constructor
  · have hs := hlim.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg X))
    have hp : L X ^ 10 ≤ L X ^ 12 := pow_le_pow_right₀ hx (by decide)
    exact_mod_cast (show (4:ℝ) * (H X:ℝ) ≤ X by linarith)
  · have hs := hlim.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg X))
    calc
      _ ≤ 8 * (2 * L X ^ 10) * L X ^ 2 := by gcongr
      _ = 16 * L X ^ 12 := by ring
      _ ≤ _ := by linarith

private lemma scalar_finish {u h x y l k C ε : ℝ}
    (hh : 0 ≤ h) (hx : 0 ≤ x) (hxy : y ≤ 2*x) (hl : 0 < l) (hlk : l ≤ k)
    (hc : 0 < C) (he : 0 < ε) (hs : 8*h*l^2 ≤ ε/4 * x)
    (hbound : u*k ≤ h*(8*h*k) + (ε/(8*C))*h*(C*y/k) + (ε/4)*h*x/l) :
    u ≤ ε*h*x/l^2 := by
  have hk := hl.trans_le hlk
  have h₁ : h * (8*h*k) ≤ ε*h*x/l^2*k/4 := by
    have hq := mul_le_mul_of_nonneg_left hs hh
    field_simp
    linarith
  have h₂ : ε/(8*C)*h*(C*y/k) ≤ ε*h*x/l^2*k/4 := by
    have hxy' := mul_le_mul_of_nonneg_left hxy (sq_nonneg l)
    have hlk' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hlk 2) hx
    have ht := mul_le_mul_of_nonneg_left (show y*l^2 ≤ 2*x*k^2 by nlinarith) hh
    field_simp
    linarith only [ht]
  have h₃ : ε/4*h*x/l ≤ ε*h*x/l^2*k/4 := by
    have ht := mul_le_mul_of_nonneg_left hlk (mul_nonneg hh hx)
    field_simp
    linarith only [ht]
  apply (mul_le_mul_iff_left₀ hk).mp
  have hn : 0 ≤ ε*h*x/l^2*k := by positivity
  linarith only [h₁,h₂,h₃,hn,hbound]

theorem one_band (hg : Grh) (b : ℝ) (hb : exponent b)
    (ε : ℝ) (he : 0 < ε) : ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, valid X Y →
    (∑ n ∈ J X Y, |((obs b n).card:ℝ) - rate b * primeRow Y n|) ≤ ε * H X * X / L X ^ 2 := by
  obtain ⟨C,hC,hm⟩ := toll_mass b hb
  have hc : 0 < C := by linarith
  obtain ⟨Y₀,h₀⟩ := eventually_atTop.mp (hm.and (amp_approx b hb))
  have hconv := blocks_bound hg b hb (f_bound b hb) (major_F hg b hb) (ε/4) (by positivity)
  filter_upwards [eventually_ge_atTop Y₀, eventually_ge_atTop 2,
    height_small (ε/4) (by positivity), hconv, edge_bound b hb, label_eq b hb,
    transfer_sparse (ε/(8*C)) (by positivity)] with X hxy₀ hx hshort hcv hed hla hts
  intro Y hv
  obtain ⟨hm',ha⟩ := h₀ Y (hxy₀.trans hv.1)
  have hl : 0 < L X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hlk : L X ≤ L Y := Real.log_le_log (by exact_mod_cast (show 0 < X by omega))
    (by exact_mod_cast hv.1)
  have hk := hl.trans_le hlk
  have hcard : ((J X Y).card:ℝ) ≤ H X := by
    exact_mod_cast (show (J X Y).card ≤ H X from (card_filter_le _ _).trans (by
      rw [Nat.card_Ico]; omega))
  have h1 : 1 ≤ Y := le_trans (by omega) hv.1
  have h₁ := mul_le_mul_of_nonneg_right hcard (show 0 ≤ 8 * (H X:ℝ) * L Y by positivity)
  have h₂ := (hts Y hv (toll Y b) (fun x _ => toll_nonneg b h1 x)).trans
    (mul_le_mul_of_nonneg_left hm' (by positivity))
  have h₃ := hcv Y hv
  apply scalar_finish (Nat.cast_nonneg (H X)) (Nat.cast_nonneg X)
    (show (Y:ℝ) ≤ 2*X by exact_mod_cast (show Y ≤ 2*X from
      (Nat.le_add_right Y (H X)).trans hv.2)) hl hlk hc he hshort.2
  rw [sum_mul]
  refine (sum_le_sum (fun n hn => compare_one hx hv hn hshort.1 ha
    (hla Y hv n hn) (hed Y hv n hn))).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul]
  exact add_le_add (add_le_add h₁ h₂) h₃

end FB11
end
