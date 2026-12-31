import Conjectures.TriangleLogSaving.Dc06.Defs
import Conjectures.TriangleLogSaving.Dc06.Central
import Conjectures.TriangleLogSaving.Dc06.Short

-- Adapted from our earlier DB12 estimates and geometry.
-- Adapted from our earlier DC07 estimates and geometry.
-- Apply our earlier estimate based on EstermannAlmostAllPolylog (registry seed contribution).
open Finset Filter Real
open scoped Classical
namespace Lanes
open Wdg

private theorem midGold {N : ℕ} (hn : 100 ≤ N) : LongE.mid N ⊆ gold N := by
  intro p hp
  obtain ⟨hi,hl,hu,hp,hq⟩ := mem_filter.mp hp
  have hb : 3 ≤ p := by omega
  have hc : N < p.minFac^3 := by
    rw [Nat.Prime.minFac_eq hp, pow_succ]
    exact hl.trans_lt (Nat.mul_lt_mul_of_pos_right (by nlinarith) hp.pos)
  have hs : ¬ ∃ r : ℕ, r^2 = p := by
    rintro ⟨r,hr⟩
    exact (Nat.prime_iff.mp hp).not_isSquare ⟨r,by rw [← sq,hr]⟩
  simp only [gold,fine,mem_filter]
  exact ⟨⟨⟨⟨hi,hl,hu⟩,hq,hc⟩,hs⟩,hp⟩

private theorem manyRoom : ∀ᶠ Y : ℕ in atTop, 10^10*(log Y)^2 ≤ Y := by
  have h := (isLittleO_pow_exp_pos_mul_atTop 2 (show (0:ℝ) < 1 by norm_num)).bound
    (show (0:ℝ) < 1/10^10 by norm_num)
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually h,
    eventually_ge_atTop 1] with Y hy hY
  change ‖log Y ^ 2‖ ≤ 1/10^10 * ‖exp (1*log Y)‖ at hy
  rw [one_mul,exp_log (by positivity),Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)] at hy
  linarith

theorem many (H : ℕ) (hH : 1 ≤ H) : ∀ᶠ Y : ℕ in atTop,
    let goodP := fun N : ℕ => (N:ℝ) ≤ 10^9*(gold N).card*(log Y)^2
    (((Ico Y (2*Y)).filter (fun N => Even N ∧ ¬goodP N)).card:ℝ) ≤ Y/(log Y)^H := by
  obtain ⟨y,hy⟩ := eventually_atTop.1 ((LongE.short (H+1)).and manyRoom)
  filter_upwards [eventually_ge_atTop y, eventually_ge_atTop 100000000,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 100)] with Y hy' hY hL
  change 100 ≤ log Y at hL
  have lp : 0 < log Y := by linarith
  let W := fun i : ℕ => Y + i*(Y/40)
  let E := fun i : ℕ => LongE.thin (7*W i/8)
  have le (i : ℕ) : Y ≤ W i := Nat.le_add_right _ _
  have up (i : ℕ) (hi : i ∈ range 41) : W i ≤ 2*Y := by
    have hi' : i ≤ 40 := by have := mem_range.mp hi; omega
    unfold W
    have h := Nat.mul_le_mul_right (Y/40) hi'
    omega
  have lo (i : ℕ) := log_le_log (by positivity : (0:ℝ) < Y)
    (show (Y:ℝ) ≤ W i by exact_mod_cast le i)
  have bound (i : ℕ) (hi : i ∈ range 41) :
      ((E i).card:ℝ) ≤ Y/(log Y)^(H+1) := by
    have h := (hy (W i) (hy'.trans (le i))).1
    apply h.trans
    have hw : (W i:ℝ) ≤ 2*Y := by exact_mod_cast up i hi
    calc
      _ ≤ (2*(Y:ℝ))/(log Y)^(H+1)/2 := by gcongr; exact le i
      _ = _ := by ring
  intro goodP
  have sub : (Ico Y (2*Y)).filter (fun N => Even N ∧ ¬goodP N) ⊆
      (range 41).biUnion E := by
    intro N hN
    obtain ⟨hn,he,hbad⟩ := mem_filter.mp hN
    obtain ⟨hn1,hn2⟩ := mem_Ico.mp hn
    let i := (N-Y)/(Y/40)
    have iw : i ∈ range 41 := by
      rw [mem_range,Nat.div_lt_iff_lt_mul (by omega)]
      omega
    have il : W i ≤ N := by
      have h : i*(Y/40) ≤ N-Y := Nat.div_mul_le_self _ _
      unfold W
      omega
    have iu : 20*N ≤ 21*W i := by
      have h : N-Y < (i+1)*(Y/40) :=
        (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self i)
      rw [add_mul,one_mul] at h
      unfold W
      omega
    refine mem_biUnion.mpr ⟨i,iw,?_⟩
    by_contra h
    apply hbad
    have h0 := LongE.central (hY.trans (le i)) (hL.trans (lo i)) rfl il iu he h
      (hy (W i) (hy'.trans (le i))).2
    have hh : log (W i) ≤ 2*log Y := by
      have hw : (W i:ℝ) ≤ 2*Y := by exact_mod_cast up i iw
      have hw' : (W i:ℝ) ≤ (Y:ℝ)^2 := hw.trans (by
        have : (100000000:ℝ) ≤ Y := by exact_mod_cast hY
        nlinarith)
      simpa only [log_pow,Nat.cast_ofNat] using log_le_log
        (by exact_mod_cast (show 0 < W i by omega)) hw'
    have hc : ((LongE.mid N).card:ℝ) ≤ (gold N).card :=
      Nat.cast_le.mpr (card_le_card (midGold (by omega)))
    have hl : 0 ≤ log (W i) := lp.le.trans (lo i)
    have h1 : (W i:ℝ) ≤ 1000000*(gold N).card*(2*log Y)^2 := h0.trans (by gcongr)
    have h2 : (N:ℝ) ≤ 2*W i := by exact_mod_cast (show N ≤ 2*W i by omega)
    unfold goodP
    linarith only [h1,h2,mul_nonneg (Nat.cast_nonneg (α := ℝ) (gold N).card) (sq_nonneg (log Y))]
  have h := (card_le_card sub).trans card_biUnion_le
  apply le_trans (Nat.cast_le (α := ℝ) |>.mpr h)
  rw [Nat.cast_sum]
  apply (sum_le_sum bound).trans
  rw [sum_const,card_range,nsmul_eq_mul,pow_succ]
  have : 0 < (log Y)^H := (pow_pos lp 1).trans_le (pow_le_pow_right₀ (by linarith) hH)
  rw [div_mul_eq_div_div,← mul_div_assoc,div_le_iff₀ lp]
  exact mul_le_mul_of_nonneg_right (by norm_num; linarith) (by positivity) |>.trans_eq (mul_comm _ _)

end Lanes
