import Conjectures.TriangleLogSaving.Da09.Bill
import Conjectures.TriangleLogSaving.Da09.Prime
import Conjectures.TriangleLogSaving.Da09.Center
import Conjectures.TriangleLogSaving.Dc04

-- Uses our verified DC04 rectangle estimate.
open Finset Filter Real
open scoped Classical
namespace Lad

theorem pick (K : ℕ) (hk : 1 ≤ K) :
    ∃ (Y N : ℕ) (h : ℝ), 1024 ≤ Y ∧ 100000000 ≤ Y ∧ Y ≤ N ∧ 4*N ≤ 5*Y ∧ Even N ∧
    0 < h ∧ h*K ≤ 1/100000 ∧ (8:ℝ)^K * (1+10000*h) ≤ N ∧ 1 ≤ h^4 * Y ∧
    1 ≤ (gold N).card ∧ Fit Y N 12 ∧ 100 ≤ log Y ∧ (K:ℝ) ≤ log Y ∧
    24*(log Y)^2 ≤ h^2*(log Y)^12 ∧ 128*(log Y)^3 ≤ h^2*Y ∧
    (∀ U : ℝ, 100 ≤ U → (Y:ℝ) ≤ U^4 → (1+h)*U ≤ Y → h/2 ≤ freq Y h U Set.univ) := by
  let h : ℝ := 1/(100000*K)
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast hk
  have kp : 0 < (K:ℝ) := by linarith
  have hh : 0 < h := by unfold h; positivity
  have hs : h*K ≤ 1/100000 := by unfold h; field_simp; exact le_rfl
  have ht : h ≤ 1 := by nlinarith
  obtain ⟨y₀, hc⟩ := Conjectures.TriangleLogSaving.Dc04 12 (by decide)
  have hlog : Tendsto (fun Y : ℕ => log Y) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hg := (isLittleO_log_rpow_rpow_atTop (3:ℕ) (show (0:ℝ) < 1 by norm_num)).bound
    (show 0 < h^2/128 by positivity)
  have hit : ∀ᶠ Y : ℕ in atTop, ∃ N : ℕ, ∃ a : ℝ, 1024 ≤ Y ∧ 100000000 ≤ Y ∧ Y ≤ N ∧
      4*N ≤ 5*Y ∧ Even N ∧ 0 < a ∧ a*K ≤ 1/100000 ∧ (8:ℝ)^K * (1+10000*a) ≤ N ∧
      1 ≤ a^4 * Y ∧ 1 ≤ (gold N).card ∧ Fit Y N 12 ∧ 100 ≤ log Y ∧ (K:ℝ) ≤ log Y ∧
      24*(log Y)^2 ≤ a^2*(log Y)^12 ∧ 128*(log Y)^3 ≤ a^2*Y ∧
      (∀ U : ℝ, 100 ≤ U → (Y:ℝ) ≤ U^4 → (1+a)*U ≤ Y → a/2 ≤ freq Y a U Set.univ) := by
    filter_upwards [center, prime, eventually_ge_atTop y₀, eventually_ge_atTop 100000000,
      hlog.eventually (eventually_ge_atTop 100), hlog.eventually (eventually_ge_atTop (K:ℝ)),
      hlog.eventually (eventually_ge_atTop (24/h^2)), hlog.eventually (eventually_ge_atTop (2/h)),
      tendsto_natCast_atTop_atTop.eventually hg,
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/h^4)),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((8:ℝ)^K*(1+10000*h)))]
      with Y hcenter hprime hy₀ hy hl hkY htY hfY hsmall haY hbY
    have hb : 1024 ≤ Y := by omega
    have hd := hc Y hy₀ hb
    extract_lets L J box' ok at hd
    obtain ⟨N,hn,hev,hnl,hnu,hgold⟩ := hcenter _ hd
    have hyn : Y ≤ N := by omega
    have hfit : Fit Y N 12 := by
      by_contra hbad
      apply hn
      exact (@Finset.mem_filter ℕ (fun n => ¬ok n) (fun _ => Classical.propDecidable _) J N).mpr
        ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨hyn,by omega⟩,hev⟩,hbad⟩
    refine ⟨N,h,hb,hy,hyn,hnu,hev,hh,hs,hbY.trans (Nat.cast_le.mpr hyn),?_,hgold,hfit,
      hl,hkY,?_,?_,?_⟩
    · exact (div_le_iff₀' (by positivity : 0 < h^4)).mp haY
    · have ht' := (div_le_iff₀' (by positivity : 0 < h^2)).mp htY
      calc
        _ ≤ (h^2 * log Y) * (log Y)^2 := mul_le_mul_of_nonneg_right ht' (sq_nonneg _)
        _ = h^2*(log Y)^3 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by decide)) (sq_nonneg _)
    · simp only [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg (show 0 ≤ log Y by linarith) 3),
        abs_of_nonneg (Nat.cast_nonneg Y : 0 ≤ (Y:ℝ))] at hsmall
      linarith
    · intro U hu h4 huY
      have hU : 0 < U := by linarith
      have hsum := (abs_le.mp (hprime U _ hu h4 (by nlinarith) (by nlinarith) huY)).1
      have ht' := (div_le_iff₀' hh).mp hfY
      have hm : 2 ≤ h * (log Y)^12 :=
        ht'.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith) (by decide)) hh.le)
      have he : U/(log Y)^12 ≤ h/2*U := by
        apply (div_le_iff₀ (pow_pos (by linarith : 0 < log Y) 12)).mpr
        linarith [mul_le_mul_of_nonneg_right hm hU.le]
      simp only [freq, band, Set.mem_univ, filter_true]
      apply (le_div_iff₀ hU).mpr
      linarith
  exact hit.exists

end Lad
