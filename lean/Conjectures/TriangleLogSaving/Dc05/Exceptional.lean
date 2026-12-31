import Conjectures.TriangleLogSaving.Dc05.Defs
import Conjectures.TriangleLogSaving.Dc04

-- Uses our verified DC04 rectangle estimate.
open Finset Filter Real
open scoped Classical

namespace Wdg

theorem exceptional (H : ℕ) (hH : 1 ≤ H) : ∀ᶠ Y : ℕ in atTop,
  let good := fun N : ℕ => ∃ Z : ℕ, Y ≤ Z ∧ Z ≤ N ∧ 8*N ≤ 9*Z ∧ Nice Z N
  (((Ico Y (2*Y)).filter (fun N => Even N ∧ ¬good N)).card:ℝ) ≤ Y/(log Y)^H := by
  obtain ⟨y₀, h₀⟩ := Conjectures.TriangleLogSaving.Dc04 (H+12) (by omega)
  filter_upwards [eventually_ge_atTop y₀, eventually_ge_atTop 1024,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 18)]
    with Y hY hbig hlog
  change 18 ≤ log Y at hlog
  intro good
  let Z := fun j : ℕ => Y + j * (Y/8)
  let bad := fun z : ℕ => ((Ico z (2*z)).filter Even).filter fun N => ¬Nice z N
  have cov : (Ico Y (2*Y)).filter (fun N => Even N ∧ ¬good N) ⊆
      (range 9).biUnion (fun j => bad (Z j)) := by
    intro N hN
    obtain ⟨hn, hev, hh⟩ := mem_filter.mp hN
    obtain ⟨hl, hu⟩ := mem_Ico.mp hn
    let j := (N-Y)/(Y/8)
    have hj : j < 9 := (Nat.div_lt_iff_lt_mul (by omega : 0 < Y/8)).mpr (by omega)
    have hz : Z j ≤ N := by
      have := Nat.div_mul_le_self (N-Y) (Y/8)
      unfold Z j
      omega
    have hb : 8*N ≤ 9*Z j := by
      have hm := Nat.mod_lt (N-Y) (by omega : 0 < Y/8)
      have ht := Nat.mod_add_div (N-Y) (Y/8)
      rw [mul_comm (Y/8)] at ht
      unfold Z j
      omega
    have hz' : Y ≤ Z j := Nat.le_add_right _ _
    refine mem_biUnion.mpr ⟨j, mem_range.mpr hj, mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hz, by omega⟩, hev⟩
    · exact fun h => hh ⟨Z j, hz', hz, hb, h⟩
  have each (j : ℕ) (hj : j ∈ range 9) :
      ((bad (Z j)).card : ℝ) ≤ (Y:ℝ)/(log Y)^H / 9 := by
    let z := Z j
    have hz : Y ≤ z := Nat.le_add_right _ _
    have hu : z ≤ 2*Y := by
      have := Nat.mul_le_mul_right (Y/8) (show j ≤ 8 by have := mem_range.mp hj; omega)
      unfold z Z
      omega
    have hzy : log Y ≤ log z := Real.log_le_log (by exact_mod_cast (by omega : 0 < Y))
      (by exact_mod_cast hz)
    have h1 : 1 ≤ log z := by linarith
    have hd := h₀ z (by omega) (by omega)
    extract_lets L J box' ok at hd
    refine le_trans ?_ (hd.trans ?_)
    · apply Nat.cast_le.mpr
      apply card_le_card
      intro N hn
      obtain ⟨hn, hbad⟩ := mem_filter.mp hn
      refine (@Finset.mem_filter ℕ (fun n => ¬ok n) (fun _ => Classical.propDecidable _) J N).mpr ⟨hn, fun hok => hbad ?_⟩
      intro U V u v hU hV hZU hZV huu hub hvv hvb hlo hhi
      exact (hok U V u v hU hV hZU hZV huu hub hvv hvb hlo hhi).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ h1 (by omega : 12 ≤ H+12)))
    · change (z:ℝ) / log z^(H+12) ≤ _
      have hp : 0 < log Y := by linarith
      have hq : 0 < log z := by linarith
      rw [show (Y:ℝ) / log Y^H / 9 = Y / (log Y^H * 9) by ring]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      rw [pow_add]
      have hc : (z:ℝ) ≤ 2*Y := by exact_mod_cast hu
      have ht : 18 ≤ log z^12 := by
        exact (hlog.trans hzy).trans (le_self_pow₀ h1 (by decide : 12 ≠ 0))
      calc
        _ ≤ (2*Y) * (log z^H * 9) := by gcongr
        _ = (Y:ℝ) * (log z^H * 18) := by ring
        _ ≤ _ := by gcongr
  calc
    _ ≤ (((range 9).biUnion (fun j => bad (Z j))).card : ℝ) :=
      Nat.cast_le.mpr (card_le_card cov)
    _ ≤ ∑ j ∈ range 9, ((bad (Z j)).card : ℝ) := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr card_biUnion_le
    _ ≤ ∑ _j ∈ range 9, (Y:ℝ)/(log Y)^H / 9 := sum_le_sum each
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; norm_num; ring

end Wdg
