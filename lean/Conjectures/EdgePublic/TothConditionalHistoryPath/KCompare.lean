import Conjectures.EdgePublic.TothConditionalHistoryPath.KInit
import Conjectures.EdgePublic.TothConditionalHistoryPath.KFinish

namespace Path765
open RefreshPath
open TothMixing (PN)
theorem ideal_compare {k : ℕ} (hk : 16 ≤ k)
    (η lam u q : ℝ) (hη : 1/8 ≤ η) (hη' : η ≤ 1)
    (hl : 0 ≤ lam) (hl' : lam ≤ 1) (hu : 1/4 ≤ u) (hu' : u ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1)
    (F : List (ℕ → ℝ) → ℝ) (hf : observable F)
    (n : ℕ) (hn : (n : ℝ) ≤ Real.sqrt (k : ℝ) / 8)
    (x : ℕ → ℝ) (hx : RefreshPath.State x) (π : Equiv.Perm (Fin k)) :
    |ideal η lam F n x - finitePath k u q F n π| ≤
      200 * (1 + (n:ℝ)) *
        (distK k u x π + |η - u| + |lam - q| + 1 / Real.sqrt (k : ℝ)) := by
  have hk0 : 0 < k := by omega
  have hk' : (0:ℝ) < k := by positivity
  have hu0 : 0 ≤ u := by linarith
  let D := distK k u x π
  let E := D + |η-u| + 2*(n:ℝ)/k + 1/Real.sqrt (k:ℝ)
  have hd : 0 ≤ D := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have he : 1 / (k:ℝ) ≤ E := by
    have hs : Real.sqrt (k:ℝ) ≤ k := by
      nlinarith [Real.mul_self_sqrt hk'.le,show (16:ℝ) ≤ k by exact_mod_cast hk]
    exact (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hk') hs).trans
      (le_add_of_nonneg_left (by positivity))
  have hn0 : 0 ≤ E := (by positivity : (0:ℝ) ≤ 1/k).trans he
  have hi : preD (k+2*n) x (scl η (PN k π)) ≤ E :=
    (preInit hk η u n x hx π).trans (le_add_of_nonneg_right (by positivity))
  have ha := ir_diff hk0 hη hη' hl hl' hu0 hu' hq hq' hf he n le_rfl hx
    (TothMixing.PN_state hk0 π) (pn_vanish π) hi
    (Seen.refl [] (add_nonneg hn0 (abs_nonneg _)))
  have hb := rp_kn hk0 hu0 hu' hq hq' hf n [] π
  rw [abs_sub_comm] at hb
  change |ip η lam F n [] x - recPath k u q F n [] π| ≤ _
  exact (abs_sub_le _ (rp u q F n [] (PN k π)) _).trans
    ((add_le_add ha hb).trans (kfinish hk hn D |η-u| |lam-q| hd (abs_nonneg _) (abs_nonneg _)))

end Path765
