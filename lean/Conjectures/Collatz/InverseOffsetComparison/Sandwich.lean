import Conjectures.Collatz.InverseOffsetComparison.Conditional
import Conjectures.Collatz.InverseOffsetComparison.Threshold
import Conjectures.Collatz.InverseOffsetComparison.Smooth
import Conjectures.Collatz.InverseOffsetComparison.Binomial

noncomputable section
open Finset
namespace IOC

theorem sandwich {k y : ℕ} (hk : 0 < k) (hy : y % 3 ≠ 0) (h : Fin k → ℕ)
    (m w : ℕ) (hw : 0 < w)
    (hc : ∀ f : ℕ → ℝ, Smooth w f →
      |(∑ v ∈ offsets y h, f (cost v)) / ((offsets y h).card:ℝ) -
       (∑ v : Sample k, f (cost v)) / ((univ : Finset (Sample k)).card:ℝ)| ≤
        4 * (108 / (w:ℝ)) + 2 * (k:ℝ) * (108 / (w:ℝ)) ^ 3) :
    (let F : Finset (Sample k) → ℝ := fun S =>
      ((S.filter (fun v => cost v ≤ m)).card : ℝ) / (S.card : ℝ)
     |F (offsets y h) - F univ| ≤
       4 * (108 / (w:ℝ)) + 2 * (k:ℝ) * (108 / (w:ℝ)) ^ 3 +
         2 * ((6*w+1:ℕ):ℝ) / Real.sqrt ((k:ℝ)+1)) := by
  intro F
  let V := (univ : Finset (Sample k))
  let A := offsets y h
  let E := fun (S : Finset (Sample k)) (g : ℕ → ℝ) =>
    (∑ v ∈ S, g (cost v)) / (S.card:ℝ)
  let L := 4 * (108 / (w:ℝ)) + 2 * (k:ℝ) * (108 / (w:ℝ)) ^ 3
  let R := 2 * ((6*w+1:ℕ):ℝ) / Real.sqrt ((k:ℝ)+1)
  obtain ⟨lo,hi,slo,shi,hold,hband⟩ := smoothing m w hw
  have hu (S : Finset (Sample k)) (hs : 0 < S.card) :
      E S lo ≤ F S ∧ F S ≤ E S hi := by
    have hcast : 0 ≤ (S.card:ℝ) := (Nat.cast_pos.mpr hs).le
    have he : F S = E S (hit m) := by unfold F E hit; rw [sum_boole]
    rw [he]
    exact ⟨div_le_div_of_nonneg_right
      (sum_le_sum (fun v _ => (hold (cost v)).1)) hcast,
      div_le_div_of_nonneg_right (sum_le_sum (fun v _ => (hold (cost v)).2)) hcast⟩
  have hb : E V hi - E V lo ≤ R := by
    unfold E
    rw [← sub_div, ← sum_sub_distrib]
    have hs := sum_le_sum (s:=V) (fun v _ => hband (cost v))
    rw [sum_boole] at hs
    exact (div_le_div_of_nonneg_right hs (Nat.cast_nonneg V.card)).trans
      (band k (m-3*w) (6*w+1))
  obtain ⟨al,au⟩ := hu A (offsets_pos hk hy h)
  obtain ⟨vl,vu⟩ := hu V (card_pos.mpr univ_nonempty)
  have hl : -L ≤ E A lo - E V lo := (abs_le.mp (hc lo slo)).1
  have hh : E A hi - E V hi ≤ L := (abs_le.mp (hc hi shi)).2
  change |F A - F V| ≤ L + R
  exact abs_le.mpr ⟨by linarith only [al,vu,hl,hb],by linarith only [au,vl,hh,hb]⟩

end IOC
end
