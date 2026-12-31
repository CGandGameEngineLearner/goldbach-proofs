import Conjectures.TriangleLogSaving.Gv03.Model
import Conjectures.TriangleLogSaving.Gv03.Sandwich

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace CellP

theorem moment : ∀ (k : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ n : ℕ in atTop,
  |(∑ x ∈ bigB n, tw (n-x) * ((seen n x - 1).choose k : ℝ)) -
    (seg n).card * expo (rate n) k| ≤ δ * (seg n).card := by
  intro k δ hd
  filter_upwards [geom, model k (δ/2) (by positivity)] with n hg hm
  obtain ⟨hn,ht,hy,_,hh,_⟩ := hg
  obtain ⟨d,hc,hq⟩ := hm
  let w := fun x => tw (n-x) * ((seen n x - 1).choose k : ℝ)
  let F := range (freq n + 1)
  let v := expo (rate n) k
  have hmain (a : ℕ) (ha : a ∈ F) :
      |(∑ x ∈ block n a, w x) - (block n a).card * v| ≤ d + δ / 2 * (block n a).card := by
    obtain ⟨hl,hu⟩ := squeezeBlock n a k hn ht hy hh ⟨stepM n, by simp [step,two_mul]⟩
    have h1 := (abs_le.mp (hq a ha (freq n) le_rfl (by omega))).1
    have h2 := (abs_le.mp (hq a ha (freq n+1) (by omega) le_rfl)).2
    dsimp only [w,v]
    exact abs_le.mpr ⟨by linarith only [hl,h1], by linarith only [hu,h2]⟩
  have hc' : (∑ a ∈ F, ((block n a).card:ℝ)) = (seg n).card := by
    simpa [F] using cells n hn hh (fun _ => 1)
  have hb : (∑ x ∈ bigB n, w x) = ∑ x ∈ seg n, w x := by
    apply sum_subset (filter_subset _ _)
    intro x hx h
    have hp : ¬(n-x).Prime := fun p => h (mem_filter.mpr ⟨hx,p⟩)
    simp [w, tw, hp]
  change |(∑ x ∈ bigB n, w x) - (seg n).card * v| ≤ _
  rw [hb, ← cells n hn hh w, ← hc', sum_mul, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hmain).trans ?_)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, hc']
  simp only [F, card_range]
  linarith

end CellP
