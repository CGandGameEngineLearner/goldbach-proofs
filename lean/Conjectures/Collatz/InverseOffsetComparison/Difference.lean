import Conjectures.Collatz.InverseOffsetComparison.Conditional

noncomputable section
namespace IOC
open Finset

variable {f : ℕ → ℝ} {w : ℕ}

private theorem avg_bound {C : ℝ} {x : ℕ} (h : ∀ a : ℕ, a ≤ 54 → |f (x+a)| ≤ C) :
    |avg f x| ≤ C := by
  rw [avg,abs_div,abs_of_pos (by norm_num : (0:ℝ)<54),div_le_iff₀ (by norm_num : (0:ℝ)<54)]
  calc
    _ ≤ ∑ a : Fin 54, |f (x+step a)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin 54, C := sum_le_sum (fun a _ => h _ (step_le a))
    _ = _ := by simp; ring

theorem diff_avg (a : ℕ) (f : ℕ → ℝ) : diff a (avg f) = avg (diff a f) := by
  funext x
  simp only [diff,avg,add_right_comm x a,sum_sub_distrib,sub_div]

theorem smooth_avg (hf : Smooth w f) : Smooth w (avg f) := by
  constructor
  · intro x a ha
    rw [diff_avg]
    exact avg_bound (fun _ _ => hf.1 _ _ ha)
  · intro x a b c ha hb hc
    rw [diff_avg,diff_avg,diff_avg]
    exact avg_bound (fun _ _ => hf.2 _ _ _ _ ha hb hc)

private theorem centered_bound {C : ℝ} {x a : ℕ} (ha : a ≤ 54)
    (h : ∀ u : ℕ, u ≤ 54 → |diff u f x| ≤ C) :
    |centered f x a| ≤ 2 * C := by
  have he : avg (fun z => f z - f x) x = avg f x - f x := by
    simp only [avg,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    ring
  have ha' : |avg f x - f x| ≤ C := by
    rw [← he]
    exact avg_bound (fun u hu => h _ hu)
  rw [centered,← sub_sub_sub_cancel_right (f (x+a)) (avg f x) (f x),two_mul]
  exact (abs_sub _ _).trans (add_le_add (h _ ha) ha')

private theorem diff_centered (a c : ℕ) (f : ℕ → ℝ) :
    diff a (fun x => centered f x c) = fun x => centered (diff a f) x c := by
  funext x
  simp only [centered,← diff_avg,diff,add_right_comm x a]
  ring

theorem price_one (hf : Smooth w f) (x a : ℕ) (ha : a ≤ 54) :
    |centered f x a| ≤ 2 * (108 / (w:ℝ)) := centered_bound ha (hf.1 x)

/-- Subtracting the two terms which omit one of the previous two coordinates
and adding back their overlap exposes a third finite difference. -/
theorem price_three (hf : Smooth w f) (x a b c : ℕ)
    (ha : a ≤ 54) (hb : b ≤ 54) (hc : c ≤ 54) :
    |centered f (x+a+b) c - centered f (x+a) c - centered f (x+b) c + centered f x c|
       ≤ 2 * (108 / (w:ℝ)) ^ 3 := by
  have he : centered f (x+a+b) c - centered f (x+a) c - centered f (x+b) c + centered f x c =
      diff a (diff b (fun z => centered f z c)) x := by
    dsimp [diff]
    ring
  rw [he,diff_centered,diff_centered]
  exact centered_bound hc (fun u hu => hf.2 x u a b hu ha hb)

end IOC
end
