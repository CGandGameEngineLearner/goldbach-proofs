import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup004

-- Link
noncomputable section
namespace DM
open Grid UpperHalfPlane Finset DeltaRankin DRMeasure MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical

def Link (n : ℕ) (P Q : View) : Prop :=
  ∃ e : Label n ≃ Label n, ∀ q : Label n, ∀ z : ℍ, ∀ w : ℂ, ‖w‖ ≤ 1 →
    sample P z q w = sample Q z (e q) w

variable {n : ℕ} {P Q : View} {T B C H R S : ℝ} {z : ℍ}

lemma Link.refl (n : ℕ) (P : View) : Link n P P :=
  ⟨Equiv.refl _,fun _ _ _ _ => rfl⟩

lemma Frame.link (h : Frame n C Q) (g : SL) : Link n (pull Q g) Q := by
  refine ⟨Equiv.mulLeft (label n g),fun q z w hw => ?_⟩
  change pull (pull Q g) (lift q) z w = pull Q (lift (label n g * q)) z w
  rw [← pull_mul]
  exact h.sample_same _ _ (by rw [map_mul,label_lift,label_lift]) _ _ hw

lemma Link.test (e : Link n P Q) (z : ℍ) (T : ℝ) :
    ∃ σ : Label n ≃ Label n, ∀ q : Label n,
      shape (sample P z q) T z = shape (sample Q z (σ q)) T z := by
  obtain ⟨σ,f⟩ := e
  exact ⟨σ,fun q => funext fun x => by rw [shape,shape,stamp,stamp,f q z _ (turn_bd _)]⟩

lemma lower_length [NeZero n] (hH : 1 ≤ H) (hr : n * H^2 ≤ R) : 1 ≤ R := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  exact (one_le_mul_of_one_le_of_one_le hn (one_le_pow₀ hH)).trans hr

lemma Link.fold [NeZero n] (e : Link n P Q) (h : Frame n C P) (g : Frame n C Q)
    (ht : 2 ≤ T) (hz : z ∈ ModularGroup.fdo)
    (hT : T ≤ B) (hC : C ≤ B) (hy : z.im ≤ B)
    (hH : 1 ≤ H) (hr : n * H^2 ≤ R) (hs : n * H^2 ≤ S) :
    ‖folded (seed n P T R) z - folded (seed n Q T S) z‖ ≤
      (n:ℝ)^4 * (324 * (64*B^3)^3 / H) := by
  have hR := zero_lt_one.trans_le (lower_length hH hr)
  have hS := zero_lt_one.trans_le (lower_length hH hs)
  have hB := (h.pat z).one.trans hC
  obtain ⟨σ,a⟩ := e.test z T
  refine le_trans (b := ‖(2:ℂ) * (folded (seed n P T R) z - folded (seed n Q T S) z)‖) ?_ ?_
  · rw [norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) (by norm_num)
  rw [mul_sub,← h.expansion ht hR hz,← g.expansion ht hS hz,
    ← Equiv.sum_comp σ (marked n Q z T S),← sum_sub_distrib]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ _q : Label n, 324 * (64*B^3)^3 / H := by
      refine sum_le_sum fun q _ => ?_
      exact Grid.compare ((pull_pattern h.pat (lift q) z).test ht hz hT hC hy)
        ((pull_pattern g.pat (lift (σ q)) z).test ht hz hT hC hy) (bottom_prim q)
        (bottom_prim (σ q)) hH hr hs (congrArg (fun f => ∫ x, f x) (a q))
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast label_card n) (by positivity)

end DM
end
