import Conjectures.TriangleLogSaving.Gi03.Bridge
import Conjectures.TriangleLogSaving.Gi03.Move

noncomputable section
namespace GIB
open Filter Finset FB11
open scoped Classical

private theorem mean_sum {f g : ℕ → ℕ → ℕ → ℂ} (hf : Mean f) (hg : Mean g) :
    Mean fun X Y n => f X Y n + g X Y n := by
  intro δ hδ
  filter_upwards [hf (δ/2) (half_pos hδ), hg (δ/2) (half_pos hδ)] with X ha hb
  intro Y hv B hB
  rw [sum_add_distrib]
  exact (norm_add_le _ _).trans ((add_le_add (ha Y hv B hB) (hb Y hv B hB)).trans_eq
    (by ring))

private theorem change_mean {s : ℕ → Rows} (hs : family s) :
    Mean fun _X Y n => (actual (s n) n : ℂ) - actual (s (anchor Y)) n := by
  intro δ hδ
  filter_upwards [move_bound δ hδ,log_grows.eventually (eventually_gt_atTop 0)] with X hm hL
  intro Y hv B hB
  have hc : (B.card:ℝ) ≤ H X := by
    have hle : B ⊆ Ico Y (Y+H X) := hB.trans (filter_subset _ _)
    exact_mod_cast (show B.card ≤ H X by simpa using card_le_card hle)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ B, δ * X / L X := by
      refine sum_le_sum fun n hn => ?_
      rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
      exact hm Y hv n (hB hn) s hs
    _ = (B.card:ℝ) * (δ * X / L X) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (H X:ℝ) * (δ * X / L X) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

private theorem total_mean (hg : Grh) {s : ℕ → Rows} {d : ℝ}
    (hs : family s) (ht : Tracks s d) :
    Mean fun X Y n => (actual (s n) n : ℂ) - (d:ℂ) * proxy X Y n := by
  have h := mean_sum (change_mean hs) (mean_sum (arc_mean hg hs) (model_mean hs ht))
  simp only [sub_add_sub_cancel] at h
  exact h

private theorem real_sum {f : ℕ → ℂ} (B : Finset ℕ) :
    |∑ n ∈ B, (f n).re| ≤ ‖∑ n ∈ B, f n‖ := by
  rw [← Complex.re_sum]
  exact Complex.abs_re_le_norm _

private theorem tails (T : Finset ℕ) (f : ℕ → ℝ) (u b : ℝ) (hu : 0 < u)
    (h : ∀ B : Finset ℕ, B ⊆ T → |∑ n ∈ B, f n| ≤ b*u) :
    ((T.filter fun n => u < |f n|).card : ℝ) ≤ b + b := by
  let P := T.filter fun n => u < f n
  let N := T.filter fun n => f n < -u
  have hp : (P.card:ℝ) ≤ b := by
    apply le_of_mul_le_mul_right _ hu
    calc
      _ = ∑ _n ∈ P, u := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ n ∈ P, f n := sum_le_sum fun n hn => (mem_filter.mp hn).2.le
      _ ≤ _ := (le_abs_self _).trans (h P (filter_subset _ _))
  have hn : (N.card:ℝ) ≤ b := by
    apply le_of_mul_le_mul_right _ hu
    calc
      _ = ∑ _n ∈ N, u := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ n ∈ N, -f n := sum_le_sum fun n hn =>
        (le_neg.mpr (mem_filter.mp hn).2.le)
      _ ≤ _ := by rw [sum_neg_distrib]; exact (neg_le_abs _).trans (h N (filter_subset _ _))
  have sub : (T.filter fun n => u < |f n|) ⊆ P ∪ N := by
    intro n hx
    obtain ⟨hm,hh⟩ := mem_filter.mp hx
    simp only [P,N,mem_union,mem_filter]
    rcases lt_abs.mp hh with h|h
    · exact .inl ⟨hm,h⟩
    · exact .inr ⟨hm,by linarith⟩
  exact le_trans (by exact_mod_cast ((card_le_card sub).trans (card_union_le P N)))
    (add_le_add hp hn)

def exc (s : ℕ → Rows) (d t : ℝ) (X Y : ℕ) :=
  (J X Y).filter fun n => t*X/L X < |actual (s n) n - d*(proxy X Y n).re|

theorem exception_small (hg : Grh) {s : ℕ → Rows} {d : ℝ}
    (hs : family s) (ht : Tracks s d) {t ε : ℝ} (h : 0 < t) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, valid X Y → ((exc s d t X Y).card : ℝ) ≤ ε * H X := by
  filter_upwards [total_mean hg hs ht (ε*t/2) (by positivity),
    log_grows.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with X hs' hl hx
  intro Y hv
  unfold exc
  refine le_trans (tails _ _ _ (ε*H X/2) (by positivity) ?_) (by ring_nf; exact le_rfl)
  intro B hB
  have hr := real_sum (f := fun n => (actual (s n) n : ℂ) - (d:ℂ) * proxy X Y n) B
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero] at hr
  refine hr.trans ((hs' Y hv B hB).trans_eq ?_)
  ring

end GIB
end
