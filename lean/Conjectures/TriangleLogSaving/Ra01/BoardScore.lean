import Conjectures.TriangleLogSaving.Ra01.Spread

namespace RAOne.LB.Rule
noncomputable section
open Finset Table Real
variable {k m s : ℕ} (u : Ports k s ≃ Fin m) (E : Fin k → Fin m → Bool)
  (R : Rule ℝ k m s)

def failures := (∑ j, R.miss (colDeg E j)) + ∑ i, R.small (activeDeg E i)
def boardScore :=
  (∑ j, ∑ l, (R.outer (colDeg E j) (colDeg E l)).eval (shared E j l) ((shared E j l)^2)) +
  ∑ i, ∑ j, (R.inner (activeDeg E i) (colDeg E j)).eval (bit (E i j)) 0

lemma boardScore_eq (hm : 0 < m) :
    R.boardScore E = R.score (∑ j, R.col (colDeg E j)) (R.allJ E)
      (R.Vtest (colDeg E) (shared E) 1 R.a) (R.Vtest (colDeg E) (shared E) 2 R.b)
      (∑ j, R.gap (colDeg E j)) (R.failures E) := by
  have h (i : Fin k) := R.sum_inner (colDeg E) hm (activeDeg E i) (fun j => bit (E i j))
  unfold boardScore
  rw [sum_outer _ _ _ hm (shared_same E)]
  simp only [h,sum_sub_distrib,← mul_sum,score,allJ,failures,activeJ]
  ring

lemma miss_nn (x : ℕ) : 0 ≤ R.miss x := by
  by_cases h : R.mass x = 0 <;> simp [miss,h]
lemma small_nn (x : ℕ) : 0 ≤ R.small x := by unfold small; split <;> simp
lemma failures_nn : 0 ≤ R.failures E :=
  (add_nonneg (sum_nonneg fun _ _ => R.miss_nn _) (sum_nonneg fun _ _ => R.small_nn _))

lemma clear (hp : 0 < R.p) (hf : 0 < s → (R.d:ℝ) ≤ m*R.p) (h : R.failures E < 1) :
    (∀ j, 0 < R.T (colDeg E) j) ∧ ∀ i, (R.d:ℝ) ≤ rowsum (R.scaled u E) i := by
  have ha (i) : (R.d:ℝ) ≤ activeDeg E i := by
    have hi := single_le_sum (s:=univ) (fun l _ => R.small_nn (activeDeg E l)) (mem_univ i)
    have h1 := hi.trans_lt (lt_of_le_of_lt
      (le_add_of_nonneg_left (sum_nonneg fun j _ => R.miss_nn (colDeg E j))) h)
    unfold small at h1
    split at h1
    · exact False.elim (lt_irrefl _ h1)
    · exact_mod_cast (le_of_not_gt ‹_›)
  constructor
  · intro j
    have hj := single_le_sum (s:=univ) (fun l _ => R.miss_nn (colDeg E l)) (mem_univ j)
    have h1 := hj.trans_lt (lt_of_le_of_lt
      (le_add_of_nonneg_right (sum_nonneg fun i _ => R.small_nn (activeDeg E i))) h)
    have hn : R.mass (colDeg E j) ≠ 0 := by intro he; simp [miss,he] at h1
    exact lt_of_le_of_ne (by unfold T mass; positivity) (Ne.symm hn)
  · apply by_row u
    · intro i; rw [(scaled_deg u E R i).1]; exact ha i
    · intro i; rw [(scaled_deg u E R i).2]; exact ha i
    · intro i; rw [free_deg]; exact hf (Nat.zero_lt_of_lt i.isLt)

theorem board_bound {P : Plan} (hp : P.Valid) (h : R.Compatible P)
    (hf : 0 < s → (R.d:ℝ) ≤ m*R.p)
    (hx : (∀ j, 0 < R.T (colDeg E) j) →
      log m.factorial - gain (board u E) - (∑ j, log (R.T (colDeg E) j)) +
        s*log R.p ≤ P.μ + ∑ j, R.col (colDeg E j)) :
    m.factorial * (exp (-(P.μ+2)) * R.boardScore E) ≤
      ((solutions (board u E)).card : ℝ) := by
  obtain ⟨ha,hb,hp',hd,hB,hs,hm⟩ := h
  have hm' : 0 < m := by exact_mod_cast (hp.hz.trans hp.hm).trans_eq hm
  have hv := hp'.symm ▸ hp.hp
  have hz : R.z = P.z := by rw [z, Plan.z, ha,hd]
  rw [boardScore_eq _ _ hm',hs]
  refine hp.pointwise hm _ (R.scaled u E) (R.normalized u E) (LB.H u)
    (R.T (colDeg E)) (R.scale u) (R.adjust u E)
    (R.scale_eq u E) (R.scale_range u hv (hp'.symm ▸ hp.hp')) (R.mass_eq u E) (fun _ _ => rfl)
    (blocks_rows u _ _) ?_ ?_ ?_ ?_ (R.failures_nn E) ?_ ?_
  · rw [cov_eq, size_H, ← ha]; rfl
  · rw [cov_eq, size_H, ← hb]; rfl
  · rw [← hB]; rfl
  · rw [← hz,← ha]; exact R.budget_eq u E hm'
  · rw [← hd]; exact R.clear u E hv hf
  · intro e
    rw [sum_log_scale]
    exact hx (R.clear u E hv hf e).1

end
end RAOne.LB.Rule
