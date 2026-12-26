import Conjectures.Goldbach.SurplusAffineHingeMove.HPeelReflect
namespace NianAffineMove.Peel
open Finset
noncomputable section
variable {N p : ℕ} {P : Finset ℕ} {h z : ℝ}

def below (P : Finset ℕ) (j : ℕ) := P.filter (· < j)
def above (P : Finset ℕ) (j : ℕ) := P.filter (j < ·)

/-- Sort nonempty subsets by their largest prime. -/
lemma left_telescope (N : ℕ) (P : Finset ℕ) (z : ℝ) :
    left N P z = max 0 (-z) - ∑ j ∈ P, left N (below P j) (z - u N j) := by
  induction P using Finset.induction_on_max with
  | empty => simp
  | insert p P hp ih =>
    have hpt : p ∉ P := fun h => (hp p h).false
    have hb : below (insert p P) p = P := by
      ext j
      simp only [below, mem_filter, mem_insert]
      constructor
      · rintro ⟨rfl|hj,hlt⟩
        · exact (lt_irrefl _ hlt).elim
        · exact hj
      · exact fun hj => ⟨Or.inr hj, hp j hj⟩
    have hb' : ∀ j ∈ P, below (insert p P) j = below P j := by
      intro j hj
      unfold below
      rw [filter_insert,ite_eq_right (not_lt.mpr (hp j hj).le)]
    rw [left_insert _ hpt,sum_insert hpt,hb,
      sum_congr (s₁ := P) (s₂ := P) rfl
        (show ∀ j ∈ P, left N (below (insert p P) j) (z-u N j) =
          left N (below P j) (z-u N j) from fun j hj => by rw [hb' j hj])]
    linarith only [ih]

lemma swing_telescope (N : ℕ) (P : Finset ℕ) (b : Bool) (hz : 0 ≤ z) (hh : 0 ≤ z+h) :
    swing b h (left N P) z ≤ ∑ j ∈ P, swing b h (left N (below P j)) (z-u N j) := by
  cases b
  · simp only [swing,Bool.false_eq_true,ite_false]
    rw [left_telescope,max_eq_left (neg_nonpos.mpr hz),zero_sub,abs_neg]
    exact abs_sum_le_sum_abs _ _
  · simp only [swing,ite_true]
    rw [left_telescope,left_telescope N P (z+h),max_eq_left (neg_nonpos.mpr hz),
      max_eq_left (neg_nonpos.mpr hh),zero_sub,zero_sub,neg_sub_neg,abs_sub_comm,← sum_sub_distrib]
    simp_rw [show ∀ j : ℕ, z + h - u N j = z - u N j + h from fun _ => by ring]
    exact abs_sum_le_sum_abs _ _

lemma swing_chain (N : ℕ) (b : Bool) (hp : p ∉ P) (hc : 2 ≤ P.card)
    (hz : 0 ≤ z) (hh : 0 ≤ z+h) (hr : z ≤ wt N (insert p P))
    (hr' : z+h ≤ wt N (insert p P)) :
    swing b h (right N (insert p P)) z ≤
      (∑ j ∈ P, swing b h (left N (below P j)) (z - u N j)) +
      (∑ j ∈ P, swing b (-h) (left N (below P j)) (wt N (insert p P)-z-u N j)) := by
  have hs : swing b h (right N (insert p P)) z ≤
      swing b h (right N P) z + swing b h (right N P) (z-u N p) := by
    cases b
    · simp only [swing,Bool.false_eq_true,ite_false,right_insert _ hp]
      exact abs_sub _ _
    · simp only [swing,ite_true,right_insert _ hp]
      rw [sub_sub_sub_comm,show z+h-u N p = z-u N p+h by ring]
      exact abs_sub _ _
  have he : wt N (insert p P) = u N p + wt N P := sum_insert hp
  refine hs.trans (add_le_add ?_ ?_)
  · rw [right_left N hc]
    exact swing_telescope _ _ _ hz hh
  · rw [reverse_reflect, show wt N P - (z - u N p) = wt N (insert p P) - z by rw [he]; ring]
    exact swing_telescope _ _ _ (by linarith) (by linarith)

lemma active_lower (hL : 0 < Real.log N) {b : Bool} {d : ℝ}
    (hz : d ≤ z) (hh : d ≤ z+h) (ha : 0 < swing b h (left N P) (z-u N p)) :
    d ≤ u N p + wt N P := by
  by_contra! he
  have h0 : left N P (z-u N p) = 0 := left_vanish hL (by linarith)
  have h1 : left N P (z-u N p + h) = 0 := left_vanish hL (by linarith)
  cases b <;> simp [swing,h0,h1] at ha

end
end NianAffineMove.Peel
