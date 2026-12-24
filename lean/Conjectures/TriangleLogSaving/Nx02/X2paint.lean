import Conjectures.TriangleLogSaving.Nx03.X3balance

namespace X2
open XFour Finset
noncomputable section

private def bump (m : ℕ → ℝ) (x : ℕ) (b : ℝ) (t : ℕ) : ℝ :=
  m t + if t = x then b else 0

private lemma above_bump {b m : ℕ → ℝ} {x : ℕ} {c : ℝ}
    (hm : ∀ t ∈ D, b t < m t) (hc : 0 ≤ c) : ∀ t ∈ D, b t < bump m x c t := by
  intro t ht
  exact (hm t ht).trans_le (le_add_of_nonneg_right (ite_nonneg hc le_rfl))

private lemma sc_bump (m : ℕ → ℝ) (x : ℕ) (b : ℝ) (s : Finset ℕ) (hx : x ∈ D) :
    sc (bump m x b) s = sc m s + if x ∈ s then -b else b := by
  have hu : (∑ t ∈ D, if t = x then (if x ∈ s then -b else b) else (0 : ℝ)) =
      if x ∈ s then -b else b := by rw [sum_ite_eq' D x, ite_eq_left hx]
  unfold sc
  rw [← hu, ← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  by_cases e : t = x
  · subst t
    by_cases h : x ∈ s <;> simp [bump, h, add_comm]
  · simp [bump, e]

theorem paint {i j k : ℕ} (jk : j < k) (h : X3.can i j k = true)
    (b : ℕ → ℝ) (u v w : ℝ) :
    ∃ m : ℕ → ℝ, (∀ x ∈ D, b x < m x) ∧
      sc m (r i) = u ∧ sc m (r j) = v ∧ sc m (r k) = w := by
  unfold X3.can at h
  obtain ⟨⟨p,hp,pi,pj,pk⟩, -, ⟨x,hx,xi,xj,xk⟩, ⟨y,hy,yi,yj,yk⟩, hz⟩ :=
    of_decide_eq_true h
  obtain ⟨z,hz',zi,zj,zk⟩ := hz.resolve_left jk.ne
  have yk' := yk.resolve_left jk.ne
  let f := fun t => b t + 1
  have hf : ∀ t ∈ D, b t < f t := fun t _ => lt_add_one _
  let A := sc f (r i) - u
  let B := sc f (r j) - v
  let C := sc f (r k) - w
  let M := |A| + |B| + |C|
  have ha : 0 ≤ (M+A)/2 := by
    unfold M
    linarith [neg_le_abs A, abs_nonneg B, abs_nonneg C]
  have hb : 0 ≤ (M+B)/2 := by
    unfold M
    linarith [abs_nonneg A, neg_le_abs B, abs_nonneg C]
  have hc : 0 ≤ (M+C)/2 := by
    unfold M
    linarith [abs_nonneg A, abs_nonneg B, neg_le_abs C]
  have hq : 0 ≤ (M+A+B+C)/2 := by
    unfold M
    linarith [neg_le_abs A, neg_le_abs B, neg_le_abs C]
  refine ⟨bump (bump (bump (bump f x ((M+A)/2)) y ((M+B)/2)) z ((M+C)/2)) p ((M+A+B+C)/2),
    above_bump (above_bump (above_bump (above_bump hf ha) hb) hc) hq, ?_, ?_, ?_⟩
  all_goals
    simp only [sc_bump _ _ _ _ hp, sc_bump _ _ _ _ hz', sc_bump _ _ _ _ hy,
      sc_bump _ _ _ _ hx, pi,pj,pk,xi,xj,xk,yi,yj,yk',zi,zj,zk, ↓reduceIte]
    unfold A B C
    ring

end
end X2
