import Mathlib
import Conjectures.TriangleLogSaving.Nx04.Data

namespace X3
open XFour Finset

def feasible (i j k : ℕ) : Prop :=
  ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧ sc m (r i) = 0 ∧ sc m (r j) = 0 ∧ sc m (r k) = 0

def can (i j k : ℕ) : Bool := decide (
  (∃ x ∈ D, x ∈ r i ∧ x ∈ r j ∧ x ∈ r k) ∧
  (∃ x ∈ D, x ∉ r i ∧ x ∉ r j ∧ x ∉ r k) ∧
  (∃ x ∈ D, x ∈ r i ∧ x ∉ r j ∧ x ∉ r k) ∧
  (∃ x ∈ D, x ∉ r i ∧ x ∈ r j ∧ (j = k ∨ x ∉ r k)) ∧
  (j = k ∨ ∃ x ∈ D, x ∉ r i ∧ x ∉ r j ∧ x ∈ r k))

noncomputable section

private def bump (m : ℕ → ℝ) (x : ℕ) (b : ℝ) (t : ℕ) : ℝ :=
  m t + if t = x then b else 0

private lemma pos_bump {m : ℕ → ℝ} {x : ℕ} {b : ℝ}
    (hm : ∀ t ∈ D, 0 < m t) (hb : 0 ≤ b) : ∀ t ∈ D, 0 < bump m x b t := by
  intro t ht
  exact add_pos_of_pos_of_nonneg (hm t ht) (ite_nonneg hb le_rfl)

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

theorem can_ok {i j k : ℕ} (_hi : i ∈ I) (_hj : j ∈ I) (_hk : k ∈ I)
    (h : can i j k = true) : feasible i j k := by
  unfold can at h
  obtain ⟨⟨u,hu,ui,uj,uk⟩,⟨v,hv,vi,vj,vk⟩,⟨x,hx,xi,xj,xk⟩,⟨y,hy,yi,yj,yk⟩,hz⟩ :=
    of_decide_eq_true h
  suffices ∃ w : ℕ → ℝ, (∀ t ∈ D, 0 < w t) ∧
      sc w (r i) = sc w (r j) ∧ sc w (r i) = sc w (r k) by
    obtain ⟨w,hw,he,hf⟩ := this
    let s := sc w (r i)
    have hs : 0 ≤ |s| + s := by linarith [neg_le_abs s]
    refine ⟨bump (bump w v |s|) u (|s|+s),
      pos_bump (pos_bump hw (abs_nonneg s)) hs, ?_, ?_, ?_⟩
    all_goals
      rw [sc_bump _ _ _ _ hu, sc_bump _ _ _ _ hv]
      simp only [ui,uj,uk,vi,vj,vk, ↓reduceIte]
      unfold s
      linarith
  let w : ℕ → ℝ := fun _ => 1
  have hw : ∀ t ∈ D, 0 < w t := fun _ _ => zero_lt_one
  let M := |sc w (r i)| + |sc w (r j)| + |sc w (r k)|
  let b (l : ℕ) := (sc w (r l) + M) / 2
  have bi : 0 ≤ b i := by
    unfold b M
    linarith [neg_le_abs (sc w (r i)), abs_nonneg (sc w (r j)), abs_nonneg (sc w (r k))]
  have bj : 0 ≤ b j := by
    unfold b M
    linarith [neg_le_abs (sc w (r j)), abs_nonneg (sc w (r i)), abs_nonneg (sc w (r k))]
  have bk : 0 ≤ b k := by
    unfold b M
    linarith [neg_le_abs (sc w (r k)), abs_nonneg (sc w (r i)), abs_nonneg (sc w (r j))]
  by_cases e : j = k
  · subst k
    refine ⟨bump (bump w x (b i)) y (b j), pos_bump (pos_bump hw bi) bj, ?_, ?_⟩
    all_goals
      simp only [sc_bump _ _ _ _ hy, sc_bump _ _ _ _ hx, xi,xj,yi,yj, ↓reduceIte]
      unfold b
      ring
  · obtain ⟨z,hz',zi,zj,zk⟩ := hz.resolve_left e
    have yk' := yk.resolve_left e
    refine ⟨bump (bump (bump w x (b i)) y (b j)) z (b k),
      pos_bump (pos_bump (pos_bump hw bi) bj) bk, ?_, ?_⟩
    all_goals
      simp only [sc_bump _ _ _ _ hz', sc_bump _ _ _ _ hy, sc_bump _ _ _ _ hx,
        xi,xj,xk,yi,yj,yk',zi,zj,zk, ↓reduceIte]
      unfold b
      ring

end
end X3
