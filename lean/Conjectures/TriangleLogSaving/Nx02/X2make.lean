import Conjectures.TriangleLogSaving.Nx02.X2core
import Conjectures.TriangleLogSaving.Nx02.X2paint
import Conjectures.TriangleLogSaving.Nx03.X3onto

namespace X2
open XFour Finset
noncomputable section

private lemma cancel_terms {a b c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0)
    (h : a * d = b * c) : a * (-2 / c) + b * (2 / d) = 0 := by
  field_simp
  linarith

private lemma direction {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (ij : i < j)
    (pg : propair i j) : ∃ d : ℕ → ℝ,
      sc d (r i) = -2 / (rel i : ℝ) ∧ sc d (r j) = 2 / (rel j : ℝ) ∧
      ∀ t ∈ I, t ≠ i → t ≠ j → sc d (r t) = 0 := by
  let s := fun t : ℕ =>
    (if i = t then -2 / (rel i : ℝ) else 0) + (if j = t then 2 / (rel j : ℝ) else 0)
  have hs : ∀ l ∈ Ico 171 175, ∑ t ∈ I, (adj l t : ℝ) * s t = 0 := by
    intro l hl
    simp only [s, mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq, hi, hj, ite_true]
    exact cancel_terms (rn i hi) (rn j hj) (by exact_mod_cast pg l hl)
  obtain ⟨d,hd⟩ := X3.onto s hs
  refine ⟨d, ?_, ?_, ?_⟩
  · rw [hd i hi]
    simp [s, ij.ne']
  · rw [hd j hj]
    simp [s, ij.ne]
  · intro t ht ti tj
    rw [hd t ht]
    simp [s, ti.symm, tj.symm]

private lemma score_sum (w d : ℕ → ℝ) (t : ℕ) :
    sc (w + d) (r t) = sc w (r t) + sc d (r t) := by
  unfold sc
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro x _
  rw [Pi.add_apply]
  split <;> ring

private lemma score_agrees {w v : ℕ → ℝ} (h : eqD w v) (t : ℕ) :
    sc w (r t) = sc v (r t) := by
  apply sum_congr rfl
  intro x hx
  rw [h x hx]

private lemma edge {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I)
    {w d : ℕ → ℝ} (hw : pos w) (hv : pos (w + d))
    (wi : sc w (r i) = 1 / (rel i : ℝ)) (wj : sc w (r j) = -1 / (rel j : ℝ))
    (di : sc d (r i) = -2 / (rel i : ℝ)) (dj : sc d (r j) = 2 / (rel j : ℝ))
    (dz : ∀ t ∈ I, t ≠ i → t ≠ j → sc d (r t) = 0) :
    pair w (w + d) ∧ flip w (w + d) = {i,j} := by
  have si : sc (w+d) (r i) = -sc w (r i) := by
    rw [score_sum, wi, di]
    ring
  have sj : sc (w+d) (r j) = -sc w (r j) := by
    rw [score_sum, wj, dj]
    ring
  have ni : sc w (r i) ≠ sc (w+d) (r i) := by
    rw [score_sum, di]
    exact fun h => (div_ne_zero (by norm_num : (-2 : ℝ) ≠ 0) (rn i hi)) (by linarith)
  have nj : sc w (r j) ≠ sc (w+d) (r j) := by
    rw [score_sum, dj]
    exact fun h => (div_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (rn j hj)) (by linarith)
  refine ⟨⟨hw, hv, ?_, fun h => ni (score_agrees h i)⟩, ?_⟩
  · intro t ht
    by_cases ti : t = i
    · subst t
      rw [si, neg_sq]
    by_cases tj : t = j
    · subst t
      rw [sj, neg_sq]
    rw [score_sum, dz t ht ti tj, add_zero]
  · ext t
    simp only [flip, mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨ht,hn⟩
      by_contra! he
      exact hn (by rw [score_sum, dz t ht he.1 he.2, add_zero])
    · rintro (rfl|rfl)
      · exact ⟨hi,ni⟩
      · exact ⟨hj,nj⟩

theorem make {i j k : ℕ} (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    (ij : i < j) (jk : j < k) (pg : propair i j) (qg : propair i k)
    (ok : X3.can i j k = true) :
    ∃ w v u : ℕ → ℝ, tri w v u ∧ flip w v ∪ flip w u = {i,j,k} := by
  obtain ⟨f, fi, fj, fz⟩ := direction hi hj ij pg
  obtain ⟨g, gi, gk, gz⟩ := direction hi hk (ij.trans jk) qg
  obtain ⟨w, hw, wi, wj, wk⟩ := paint jk ok (fun x => |f x| + |g x|)
    (1 / (rel i : ℝ)) (-1 / (rel j : ℝ)) (-1 / (rel k : ℝ))
  have pw : pos w := fun x hx => lt_of_le_of_lt (by positivity) (hw x hx)
  have pv : pos (w+f) := by
    intro x hx
    rw [Pi.add_apply]
    linarith [hw x hx, neg_le_abs (f x), abs_nonneg (g x)]
  have pu : pos (w+g) := by
    intro x hx
    rw [Pi.add_apply]
    linarith [hw x hx, neg_le_abs (g x), abs_nonneg (f x)]
  obtain ⟨p, fp⟩ := edge hi hj pw pv wi wj fi fj fz
  obtain ⟨q, fq⟩ := edge hi hk pw pu wi wk gi gk gz
  refine ⟨w, w+f, w+g, ⟨p, q, pv, pu, ?_, ?_⟩, ?_⟩
  · exact fun t ht => (p.2.2.1 t ht).symm.trans (q.2.2.1 t ht)
  · intro h
    have hd := score_agrees h j
    rw [score_sum, score_sum, fj, gz j hj ij.ne' jk.ne] at hd
    exact (div_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (rn j hj)) (by linarith)
  · rw [fp,fq]
    ext t
    simp only [mem_union, mem_insert, mem_singleton]
    constructor
    · rintro ((h|h)|(h|h))
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rintro (h|h|h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)

end
end X2
