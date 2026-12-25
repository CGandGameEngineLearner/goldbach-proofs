import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Increment

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Peres.Dyadic

def grid (n k : ℕ) : ℝ≥0 :=
  NNReal.mk (k * step n) (mul_nonneg (by positivity) (step_pos n).le)

def index (n : ℕ) (t : ℝ≥0) : ℕ := ⌊(t : ℝ) * 2 ^ n⌋₊
def snap (n : ℕ) (t : ℝ≥0) : ℝ≥0 := grid n (index n t)

lemma grid_dist (n k : ℕ) : dist (grid n k) (grid n (k+1)) = step n := by
  rw [NNReal.dist_eq]
  simp only [grid, NNReal.coe_mk, Nat.cast_add, Nat.cast_one]
  rw [show (k : ℝ) * step n - (k + 1) * step n = -step n by ring, abs_neg,
    abs_of_pos (step_pos _)]

lemma index_lt (n : ℕ) {t : ℝ≥0} {M : ℕ} (h : (t : ℝ) < M) :
    index n t < M * 2 ^ n := by
  rw [index, Nat.floor_lt (by positivity)]
  push_cast
  exact mul_lt_mul_of_pos_right h (by positivity)

lemma bounds (n : ℕ) (t : ℝ≥0) :
    (index n t : ℝ) ≤ t * (2 : ℝ) ^ n ∧
      (t : ℝ) * 2 ^ n < (index n t : ℝ) + 1 :=
  ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩

lemma snap_dist (n : ℕ) (t : ℝ≥0) : dist (snap n t) t ≤ step n := by
  obtain ⟨h₁,h₂⟩ := bounds n t
  rw [NNReal.dist_eq, snap]
  change |(index n t : ℝ) * step n - t| ≤ step n
  rw [abs_le]
  unfold step
  constructor <;> field_simp <;> linarith

lemma grid_double (n k : ℕ) : grid (n + 1) (2 * k) = grid n k := by
  apply NNReal.eq
  simp only [grid, NNReal.coe_mk, step, pow_succ]
  push_cast
  field_simp

lemma index_next (n : ℕ) (t : ℝ≥0) :
    index (n + 1) t = 2 * index n t ∨ index (n + 1) t = 2 * index n t + 1 := by
  obtain ⟨h₁,h₂⟩ := bounds n t
  obtain ⟨h₃,h₄⟩ := bounds (n + 1) t
  rw [pow_succ] at h₃ h₄
  have ha : 2 * index n t < index (n+1) t + 1 := by
    have : (2 : ℝ) * index n t < (index (n + 1) t : ℝ) + 1 := by linarith
    exact_mod_cast this
  have hb : index (n+1) t < 2 * index n t + 2 := by
    have : (index (n + 1) t : ℝ) < 2 * index n t + 2 := by linarith
    exact_mod_cast this
  omega

lemma near_index {n : ℕ} {u t : ℝ≥0} (h : dist u t < step n) :
    index n u ≤ index n t + 1 := by
  have hu := (bounds n u).1
  have ht := (bounds n t).2
  rw [NNReal.dist_eq, step, lt_div_iff₀ (by positivity)] at h
  have hh := (mul_le_mul_of_nonneg_right (le_abs_self ((u:ℝ) - t))
    (show (0 : ℝ) ≤ 2 ^ n by positivity)).trans_lt h
  have h' : index n u < index n t + 2 := by
    have : (index n u : ℝ) < (index n t : ℝ) + 2 := by linarith
    exact_mod_cast this
  omega

def control (f : ℝ≥0 → ℝ) (M n : ℕ) : Prop :=
  ∀ k, k < M * 2 ^ n → dist (f (grid n k)) (f (grid n (k+1))) ≤ rate ^ n

lemma near {f : ℝ≥0 → ℝ} {M n : ℕ} {u t : ℝ≥0}
    (hc : control f M n) (hu : (u : ℝ) < M) (ht : (t : ℝ) < M)
    (h : dist u t < step n) : dist (f (snap n u)) (f (snap n t)) ≤ rate ^ n := by
  have h₁ := near_index h
  have h₂ := near_index (by rw [dist_comm]; exact h : dist t u < step n)
  have pos := pow_pos rate_pos n
  unfold snap
  rcases lt_trichotomy (index n u) (index n t) with hl|he|hg
  · rw [show index n t = index n u + 1 by omega]
    exact hc _ (index_lt _ hu)
  · rw [he, dist_self]
    exact pos.le
  · rw [show index n u = index n t + 1 by omega, dist_comm]
    exact hc _ (index_lt _ ht)

lemma parent {f : ℝ≥0 → ℝ} {M n : ℕ} {t : ℝ≥0}
    (hc : control f M (n + 1)) (ht : (t : ℝ) < M) :
    dist (f (snap n t)) (f (snap (n + 1) t)) ≤ rate ^ n := by
  unfold snap
  rw [← grid_double n]
  rcases index_next n t with he|he
  · rw [he, dist_self]
    exact (pow_pos rate_pos n).le
  rw [he]
  have hi := index_lt (n + 1) ht
  refine (hc _ (by omega)).trans ?_
  exact pow_le_pow_of_le_one rate_pos.le rate_lt.le (by omega)

end Peres.Dyadic
end
