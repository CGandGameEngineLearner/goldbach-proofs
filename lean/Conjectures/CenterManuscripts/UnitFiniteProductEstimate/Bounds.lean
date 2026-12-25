import Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Local

/-! The constants in the frozen statement and the exact Liouville range. -/
namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real
noncomputable section

def A (s d : ℕ) : ℝ :=
  (16 * exp 1 * d) ^ (2 * (s+1)) * (s:ℝ) * sqrt s * log (2*(s:ℝ)*d) * log (2*(d:ℝ))

def J (s d : ℕ) : ℝ := (2*(d:ℝ)) ^ (2*s+1) * log (2*(d:ℝ)) * (log (3*(d:ℝ)))^3

def M (s d q : ℕ) : ℝ :=
  2 * exp (((s:ℝ)+1)*(6*s+5)) * (d:ℝ)^(3*s) * log (2*(d:ℝ)) * (q:ℝ)^(s+1)

def P (s d : ℕ) (V : ℝ) : ℝ := V/(d:ℝ)^(s-1)

def C (s d q : ℕ) : ℝ := A s d * (d:ℝ)^s * (q:ℝ) / log q

def mainTerm (s d q : ℕ) (V δ : ℝ) : ℝ :=
  P s d V * max 1 (log (M s d q * P s d V / δ))

def U (s d q : ℕ) (V B δ : ℝ) : ℝ :=
  C s d q * max (mainTerm s d q V δ) (δ*B/J s d)

variable {s d q : ℕ} {V B δ L S : ℝ}

lemma twice_gt (hd : 0 < d) : 1 < 2*(d:ℝ) := by
  have : (1:ℝ) ≤ d := by exact_mod_cast hd
  linarith

lemma A_pos (hs : 2 ≤ s) (hd : 0 < d) : 0 < A s d := by
  have hsd : 1 < 2*(s:ℝ)*d := by
    rw [mul_assoc, ← Nat.cast_mul]
    exact twice_gt (by positivity)
  have := log_pos hsd
  have := log_pos (twice_gt hd)
  unfold A
  positivity

lemma J_pos (s : ℕ) (hd : 0 < d) : 0 < J s d := by
  have h := twice_gt hd
  have ht : 1 < 3*(d:ℝ) := by linarith
  have := log_pos ht
  have := log_pos h
  unfold J
  positivity

lemma M_pos (s : ℕ) (hd : 0 < d) (hq : 1 < q) : 0 < M s d q := by
  have := log_pos (twice_gt hd)
  unfold M
  positivity

lemma C_pos (hs : 2 ≤ s) (hd : 0 < d) (hq : 1 < q) : 0 < C s d q := by
  have := A_pos hs hd
  have hlog : 0 < log q := log_pos (by exact_mod_cast hq)
  unfold C
  positivity

lemma mainTerm_ge (s d q : ℕ) (hV : 0 ≤ V) (δ : ℝ) : P s d V ≤ mainTerm s d q V δ :=
  le_mul_of_one_le_right (by unfold P; positivity) (le_max_left _ _)

/-- Exact comparison with either branch, including equality at the boundary. -/
theorem le_U_iff (hs : 2 ≤ s) (hd : 0 < d) (hq : 1 < q) (hB : 0 < B) :
    L ≤ U s d q V B δ ↔
    L ≤ C s d q * mainTerm s d q V δ ∨ L * J s d / (C s d q * B) ≤ δ := by
  have hc := C_pos hs hd hq
  have hj := J_pos s hd
  rw [U, mul_max_of_nonneg _ _ hc.le, le_max_iff]
  apply or_congr_right
  rw [div_le_iff₀ (by positivity), ← mul_div_assoc, le_div_iff₀ hj]
  ring_nf

theorem le_U_of_large_delta (hs : 2 ≤ s) (hd : 0 < d) (hq : 1 < q) (hB : 1 ≤ B)
    (h : (d * log 2 + S) * J s d / C s d q ≤ δ) :
    d * log 2 + B*S ≤ U s d q V B δ := by
  have hB' : 0 < B := by linarith
  have hc := C_pos hs hd hq
  have hj := J_pos s hd
  refine (le_U_iff hs hd hq hB').mpr (.inr (le_trans ?_ h))
  rw [div_le_div_iff₀ (by positivity) hc]
  have h₁ : 0 ≤ (d:ℝ) * log 2 := mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))
  have h₂ := mul_le_mul_of_nonneg_right hB (mul_nonneg (mul_nonneg h₁ hj.le) hc.le)
  linarith only [h₂]

variable {K : Type} [Field K] [NumberField K] (v : FinitePlace K)
  (u : Fin (s-1) → K) (b : Fin (s-1) → ℤ) {z : K}

theorem estimate_of_liouville (hs : 2 ≤ s) (hz : ∃ k : ℕ, 0 < k ∧ z ^ k = 1)
    (hy : 1 - z * ∏ i, u i ^ b i ≠ 0) (hB : 1 ≤ B) (hb : ∀ i, |(b i : ℝ)| ≤ B)
    (hc : let D := Module.finrank ℚ K
          let H := D * log 2 + B * ∑ i, logHeight₁ (u i)
          H ≤ C s D (normQ v) * mainTerm s D (normQ v) (∏ i, logHeight₁ (u i)) δ ∨
          H * J s D / (C s D (normQ v) * B) ≤ δ) :
    -log (v (1 - z * ∏ i, u i ^ b i)) ≤
      U s (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B δ :=
  (local_bound_uniform v u b hz hy hb).trans
    ((le_U_iff hs Module.finrank_pos (normQ_gt v) (by linarith : 0 < B)).mpr hc)

end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate
