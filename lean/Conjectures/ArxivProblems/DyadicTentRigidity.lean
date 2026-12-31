import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

section
namespace RankBoolean

noncomputable def tent (x : ℝ) := min (2*x) (2-2*x)
noncomputable def rest (x : ℝ) := x*(1-x)

theorem tent_mem {x : ℝ} (h : x ∈ Set.Icc (0 : ℝ) 1) :
    tent x ∈ Set.Icc (0 : ℝ) 1 := by
  rcases h with ⟨h₁,h₂⟩
  unfold tent
  constructor
  · exact le_min (by linarith) (by linarith)
  · rcases le_total (2*x) (2-2*x) with h | h
    · rw [min_eq_left h]
      linarith
    · rw [min_eq_right h]
      linarith

theorem tent_lipschitz (x y : ℝ) : |tent x - tent y| ≤ 2 * |x-y| := by
  have h := abs_le.mp (le_refl |x-y|)
  unfold tent
  rcases le_total (2*x) (2-2*x) with hx | hx <;>
    rcases le_total (2*y) (2-2*y) with hy | hy
  · rw [min_eq_left hx, min_eq_left hy, abs_le]
    constructor <;> linarith
  · rw [min_eq_left hx, min_eq_right hy, abs_le]
    constructor <;> linarith
  · rw [min_eq_right hx, min_eq_left hy, abs_le]
    constructor <;> linarith
  · rw [min_eq_right hx, min_eq_right hy, abs_le]
    constructor <;> linarith

theorem rest_step (x : ℝ) : 4 * rest x = tent x + rest (tent x) := by
  unfold rest tent
  rcases le_total (2*x) (2-2*x) with h | h
  · rw [min_eq_left h]
    ring
  · rw [min_eq_right h]
    ring

theorem deficit_identity (x y e : ℝ) :
    4*e-y-rest y = 4*(e-rest x)+(tent x-y)*(2-tent x-y) := by
  have h := rest_step x
  unfold rest at *
  linarith

theorem deficit_control {x y e : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ≤ tent x) (he : rest x ≤ e) :
    rest y ≤ 4*e-y ∧ (rest y = 4*e-y → rest x = e ∧ y = tent x) := by
  have ht := (tent_mem hx).2
  have hs : (tent x-y)^2 ≤ (tent x-y)*(2-tent x-y) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hi := deficit_identity x y e
  have hp := sq_nonneg (tent x-y)
  constructor
  · linarith
  · intro eq
    constructor
    · linarith
    · nlinarith

theorem grid (n : ℕ) (x e : ℕ → ℝ)
    (hx : x 0 ∈ Set.Icc (0 : ℝ) 1) (he : rest (x 0) ≤ e 0)
    (hs : ∀ i < n, 0 ≤ x (i+1) ∧ x (i+1) ≤ tent (x i))
    (hr : ∀ i < n, e (i+1) = 4*e i-x (i+1)) (hz : e n = 0) :
    rest (x 0) = e 0 ∧ (∀ i < n, x (i+1) = tent (x i)) ∧
    ∃ k : ℤ, (2 : ℝ)^n * x 0 = k := by
  induction n generalizing x e with
  | zero =>
    have hp : 0 ≤ rest (x 0) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
    have h0 : rest (x 0) = 0 := by linarith
    refine ⟨h0.trans hz.symm, fun i hi => (Nat.not_lt_zero i hi).elim, ?_⟩
    unfold rest at h0
    rcases mul_eq_zero.mp h0 with h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [sub_eq_zero.mp h |>.symm]⟩
  | succ n ih =>
    obtain ⟨hy,ht⟩ := hs 0 (Nat.zero_lt_succ _)
    have h1 := hr 0 (Nat.zero_lt_succ _)
    obtain ⟨hl, hb⟩ := deficit_control hx ht he
    have hm : x 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨hy, ht.trans (tent_mem hx).2⟩
    have hi : rest (x 1) ≤ e 1 := h1.symm ▸ hl
    obtain ⟨h0,hu,k,hk⟩ := ih (fun i => x (i+1)) (fun i => e (i+1)) hm hi
      (fun i h => hs (i+1) (Nat.succ_lt_succ h))
      (fun i h => hr (i+1) (Nat.succ_lt_succ h)) hz
    change rest (x 1) = e 1 at h0
    obtain ⟨ha,hb'⟩ := hb (h0.trans h1)
    refine ⟨ha, ?_, ?_⟩
    · intro i h
      cases i with
      | zero => exact hb'
      | succ i => exact hu i (Nat.lt_of_succ_lt_succ h)
    · change (2 : ℝ)^n * x 1 = k at hk
      rw [hb'] at hk
      unfold tent at hk
      rcases le_total (2*x 0) (2-2*x 0) with h | h
      · rw [min_eq_left h] at hk
        exact ⟨k, by rw [pow_succ, mul_assoc, hk]⟩
      · rw [min_eq_right h] at hk
        refine ⟨(2 : ℤ)^(n+1)-k, ?_⟩
        push_cast
        rw [pow_succ]
        linarith

end RankBoolean
end

theorem Conjectures.ArxivProblems.DyadicTentRigidity :
  (by
  classical
  exact ∀ (n : ℕ) (x e : ℕ → ℝ),
    x 0 ∈ Set.Icc (0:ℝ) 1 → x 0*(1-x 0) ≤ e 0 →
    (∀ i < n, 0 ≤ x (i+1) ∧ x (i+1) ≤ min (2*x i) (2-2*x i)) →
    (∀ i < n, e (i+1) = 4*e i-x (i+1)) → e n = 0 →
    x 0*(1-x 0) = e 0 ∧ (∀ i < n, x (i+1) = min (2*x i) (2-2*x i)) ∧
    ∃ k : ℤ, (2:ℝ)^n * x 0 = k) := by
  intro n x e
  exact RankBoolean.grid n x e
