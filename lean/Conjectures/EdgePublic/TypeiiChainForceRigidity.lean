import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 900000 in

theorem Conjectures.EdgePublic.TypeiiChainForceRigidity : (by
  classical
  exact (∀ (n : ℕ) (w : ℕ → ℝ), 2 ≤ n → w 0 = 0 → w n = 0 →
  let s := ∑ j ∈ Finset.range n, w j
  let a := (n : ℝ) * ((n : ℝ) ^ 2 - 1)
  let f := ∑ j ∈ Finset.range n, (w (j + 1) - w j) ^ 2
  12 * s ^ 2 ≤ a * f ∧
    (12 * s ^ 2 = a * f ↔
      ∀ j ≤ n, w j = 6 * s * (j : ℝ) * ((n : ℝ) - j) / a))) := by

  intro n w hn ho hz s a f
  have ha : 0 < a := by
    have h : (2:ℝ) ≤ n := by exact_mod_cast hn
    exact mul_pos (by linarith) (by nlinarith)
  let g (i : ℕ) : ℝ := n - 1 - 2 * (i:ℝ)
  let e (i : ℕ) := a * (w (i+1) - w i) - 6*s*g i
  let F (i : ℕ) := (i:ℝ) * ((n:ℝ)-1)^2 -
    2*((n:ℝ)-1)*i*((i:ℝ)-1) + 2/3*(i:ℝ)*((i:ℝ)-1)*(2*(i:ℝ)-1)
  have eg : ∑ i ∈ Finset.range n, g i ^ 2 = a / 3 := by
    have v (i : ℕ) : g i ^ 2 = F (i+1)-F i := by dsimp [g,F]; push_cast; ring
    simp_rw [v]
    rw [Finset.sum_range_sub]
    dsimp [F,a]
    push_cast
    ring
  have ew : ∑ i ∈ Finset.range n, (w (i+1)-w i) * g i = 2*s := by
    let z i := w i * (g i + 2)
    have v (i : ℕ) : (w (i+1)-w i) * g i = (z (i+1)-z i) + 2*w i := by
      dsimp [z,g]; push_cast; ring
    simp_rw [v]
    rw [Finset.sum_add_distrib, Finset.sum_range_sub, ← Finset.mul_sum]
    simp [z,ho,hz,s]
  have eq : ∑ i ∈ Finset.range n, e i ^ 2 = a*(a*f-12*s^2) := by
    have v (i : ℕ) : e i ^ 2 =
        a^2 * (w (i+1)-w i)^2 - (12*a*s) * ((w (i+1)-w i)*g i)
        + (36*s^2) * g i ^ 2 := by unfold e; ring
    simp_rw [v]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
      ← Finset.mul_sum,eg,ew]
    unfold f
    ring
  have nn : ∀ i ∈ Finset.range n, 0 ≤ e i ^ 2 := fun _ _ => sq_nonneg _
  have pos := Finset.sum_nonneg nn
  rw [eq] at pos
  refine ⟨le_of_sub_nonneg (nonneg_of_mul_nonneg_right pos ha),?_⟩
  constructor
  · intro h j hj
    have he : ∀ i ∈ Finset.range n, e i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg nn).mp (by rw [eq,h,sub_self,mul_zero])
    apply (eq_div_iff ha.ne').mpr
    induction j with
    | zero => simp [ho]
    | succ j ih =>
      have h' : e j = 0 := sq_eq_zero_iff.mp (he _ (Finset.mem_range.mpr hj))
      specialize ih (by omega)
      dsimp [e,g] at h'
      push_cast
      linarith
  intro h
  have hzero : ∑ i ∈ Finset.range n, e i ^ 2 = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have li := Finset.mem_range.mp hi
    have z : e i = 0 := by
      have e1 := (eq_div_iff ha.ne').mp (h i li.le)
      have e2 := (eq_div_iff ha.ne').mp (h (i+1) li)
      dsimp [e,g]
      push_cast at e2
      linarith
    simp [z]
  exact (sub_eq_zero.mp ((mul_eq_zero.mp (eq.symm.trans hzero)).resolve_left ha.ne')).symm
