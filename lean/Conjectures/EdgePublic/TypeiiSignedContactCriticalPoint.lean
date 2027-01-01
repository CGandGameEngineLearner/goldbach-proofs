import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Filter Topology Finset

set_option maxHeartbeats 900000 in

theorem Conjectures.EdgePublic.TypeiiSignedContactCriticalPoint : (by
  classical
  exact (∀ (n : ℕ) (a τ : Fin n → ℝ),
  (∀ i, 0 < a i ∧ τ i ≠ 0) → 0 < ∑ i, τ i →
  let H := fun v : Fin n → ℝ => (∑ i, τ i * v i) = 0
  let W := fun (h : Fin n → ℝ) (i : Fin n) =>
    τ i / |τ i| * a i * Real.exp (-(h i))
  let P := fun h => H h ∧ ∀ v, H v → (∑ i, W h i * v i) = 0
  (∃! h, P h) ∧ ∀ h, P h → 0 < (∑ i, W h i) ∧
    ∀ u, H u → (∀ v, H v → (∑ i, W h i * u i * v i) = 0) → u = 0)) := by

  intro n a τ h ht H W P
  let T := ∑ i, τ i
  have parallel (f : Fin n → ℝ) (hf : ∀ v, H v → (∑ i, f i * v i) = 0) :
      ∃ c : ℝ, ∀ i, f i = c * τ i := by
    refine ⟨(∑ j, f j)/T,fun i => ?_⟩
    let v (j : Fin n) := (if j = i then T else 0) - τ i
    have e (g : Fin n → ℝ) : ∑ j, g j * v j = g i*T - (∑ j, g j)*τ i := by
      simp [v,mul_sub,sum_sub_distrib,mul_ite,sum_mul]
    have z := hf v (by unfold H; rw [e]; exact sub_eq_zero.mpr (mul_comm (τ i) T))
    rw [e] at z
    rw [div_mul_eq_mul_div, eq_div_iff (show T ≠ 0 from ht.ne')]
    exact sub_eq_zero.mp z
  let p (i : Fin n) := Real.log (a i / |τ i|)
  let m := (∑ i, τ i * p i)/T
  let g (i : Fin n) := p i - m
  have norm (x : Fin n → ℝ) (i : Fin n) : W x i = Real.exp (p i - x i) * τ i := by
    have hi := div_pos (h i).1 (abs_pos.mpr (h i).2)
    dsimp [W,p]
    rw [sub_eq_add_neg,Real.exp_add,Real.exp_log hi]
    ring
  have hg : H g := by
    dsimp [H,g]
    simp_rw [mul_sub]
    rw [sum_sub_distrib,← sum_mul]
    exact sub_eq_zero.mpr (mul_div_cancel₀ _ (show T ≠ 0 from ht.ne')).symm
  have wg i : W g i = Real.exp m * τ i := by rw [norm]; simp [g]
  have pg : P g := by
    refine ⟨hg,fun v hv => ?_⟩
    simp_rw [wg,mul_assoc]
    rw [← mul_sum,show ∑ i, τ i * v i = 0 from hv,mul_zero]
  have only (x) (hx : P x) : x = g := by
    obtain ⟨c,hc⟩ := parallel _ hx.2
    have wlog (i) : p i - x i = Real.log c := by
      have e := hc i
      rw [norm] at e
      rw [← mul_right_cancel₀ (h i).2 e, Real.log_exp]
    have e : m = Real.log c := by
      apply (div_eq_iff (show T ≠ 0 from ht.ne')).mpr
      have pval i : p i = x i + Real.log c := by linarith [wlog i]
      simp_rw [pval,mul_add]
      rw [sum_add_distrib,show (∑ i, τ i * x i) = 0 from hx.1,zero_add,← sum_mul]
      exact mul_comm _ _
    funext i
    unfold g
    linarith [wlog i]
  refine ⟨⟨g,pg,only⟩,?_⟩
  intro x hx
  rw [only x hx]
  constructor
  · simp_rw [wg]
    rw [← mul_sum]
    exact mul_pos (Real.exp_pos _) ht
  intro u hu hh
  obtain ⟨c,hc⟩ := parallel _ hh
  have e : c = 0 := by
    have t := sum_congr (s₁:=univ) rfl (fun i _ => hc i)
    simp_rw [wg,mul_assoc] at t
    rw [← mul_sum, ← mul_sum,show ∑ i, τ i * u i = 0 from hu,mul_zero] at t
    exact (mul_eq_zero.mp t.symm).resolve_right ht.ne'
  funext i
  have z := hc i
  rw [e,zero_mul,wg] at z
  exact (mul_eq_zero.mp z).resolve_left (mul_ne_zero (Real.exp_pos _).ne' (h i).2)
