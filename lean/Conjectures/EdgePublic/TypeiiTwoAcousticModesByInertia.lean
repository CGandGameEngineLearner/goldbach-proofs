import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset

set_option maxHeartbeats 900000 in

theorem Conjectures.EdgePublic.TypeiiTwoAcousticModesByInertia : (by
  classical
  exact (∀ (n : ℕ) (e : Fin n → ℝ) (c η : ℝ)
  (D : (Fin n → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
  (J : (Fin 2 → ℝ) →ₗ[ℝ] (Fin n → ℝ)),
  let Q := fun x : Fin n → ℝ => ∑ i : Fin n, e i * (x i)^2
  let N := fun x : Fin n → ℝ => ∑ i : Fin n, (x i)^2
  0 ≤ η → η < c →
  (∀ v, D (J v) = v) →
  (∀ w, D w = 0 → c * N w ≤ Q w) →
  (∀ v w, D w = 0 → (∑ i : Fin n, e i * J v i * w i) = 0) →
  (∀ v, 0 ≤ Q (J v) ∧ Q (J v) ≤ η * N (J v)) →
  (∀ i, 0 ≤ e i) ∧
  (Finset.univ.filter (fun i : Fin n => e i < c)).card = 2 ∧
  (∀ i, e i < c → e i ≤ η))) := by
  classical
  intro n e c η D J Q N hη hc hDJ hker horth hJ
  have pos (x : Fin n → ℝ) : 0 ≤ Q x := by
    let v := D x
    let w := x - J v
    have hw : D w = 0 := by simp [w,hDJ,v]
    have h₁ := (hJ v).1
    have h₂ := (mul_nonneg (hη.trans hc.le)
      (show 0 ≤ N w from sum_nonneg fun i _ => sq_nonneg (w i))).trans (hker w hw)
    have iden : Q x = Q (J v) + Q w + 2 * (∑ i, e i * J v i * w i) := by
      unfold Q
      rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [w,Pi.sub_apply]
      ring
    rw [iden,horth v w hw]
    linarith
  have rk {A B : Type} [Fintype A] [Fintype B] (f : (A → ℝ) →ₗ[ℝ] (B → ℝ))
      (inj : ∀ x, f x = 0 → x = 0) : Fintype.card A ≤ Fintype.card B := by
    have hi : Function.Injective f := fun x y he =>
      sub_eq_zero.mp (inj (x-y) (by rw [map_sub,he,sub_self]))
    simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hi
  let S := univ.filter fun i => e i < c
  let T := univ.filter fun i => e i ≤ η
  have sub : T ⊆ S := fun i h => mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (mem_filter.mp h).2 hc⟩
  have a : S.card ≤ 2 := by
    let L : (S → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun x i => if h : i ∈ S then x ⟨i,h⟩ else 0
        map_add' := by intro x y; ext i; by_cases h : i ∈ S <;> simp [h]
        map_smul' := by intro r x; ext i; by_cases h : i ∈ S <;> simp [h] }
    suffices Fintype.card S ≤ Fintype.card (Fin 2) by simpa using this
    apply rk (D.comp L)
    intro x hx
    funext j
    by_contra h
    have ng : Q (L x) < c * N (L x) := by
      unfold Q N
      rw [mul_sum]
      apply sum_lt_sum
      · intro i _
        by_cases hi : i ∈ S
        · exact mul_le_mul_of_nonneg_right (mem_filter.mp hi).2.le (sq_nonneg _)
        simp [L,hi]
      · refine ⟨j.val,mem_univ _,mul_lt_mul_of_pos_right (mem_filter.mp j.property).2 ?_⟩
        have h' : L x j.val = x j := by simp [L,j.property]
        rw [h']
        exact sq_pos_of_ne_zero h
    exact ng.not_ge (hker _ hx)
  have b : 2 ≤ T.card := by
    let L : (Fin n → ℝ) →ₗ[ℝ] (T → ℝ) :=
      { toFun := fun x i => x i.val
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    suffices Fintype.card (Fin 2) ≤ Fintype.card T by simpa using this
    apply rk (L.comp J)
    intro v hv
    have z (i) (hi : i ∈ T) : J v i = 0 := congrFun hv ⟨i,hi⟩
    by_contra h
    obtain ⟨j,hj⟩ : ∃ j, J v j ≠ 0 := by
      by_contra! H
      apply h
      rw [← hDJ v,show J v = 0 from funext H,map_zero]
    have ng : η * N (J v) < Q (J v) := by
      unfold Q N
      rw [mul_sum]
      apply sum_lt_sum
      · intro i _
        by_cases hi : e i ≤ η
        · simp [z i (mem_filter.mpr ⟨mem_univ _,hi⟩)]
        exact mul_le_mul_of_nonneg_right (le_of_not_ge hi) (sq_nonneg _)
      exact ⟨j,mem_univ _,mul_lt_mul_of_pos_right
        (lt_of_not_ge (fun hi => hj (z j (mem_filter.mpr ⟨mem_univ _,hi⟩)))) (sq_pos_of_ne_zero hj)⟩
    exact ng.not_ge (hJ v).2
  have eq : T = S := eq_of_subset_of_card_le sub (a.trans b)
  refine ⟨?_,a.antisymm (b.trans (card_le_card sub)),fun i hi => ?_⟩
  · intro i
    simpa [Q] using (pos (fun j => if j = i then 1 else 0))
  exact (mem_filter.mp (show i ∈ T from eq.symm ▸ (show i ∈ S from mem_filter.mpr ⟨mem_univ _,hi⟩))).2
