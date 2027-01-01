import Conjectures.EdgePublic.FerroTrueOrbitDensity.GlobalTilt
import Conjectures.EdgePublic.FerroTrueOrbitDensity.SpinSwap
import Conjectures.EdgePublic.FerroTrueOrbitDensity.WordSeries
import Conjectures.EdgePublic.FerroTrueOrbitDensity.DisjointWords

noncomputable section

namespace FTOD
open Finset Equiv
open scoped Classical

variable {A I : Type} [Fintype A] [DecidableEq A] [Fintype I]

def price (a : ℝ) (k : ℕ) := 2 * Real.exp (2 * a * k)

lemma price_ge {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : 2 ≤ price a k := by
  have he := Real.one_le_exp (x := 2*a*k) (by positivity)
  unfold price
  linarith

def marked (U : Finset A) (a : ℝ) (k : ℕ) (σ : Perm A) : ℝ :=
  weight 0 σ * Real.exp (a * ∑ z ∈ U, if Alive σ z k then (1:ℝ) else 0)

omit [DecidableEq A] in
theorem marked_nonneg (U : Finset A) (a : ℝ) (k : ℕ) (σ : Perm A) :
    0 ≤ marked U a k σ :=
  mul_nonneg (weight_pos 0 σ).le (Real.exp_pos _).le

omit [Fintype A] in
lemma swap_right_push (u v : Perm A) (x y : A) :
    u * swap x y * v = u * v * swap (v⁻¹ x) (v⁻¹ y) := by
  rw [swap_apply_apply]
  group

theorem marked_swap (U : Finset A) {a : ℝ} (ha : 0 < a)
    (k : ℕ) (u v : Perm A) (x y : A) :
    marked U a k (u * swap x y * v) ≤ price a k * marked U a k (u * v) := by
  rw [swap_right_push]
  unfold marked price
  refine (mul_le_mul (weight_swap_le 0 _ _ _) (weight_cut (u*v) _ _ U k ha)
    (Real.exp_pos _).le (mul_nonneg (by norm_num) (weight_pos 0 _).le)).trans_eq ?_
  ring

theorem totf_weight_pos (τ : I → Perm A) {g : ℝ} (hg : 0 ≤ g) :
    0 < FSM.totf τ g (weight 0) := by
  apply lt_of_lt_of_le _ ((FSM.tot_summable τ g (weight 0)).le_tsum 0 fun n _ =>
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => (weight_pos 0 _).le))
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
  exact sum_pos (fun p _ => weight_pos 0 _) (univ_nonempty)

theorem cut_ratio (τ τ' : I → Perm A) (D : Finset I)
    (hτ : ∀ i ∉ D, τ i = τ' i)
    (h1 : ∀ i ∈ D, ∃ x y, τ i = swap x y)
    (h2 : ∀ i ∈ D, ∃ x y, τ' i = swap x y)
    (U : Finset A) {a g : ℝ} (ha : 0 < a) (hg : 0 ≤ g) (k : ℕ) :
    FSM.totf τ g (marked U a k) / FSM.totf τ g (weight 0) ≤
      Real.exp (g * (price a k + 2) * D.card) *
        (FSM.totf τ' g (marked U a k) / FSM.totf τ' g (weight 0)) := by
  have hu := word_total τ τ' D hτ (marked U a k) (marked_nonneg U a k) (price a k)
    (by linarith [price_ge ha.le k]) (by
      intro i hi u v
      obtain ⟨x,y,h⟩ := h1 i hi
      rw [h]
      exact marked_swap U ha k u v x y) g hg
  have hv := word_total τ' τ D (fun i hi => (hτ i hi).symm) (weight 0)
    (fun v => (weight_pos 0 v).le) 2 (by norm_num) (by
      intro i hi u v
      obtain ⟨x,y,h⟩ := h2 i hi
      rw [h, swap_right_push]
      exact weight_swap_le 0 _ _ _) g hg
  have hm : 0 ≤ FSM.totf τ g (marked U a k) :=
    tsum_nonneg fun n => mul_nonneg (by positivity)
      (sum_nonneg fun _ _ => marked_nonneg U a k _)
  rw [← mul_div_assoc, div_le_div_iff₀ (totf_weight_pos τ hg) (totf_weight_pos τ' hg)]
  refine (mul_le_mul_of_nonneg_left hv hm).trans ?_
  refine (mul_le_mul_of_nonneg_right hu (mul_nonneg (Real.exp_pos _).le
    (totf_weight_pos τ hg).le)).trans_eq ?_
  rw [show g * (price a k + 2) * (D.card : ℝ) = g * price a k * D.card + g*2*D.card by ring,
    Real.exp_add]
  ring

end FTOD

end

noncomputable section
namespace FTOD

open Finset
open scoped Classical

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [DecidableEq C]

private theorem marked_split (e : A ⊕ B ≃ C) (a : ℝ) (k : ℕ)
    (u : Equiv.Perm A) (v : Equiv.Perm B) :
    marked (univ.image (fun x : A => e (Sum.inl x))) a k
      (e.permCongr (Equiv.sumCongr u v)) = marked univ a k u * weight 0 v := by
  have hinj : Function.Injective (fun x : A => e (Sum.inl x)) :=
    e.injective.comp Sum.inl_injective
  unfold marked
  rw [sum_image hinj.injOn, weight_permCongr, weight_sumCongr]
  simp only [alive_permCongr, alive_sum_inl]
  ring

theorem split_ratio [DecidableEq A] [DecidableEq B] (e : A ⊕ B ≃ C)
    (τ : A × Fin 3 → Equiv.Perm A) (ρ : B × Fin 3 → Equiv.Perm B)
    (σ : C × Fin 3 → Equiv.Perm C)
    (hs : ∃ s : (A × Fin 3) ⊕ (B × Fin 3) ≃ C × Fin 3,
      ∀ i, σ (s i) = e.permCongr (disjointLetters τ ρ i))
    (g : ℝ) (hg : 0 ≤ g) (a : ℝ) (k : ℕ) :
    FSM.totf σ g (marked (univ.image (fun x : A => e (Sum.inl x))) a k) /
        FSM.totf σ g (weight 0) =
      FSM.totf τ g (marked univ a k) / FSM.totf τ g (weight 0) := by
  obtain ⟨s, hs⟩ := hs
  let U := univ.image (fun x : A => e (Sum.inl x))
  have hnum := totf_disjoint τ ρ g (marked univ a k) (weight 0)
    (fun w => marked U a k (e.permCongr w)) (marked_split e a k)
  have hden := totf_disjoint τ ρ g (weight 0) (weight 0)
    (fun w => weight 0 (e.permCongr w))
    (fun u v => (weight_permCongr 0 e _).trans (weight_sumCongr 0 u v))
  rw [totf_equiv e s _ _ hs g (marked U a k), totf_equiv e s _ _ hs g (weight 0),
    hnum, hden]
  exact mul_div_mul_right _ _ (totf_weight_pos ρ hg).ne'

end FTOD

end
