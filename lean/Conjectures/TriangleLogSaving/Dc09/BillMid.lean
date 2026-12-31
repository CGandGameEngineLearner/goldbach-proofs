import Conjectures.TriangleLogSaving.Dc09.Mesh
import Conjectures.TriangleLogSaving.Dc09.Middle

noncomputable section
namespace Dike
open Finset Real Filter
open scoped Classical Topology
open Wdg Lanes

private theorem rate_nonneg {K i : ℕ} (hk : 1 ≤ K) (hi : i ≤ 2*K) (x y : ℕ) :
    0 ≤ rateR K i x y := by
  have hr : 0 < r K i := lt_of_lt_of_le (by norm_num) (ar hk hi).2.2.1
  unfold rateR
  split <;> positivity

theorem feesR_nn (K M i : ℕ) (hk : 1 ≤ K) (hi : i ≤ 2*K) (f : ℕ → ℕ → ℝ) :
    0 ≤ feesR K M i f := by
  exact sum_nonneg fun _ _ => mul_nonneg (rate_nonneg hk hi _ _) (le_max_right _ _)

private theorem midLayer {K M i : ℕ} (hk : 1 ≤ K) (hi : i ∈ Ico 2 (2*K-1))
    (f : ℕ → ℕ → ℝ) (hf : ∀ i j, 0 ≤ f i j ∧ f i j ≤ 1) :
    tri (K^2) K (f i) (f (i+1)) / r K i ≤
      feesR K M i f + (if i = K then 5*(K:ℝ)^2 else 0) := by
  obtain ⟨hi, hi'⟩ := mem_Ico.mp hi
  have hi₂ : i ≤ 2*K := by omega
  have hr := (ar hk hi₂).2.2.1
  have hrp : 0 < r K i := by linarith
  let c : ℝ := if i = K then 5 else 0
  have hc : 0 ≤ c := by unfold c; split <;> norm_num
  have he : (if i = K then 5*(K:ℝ)^2 else 0) = ∑ _x ∈ range (K^2), c := by
    simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, c]
    split <;> ring
  unfold feesR nets tri
  rw [he, sum_filter, sum_product, sum_div, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [sum_div]
  let loss := fun y : ℕ => if y = K^2-1-x then c else 0
  have hb : ∑ y ∈ range (K^2), loss y ≤ c := by
    unfold loss
    rw [sum_ite_eq']
    split <;> simp [hc]
  refine le_trans ?_ (add_le_add le_rfl hb)
  rw [← sum_add_distrib]
  refine sum_le_sum fun y hy => ?_
  have hy' := mem_range.mp hy
  have hl : 0 ≤ loss y := by unfold loss; split <;> simp [hc]
  have hp : 0 ≤ rateR K i x y * max (f i x - f (i+1) y) 0 :=
    mul_nonneg (rate_nonneg hk hi₂ _ _) (le_max_right _ _)
  change (if x < y ∧ y ≤ x+K then max (f i x - f (i+1) y) 0 else 0) / r K i ≤
    (if Permit K M i x y ∧ avoid K i x y then
      rateR K i x y * max (f i x - f (i+1) y) 0 else 0) + loss y
  split
  next h =>
    have hP : Permit K M i x y := ⟨h.1, hy', by omega, by omega, by omega, by omega⟩
    by_cases ha : avoid K i x y
    · rw [ite_eq_left ⟨hP, ha⟩, rateR, ite_eq_left (show near K i x y from Or.inr (Or.inr h.2)),
        one_div, ← div_eq_inv_mul]
      exact le_add_of_nonneg_right hl
    · have hna := ha
      unfold avoid at ha
      push Not at ha
      rw [ite_eq_right (fun h => hna h.2), zero_add]
      unfold loss c
      rw [ite_eq_left (by omega : y = K^2-1-x), ite_eq_left ha.1, div_le_iff₀ hrp]
      exact max_le (by linarith [(hf i x).2, (hf (i+1) y).1]) (by positivity)
  next =>
    rw [zero_div]
    exact add_nonneg (ite_nonneg hp le_rfl) hl

theorem billMid {K M : ℕ} (hk : 1000000 ≤ K) (u : ℝ) (hu : 0 ≤ u)
    (f : ℕ → ℕ → ℝ) (hf : ∀ i j, 0 ≤ f i j ∧ f i j ≤ 1)
    (hl : (1-2*u)*(K:ℝ)^2 ≤ ∑ j ∈ range (K^2), f 2 j)
    (hr : (∑ j ∈ range (K^2), f (2*K-1) j) ≤ 2*u*(K:ℝ)^2) :
    (9/13-10*u)*(K:ℝ)^3 - 20*(K:ℝ)^2 ≤ ∑ i ∈ range (2*K+1), feesR K M i f := by
  have hk₁ : 1 ≤ K := by omega
  have hm := middle hk (u := 2*u) (by positivity) f (fun i j _ => hf i j) hl hr
  have hs := hm.trans (sum_le_sum fun i hi => midLayer (M := M) hk₁ hi f hf)
  rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_Ico.mpr (by omega))] at hs
  have hsub : Ico 2 (2*K-1) ⊆ range (2*K+1) := by
    intro i hi
    have := (mem_Ico.mp hi).2
    exact mem_range.mpr (by omega)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun i hi _ =>
    feesR_nn K M i hk₁ (Nat.le_of_lt_succ (mem_range.mp hi)) f)
  linarith [show 0 ≤ u*(K:ℝ)^3 by positivity, sq_nonneg (K:ℝ)]

end Dike
