import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.PSlide
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.PGuard

namespace Mask847
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology Mark783 CyclicFourierFejer

variable {d l r m k p : ℕ}




open Equiv (swap)
variable {root : Fin r → X d l} {σ τ : Perm (X d l)} {a : ℕ} {x y : X d l}

/-- Move to the other endpoint. The swap vanishes. -/
lemma p_cross (havoid : ∀ i t, t ≤ a → d0 σ x t ≠ root i)
    (hpath : ∀ t, t ≤ a → d0 τ x t = d0 σ x t)
    {n : ℕ} (hn : n ≤ a) (h : d0 σ x n = y) :
    PClose root (τ * swap x y) τ ((a:ℝ)/V d l) := by
  have hc := slide τ y x n (root:=root) (fun i j _ hj => by
    rw [hpath j (hj.trans hn)]
    exact havoid i _ (hj.trans hn))
  rw [hpath n hn,h,show swap y y = 1 from Equiv.swap_self _,mul_one,Equiv.swap_comm] at hc
  exact hc.mono (div_le_div_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity))

/-- If the first endpoint returns to itself before hitting the other, the
switched permutation visits the same path from the opposite endpoint. -/
lemma p_return (havoid : ∀ i t, t ≤ a → d0 σ x t ≠ root i)
    (hpath : ∀ t, t ≤ a → d0 τ x t = d0 σ x t)
    (hlen : len d l σ x ≤ a) (hmiss : ∀ j, 1 ≤ j → j ≤ a → d0 σ x j ≠ y) :
    PClose root (τ * swap x y) τ ((a:ℝ)/V d l) := by
  obtain ⟨hp,_,he,hm⟩ := len_spec d l σ x
  have hs (j : ℕ) (hj : 0 < j) (hk : j ≤ len d l σ x) :
      d0 (τ * swap x y) y j = d0 σ x j := by
    rw [← hpath j (hk.trans hlen)]
    induction j with
    | zero => omega
    | succ j ih =>
      cases j with
      | zero => exact congrArg τ (Equiv.swap_apply_right x y)
      | succ j =>
        rw [d0_add,d0_add τ,ih (by omega) (by omega)]
        change τ (swap x y (d0 τ x (j+1))) = τ (d0 τ x (j+1))
        rw [hpath _ (by omega),Equiv.swap_apply_of_ne_of_ne
          (show d0 σ x (j+1) ≠ x from hm _ (by omega) (by omega))
          (hmiss _ (by omega) (by omega))]
  have hc := slide (τ * swap x y) x y (len d l σ x) (root:=root) (fun i j hj hk => by
    rw [hs j hj hk]
    exact havoid i _ (hk.trans hlen))
  change d0 σ x (len d l σ x) = x at he
  rw [hs _ hp le_rfl,he,show swap x x = 1 from Equiv.swap_self _,mul_one,Equiv.mul_swap_mul_self] at hc
  exact hc.symm.mono (div_le_div_of_nonneg_right (Nat.cast_le.mpr hlen) (by positivity))

lemma p_ineff {e : E d l} (hne : ¬ isEffEdge d l a σ e)
    (havoid : ∀ x, x = e.1 ∨ x = edgeEnd2 e → ∀ i t, t ≤ a → d0 σ x t ≠ root i)
    (hpath : ∀ x, x = e.1 ∨ x = edgeEnd2 e → ∀ t, t ≤ a → d0 τ x t = d0 σ x t) :
    PClose root (τ * step d l e) τ ((a:ℝ)/V d l) := by
  rw [step_eq_swap_ends]
  by_cases hx : ∀ j, 1 ≤ j → j ≤ a → d0 σ e.1 j ≠ edgeEnd2 e
  · by_cases hy : ∀ j, 1 ≤ j → j ≤ a → d0 σ (edgeEnd2 e) j ≠ e.1
    · by_cases hk : a < len d l σ e.1
      · have hl : len d l σ (edgeEnd2 e) ≤ a := le_of_not_gt (fun hu =>
          hne ⟨hk,hu,fun j hj h => ⟨hx j hj h,hy j hj h⟩⟩)
        rw [Equiv.swap_comm]
        exact p_return (havoid _ (.inr rfl)) (hpath _ (.inr rfl)) hl hy
      · exact p_return (havoid _ (.inl rfl)) (hpath _ (.inl rfl)) (le_of_not_gt hk) hx
    · push Not at hy
      obtain ⟨j,_,hj,hu⟩ := hy
      rw [Equiv.swap_comm]
      exact p_cross (havoid _ (.inr rfl)) (hpath _ (.inr rfl)) hj hu
  · push Not at hx
    obtain ⟨j,_,hj,hu⟩ := hx
    exact p_cross (havoid _ (.inl rfl)) (hpath _ (.inl rfl)) hj hu

end
end Mask847
