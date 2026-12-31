import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.KStep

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



def mix : ℕ → (ℕ → ℝ) → ℝ
  | 0, u => u 0
  | h+1, u => (mix h u + mix h (fun i => u (i+1))) / 2

@[simp] lemma mix_zero (u : ℕ → ℝ) : mix 0 u = u 0 := rfl

lemma mix_succ (h : ℕ) (u : ℕ → ℝ) :
    mix (h+1) u = (mix h u + mix h (fun i => u (i+1)))/2 := by rw [mix]

lemma mix_const (h : ℕ) (c : ℝ) : mix h (fun _ => c) = c := by
  induction h with
  | zero => rfl
  | succ h ih => rw [mix_succ,ih]; ring

lemma mix_mono {h : ℕ} {f g : ℕ → ℝ} (hh : ∀ i, i ≤ h → f i ≤ g i) :
    mix h f ≤ mix h g := by
  induction h generalizing f g with
  | zero => exact hh 0 le_rfl
  | succ h ih =>
    rw [mix_succ,mix_succ]
    exact div_le_div_of_nonneg_right (add_le_add (ih (fun i hi => hh i (by omega)))
      (ih (fun i hi => hh (i+1) (by omega)))) (by norm_num)

lemma mix_add (h : ℕ) (f g : ℕ → ℝ) :
    mix h (fun i => f i + g i) = mix h f + mix h g := by
  induction h generalizing f g with
  | zero => rfl
  | succ h ih =>
    simp only [mix_succ,ih]
    ring

lemma mix_sub (h : ℕ) (f g : ℕ → ℝ) :
    mix h (fun i => f i - g i) = mix h f - mix h g := by
  induction h generalizing f g with
  | zero => rfl
  | succ h ih =>
    simp only [mix_succ,ih]
    ring

lemma mix_mul (h : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    mix h (fun i => c * f i) = c * mix h f := by
  induction h generalizing f with
  | zero => rfl
  | succ h ih =>
    simp only [mix_succ,ih]
    ring

lemma mix_mul_right (h : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    mix h (fun i => f i * c) = mix h f * c := by
  simp only [mul_comm _ c,mix_mul]

lemma mix_sum {ι : Type*} (h : ℕ) (s : Finset ι) (f : ℕ → ι → ℝ) :
    mix h (fun i => ∑ j ∈ s, f i j) = ∑ j ∈ s, mix h (fun i => f i j) := by
  induction h generalizing f with
  | zero => rfl
  | succ h ih =>
    simp only [mix_succ,ih,div_eq_mul_inv,← sum_mul,sum_add_distrib]

lemma mix_abs (h : ℕ) (f : ℕ → ℝ) : |mix h f| ≤ mix h (fun i => |f i|) := by
  induction h generalizing f with
  | zero => exact le_rfl
  | succ h ih =>
    rw [mix_succ,mix_succ,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans
      (add_le_add (ih _) (ih _))) (by norm_num)

lemma mix_limit (h : ℕ) {x : ℕ → ℕ → ℝ}
    (hh : ∀ i, Tendsto (fun l => x l i) atTop (𝓝 0)) :
    Tendsto (fun l => mix h (x l)) atTop (𝓝 0) := by
  induction h generalizing x with
  | zero => exact hh _
  | succ h ih =>
    simp only [mix_succ]
    simpa only [zero_add,zero_div] using ((ih hh).add
      (ih (x:=fun l i => x l (i+1)) (fun i => hh (i+1)))).div_const 2

lemma mix_pair_limit (h : ℕ) {x : ℕ → ℕ → ℕ → ℝ}
    (hh : ∀ i j, Tendsto (fun l => x l i j) atTop (𝓝 0)) :
    Tendsto (fun l => mix h (fun i => mix h (fun j => x l i j))) atTop (𝓝 0) :=
  mix_limit h (fun i => mix_limit h (fun j => hh i j))

end
end Mask847
