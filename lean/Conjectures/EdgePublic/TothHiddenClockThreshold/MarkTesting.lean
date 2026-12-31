import Conjectures.EdgePublic.TothHiddenClockThreshold.MarkMedium
namespace Mark783
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology

variable {d l r k m : ℕ} {β η : ℝ}
variable {root : Fin r → X d l} {a b : Fin m → Fin r}
  {τ : Perm (Fin m)} {f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ} {I : ℝ}
  {g : (Fin r → Fin r → ℕ) → ℝ}

def obs (root : Fin r → X d l) (s : ℕ) (a b : Fin m → Fin r) (τ : Perm (Fin m))
    (f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ) (I : ℝ) (g : (Fin r → Fin r → ℕ) → ℝ)
    (σ : Perm (X d l)) := g (J root s σ) * err root s a b τ f I σ

lemma obs_le (hf : ∀ x y, |f x y| ≤ 1) (hI : |I| ≤ 1) (hg : ∀ j, |g j| ≤ 1)
    {s : ℕ} (σ : Perm (X d l)) : |obs root s a b τ f I g σ| ≤ 2 := by
  unfold obs err
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (hg _)).trans ?_
  split
  · refine (abs_sub _ _).trans ?_
    split
    · exact (add_le_add (hf _ _) hI).trans (by norm_num)
    · rw [abs_zero,zero_add]; exact hI.trans (by norm_num)
  norm_num

lemma obs_diff (hf : ∀ x y, |f x y| ≤ 1) (hI : |I| ≤ 1) (hg : ∀ j, |g j| ≤ 1)
    {s cut n : ℕ} (hsc : s ≤ cut) (hcn : cut ≤ n) (σ : Perm (X d l)) :
    |obs root cut a b τ f I g σ - obs root s a b τ f I g σ| ≤ 4 * med root s n σ := by
  by_cases h : ∃ i, s < gap root σ i ∧ gap root σ i ≤ cut
  · obtain ⟨i,hi,hj⟩ := h
    refine (abs_sub _ _).trans ((add_le_add (obs_le hf hI hg σ) (obs_le hf hI hg σ)).trans ?_)
    linarith only [med_one i hi (hj.trans hcn)]
  have hh (i : Fin r) : (gap root σ i ≤ cut) ↔ gap root σ i ≤ s :=
    ⟨fun hc => le_of_not_gt fun hi => h ⟨i,hi,hc⟩, fun hs => hs.trans hsc⟩
  have hJ : J root cut σ = J root s σ := by funext i j; simp only [J,hh]
  have he : event root cut a b σ ↔ event root s a b σ := by
    simp only [event, hJ, ← not_le, hh]
  unfold obs err
  simp only [hJ,he, sub_self, abs_zero]
  exact mul_nonneg (by norm_num) (med_nn _ _ _ _)

lemma reduce_cut (hb : 0 ≤ β) (hf : ∀ x y, |f x y| ≤ 1) (hI : |I| ≤ 1) (hg : ∀ j, |g j| ≤ 1)
    {s cut n : ℕ} (hsc : s ≤ cut) (hcn : cut ≤ n) :
    |avg d l β (obs root cut a b τ f I g)| ≤ 4 * avg d l β (med root s n) +
        |avg d l β (obs root s a b τ f I g)| := by
  rw [← sub_le_iff_le_add]
  refine (le_abs_self _).trans ((abs_abs_sub_abs_le _ _).trans ?_)
  rw [← avg_sub, ← avg_mul_const]
  exact (avg_abs_le d l hb _).trans (avg_mono _ _ _ hb _ _ (obs_diff hf hI hg hsc hcn))

lemma unif_le_two (F : Perm (Fin k) → ℝ) (h : ∀ σ, |F σ| ≤ 2) :
    |unifK k F| ≤ 2 := by
  rw [abs_le]
  exact ⟨(unifK_const k (-2)).symm.le.trans (unifK_mono (fun π => (abs_le.mp (h π)).1)),
    (unifK_mono (fun π => (abs_le.mp (h π)).2)).trans (unifK_const k 2).le⟩

lemma int_le (α : Type) [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (v : α → ℝ) (h : ∀ x, |v x| ≤ 1) : |∫ x, v x ∂μ| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := v) (C := (1:ℝ))
    (Eventually.of_forall fun x => by simpa using h x)

lemma ideal_le {Θ W : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    [MeasurableSpace W] {κ : Measure W} [IsProbabilityMeasure κ]
    {q : W → Fin (m+1) → ℝ} {P : Θ → ℕ → ℝ} (hf : ∀ x y, |f x y| ≤ 1) :
    |(∫ w, ∫ θ, f (fun i => η*q w i.castSucc)
      (fun j => η*q w (Fin.last m)*P θ j) ∂ν ∂κ) / (m.factorial:ℝ)| ≤ 1 := by
  rw [abs_div, Nat.abs_cast]
  exact (div_le_self (abs_nonneg _) (by exact_mod_cast Nat.factorial_pos m)).trans
    (int_le _ _ _ fun w => int_le _ _ _ fun θ => hf _ _)

end
end Mark783
