import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.SScale

namespace Mask847
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology Mark783

variable {d l r m k p : ℕ}
open Hide801
theorem shift_end {β I : ℝ} (hβ : 0 ≤ β) (hh : HitSmall d β)
    {W : Type} [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ]
    {root : ∀ l, Fin r → X d l} {cut a : ℕ → ℕ}
    {u v : Fin m → Fin r} {τ : Perm (Fin m)} {f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ}
    {S : ∀ l, W → Perm (X d l)} {g : ℕ → W → ℝ}
    {D : ∀ l, E d l → ℝ} {δ : ℕ → ℝ}
    (hc : Tendsto cut atTop atTop) (hcv : Tendsto (fun l => (cut l:ℝ)/V d l) atTop (𝓝 0))
    (ha : Tendsto a atTop atTop) (hav : Tendsto (fun l => (a l:ℝ)/V d l) atTop (𝓝 0))
    (hf : ∀ x y, |f x y| ≤ 1) (hI : |I| ≤ 1)
    (hs : ∀ l, Law β ρ (S l)) (hg : ∀ l, TestBound (g l))
    (hδ : Tendsto δ atTop (𝓝 0)) (hD : ∀ l, Prob (D l))
    (hsh : ∀ l, Shift ρ (S l) (g l) (D l) (δ l))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ h : ℕ, ∀ᶠ l in atTop,
      avg d l β (fun σ => (halfPhys (D l) h (err (root l) (a l) u v τ f I) σ)^2) ≤ ε) :
    Tendsto (fun l => weigh ρ (S l) (g l) (err (root l) (cut l) u v τ f I)) atTop (𝓝 0)
    := by
  let s (l) := min (cut l) (a l)
  let n (l) := cut l + a l
  have hmin : Tendsto s atTop atTop := by
    apply tendsto_atTop.2
    intro j
    filter_upwards [hc.eventually (eventually_ge_atTop j),ha.eventually (eventually_ge_atTop j)]
      with l hj hk using le_min hj hk
  have hsum : Tendsto (fun l => (n l:ℝ) / V d l) atTop (𝓝 0) := by
    simpa only [n,Nat.cast_add,add_div,add_zero] using hcv.add hav
  have hmed := med_zero hh root hmin
    (fun l => show s l ≤ n l by unfold s n;omega) hsum
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨h,hh'⟩ := hsmall ((ε/2)^2) (by positivity)
  have he := (hmed.const_mul 8).add (hδ.const_mul (h:ℝ))
  simp only [mul_zero,add_zero] at he
  filter_upwards [hh',he.eventually (gt_mem_nhds (half_pos hε))] with l hsmall' he'
  rw [Real.dist_eq,sub_zero]
  let R (j) := err (root l) j u v τ f I
  let Y := halfPhys (D l) h (R (a l))
  have hy : |weigh ρ (S l) (g l) Y| ≤ ε/2 :=
    (weigh_cs hβ (hs l) (hg l) Y (halfPhys_le (hD l)
      (errBound hf hI (root l) (a l) u v τ) h)).trans
      (Real.sqrt_le_iff.mpr ⟨(half_pos hε).le,hsmall'⟩)
  have hd : |weigh ρ (S l) (g l) (R (cut l)) - weigh ρ (S l) (g l) Y| < ε/2 :=
    (abs_sub_le _ (weigh ρ (S l) (g l) (R (a l))) _).trans_lt
      ((add_le_add (diff_cut hf hI (root l) (cut l) (a l) u v τ (hs l) (hg l))
        (many_half (hs l) (hg l) (hD l) (hsh l)
          (errBound hf hI (root l) (a l) u v τ) h)).trans_lt he')
  exact (sub_lt_iff_lt_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans_lt hd)).trans_le
    ((add_le_add_left hy _).trans_eq (add_halves ε))
end
end Mask847
