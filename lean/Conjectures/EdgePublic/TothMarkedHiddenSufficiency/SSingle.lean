import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.STag
import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.MixClaim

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
lemma select_slow {c : ℕ → ℕ} (hc : Tendsto c atTop atTop)
    (h : ℕ → ℕ → ℝ) (hh : ∀ n, Tendsto (h n) atTop (𝓝 0)) :
    ∃ s : ℕ → ℕ, (∀ l, s l ≤ c l) ∧ Tendsto s atTop atTop ∧
      Tendsto (fun l => h (s l) l) atTop (𝓝 0) := by
  let T (l : ℕ) := (range (c l+1)).filter (fun n => ‖h n l‖ ≤ 1 / ((n:ℝ)+1))
  let s (l) := (T l).sup id
  have hT (n) : ∀ᶠ l in atTop, n ∈ T l := by
    have ha := ((hh n).norm.eventually (ge_mem_nhds
      (show ‖(0:ℝ)‖ < 1 / ((n:ℝ)+1) by rw [norm_zero]; positivity)))
    filter_upwards [ha,hc.eventually (eventually_ge_atTop n)] with l hl hl'
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hl'),hl⟩
  have hs : Tendsto s atTop atTop := tendsto_atTop.2 fun n =>
    (hT n).mono fun l hl => le_sup (f:=id) hl
  refine ⟨s,fun l => Finset.sup_le fun n hn => Nat.lt_succ_iff.mp
    (mem_range.mp (mem_filter.mp hn).1),hs,?_⟩
  refine squeeze_zero_norm' ?_ ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp hs)
  filter_upwards [hT 0] with l hl
  obtain ⟨j,hj,he⟩ := exists_mem_eq_sup (T l) ⟨0,hl⟩ id
  have he' : s l = j := he
  simpa only [Function.comp_apply,he'] using (mem_filter.mp hj).2

lemma tag_limit {β η : ℝ} (hh : HitSmall d β) (mix : MixClaim d β η)
    {W : Type} [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ]
    {root : ∀ l, Fin r → X d l} {cut : ℕ → ℕ}
    {a b : Fin m → Fin r} {τ : Perm (Fin m)} {f : (Fin m → ℝ) → (ℕ → ℝ) → ℝ}
    {I : ℝ} {S A P : ∀ l, W → Perm (X d l)} {g : ℕ → W → ℝ}
    {D : ∀ l, E d l → ℝ} {z δ : ℕ → ℝ}
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hc : Tendsto cut atTop atTop) (hcv : Tendsto (fun l => (cut l:ℝ)/V d l) atTop (𝓝 0))
    (hf : Continuous (Function.uncurry f)) (hf' : ∀ x y, |f x y| ≤ 1)
    (hI : |I| ≤ 1) (hR : REst m η f I)
    (hs : ∀ l, Law β ρ (S l)) (hg : ∀ l, TestBound (g l))
    (hz : Tendsto z atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0))
    (hD : ∀ l i, 0 ≤ D l i ∧ D l i ≤ z l) (hn : ∀ l, ∑ i, D l i = 1)
    (he : ∀ l w, S l w = P l w * A l w * (P l w)⁻¹)
    (hm : ∀ l (F : Perm (X d l) → ℝ), Measurable (fun w => F (P l w)))
    {k : ℕ → ℕ} (read : ∀ l, W → Fin (k l) → ℕ) (hr : ∀ l, Measurable (read l))
    (hv : ∀ l x y, read l x = read l y →
      J (root l) (cut l) (A l x) = J (root l) (cut l) (A l y) → g l x = g l y)
    (hS : ∀ l (h : W → ℝ), TestBound h → (∀ x y, read l x = read l y → h x = h y) →
      ∀ H : Perm (X d l) → ℝ, (∀ p, |H p| ≤ 1) →
        Shift ρ (S l) (fun w => h w * H (P l w)) (D l) (δ l))
    (v : ∀ l, Fin r → X d l) (hi : ∀ᶠ l in atTop, Function.Injective (v l)) :
    Tendsto (fun l => weigh ρ (S l) (mark (root l) (v l) (P l) (g l))
      (err (v l) (cut l) a b τ f I)) atTop (𝓝 0) := by
  obtain ⟨s,hsc,hst,hpt⟩ := select_slow hc (fun s l => penalty r s d (δ l) (z l)) (by
    intro s
    unfold penalty
    simpa only [zero_mul,mul_zero,add_zero] using
      (hδ.const_mul (Fintype.card (Code r s):ℝ)).add
        ((hz.mul_const 2).const_mul ((r*(s+1)*(2*d):ℕ):ℝ)))
  have ht := med_zero hh v hst hsc hcv
  have h0 := hpt.add (ht.const_mul 4)
  rw [mul_zero,add_zero] at h0
  refine mix ha hb hi hc hcv hf hf' hI hR hs (fun l => mark_bound (hm l) (hg l) _ _)
    hz h0 hD hn ?_
  intro l
  have hz' : 0 ≤ z l := by
    obtain ⟨i,_⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, D l i ≠ 0 by rw [hn];norm_num)
    exact (hD l i).1.trans (hD l i).2
  exact tag_shift (hs l) (hg l) (he l) (hm l) (hD l) hz' (hn l) (hsc l)
    (read l) (hr l) (hv l) (hS l) (v l)

end
end Mask847
