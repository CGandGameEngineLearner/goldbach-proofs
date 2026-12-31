import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.SSum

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
variable {ι : Type} [Fintype ι] {D : E d l → ℝ} {z δ β : ℝ} {N : ℕ}
  {W : Type} [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ]
  {S : W → Perm (X d l)} {g : W → ℝ} {φ : Perm (X d l) → ι}

lemma bit_shift (hs : Law β ρ S) (hg : TestBound g)
    (hD : ∀ i, 0 ≤ D i ∧ D i ≤ z) (hz : 0 ≤ z) (hn : ∑ i, D i = 1)
    (hc : ∀ σ, (univ.filter (fun e : E d l => φ (σ * step d l e) ≠ φ σ)).card ≤ N)
    (G : ι → W → ℝ) (hG : ∀ i, TestBound (G i)) (hsg : ∀ i, Shift ρ S (G i) D δ)
    {M : W → ℝ} (hM : Integrable M ρ) (hm : ∀ w, |g w - G (φ (S w)) w| ≤ M w) :
    Shift ρ S g D ((Fintype.card ι:ℝ) * δ + (2 * (∫ w, M w ∂ρ) + N * (z * 2))) := by
  intro F hF
  let R (v : W → ℝ) (A : Perm (X d l) → ℝ) (w : W) :=
    v w * A (S w) - v w * afterStep D A (S w)
  have hR {v : W → ℝ} {A : Perm (X d l) → ℝ} (hv : TestBound v)
      (hA : ∀ σ, |A σ| ≤ 1) : Integrable (R v A) ρ ∧
        (∫ w, R v A w ∂ρ) = weigh ρ S v A - weigh ρ S v (afterStep D A) := by
    have h1 := test_int hs hv hA
    have h2 := test_int hs hv (mix_bound (fun i => (hD i).1) hn hA)
    exact ⟨h1.sub h2,integral_sub h1 h2⟩
  let U (i : ι) := R (G i) (bitTest φ F i)
  have hu (i) (_ : i ∈ univ) : Integrable (U i) ρ :=
    (hR (hG i) (bit_one hF i)).1
  have hsum : |∫ w, ∑ i, U i w ∂ρ| ≤ (Fintype.card ι:ℝ) * δ := by
    rw [integral_finsetSum _ hu]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => δ) ?_).trans_eq
      (by simp))
    intro i _
    unfold U
    rw [(hR (hG i) (bit_one (φ:=φ) hF i)).2]
    exact hsg i _ (bit_one hF i)
  have he : |(∫ w, R g F w ∂ρ) - ∫ w, ∑ i, U i w ∂ρ| ≤
      2 * (∫ w, M w ∂ρ) + N * (z * 2) := by
    rw [← integral_sub (hR hg hF).1 (integrable_finsetSum _ hu), ← Real.norm_eq_abs]
    let b := (N:ℝ) * (z * 2)
    have ht : Integrable (fun w => 2*M w + b) ρ :=
      (hM.const_mul (2:ℝ)).add (integrable_const b)
    refine (norm_integral_le_of_norm_le ht (ae_of_all _ fun w => ?_)).trans_eq ?_
    · rw [Real.norm_eq_abs]
      exact bit_point hD hz hn hF (S w) (hc _) (fun i => G i w) (fun i => (hG i).2 w) (hm w)
    rw [integral_add (hM.const_mul (2:ℝ)) (integrable_const _),integral_const_mul]
    simp [b]
  change |weigh ρ S g F - weigh ρ S g (afterStep D F)| ≤ _
  rw [← (hR hg hF).2]
  rw [abs_le] at hsum he ⊢
  constructor <;> linarith

end
end Mask847
