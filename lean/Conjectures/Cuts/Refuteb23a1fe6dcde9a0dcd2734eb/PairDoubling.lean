import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.PairPlaces
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.CrossDoubling
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.CrossFirstBridge

/- SPDX-License-Identifier: Apache-2.0
Adapted from Liam Price, Erdős problem 89, and the Goldbach port for 4.36.0.
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Intersect the two lists of valuations on the same bipartite graph and use three-vector bounds.
-/

noncomputable section
open Finset Real Filter
open scoped Classical

namespace Erdos89.Growth

variable {f g : ℝ → ℝ} {a b c d : ℝ}

open Local Erdos89.Lattice FinitePlace Motion NumberField

variable {P U : Finset ℂ} {E D : Finset Segment} {F : StableField}
    {x s C H N K Q Z R J Y M B A T u v j δ γ η w r : ℝ} {n k m l : ℕ}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {I O : Finset ι}

open Classes Levels
variable {C₀ e t : ℝ} {V : Finset ℂ} {cap : ℕ}

open scoped Pointwise

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem pair_vector_power (hg : 0 < γ) (ha : 0 < a) (hb : 6*γ < b) :
    ∀ᶠ x in atTop, ∀ F : StableField, (Module.finrank ℚ F.K : ℝ) ≤ 100*x^3 →
      64 * vectorCount F a γ x ^ 3 ≤ big b x := by
  obtain ⟨u,hu,hu'⟩ := exists_between hb
  have hp : 0 < u := by linarith
  filter_upwards [vector_power hg ha hu,big_ge hp 64,big_pow hu' 4] with x hx hl hh F hf
  have hc := hx F hf
  have ht : vectorCount F a γ x ≤ big u x := by
    nlinarith [sq_nonneg (vectorCount F a γ x - 1)]
  have hx' : 0 ≤ vectorCount F a γ x := by
    unfold vectorCount Small.patternLimit unitLimit big
    positivity
  apply le_trans _ hh
  calc
    _ ≤ big u x * (big u x)^3 := by gcongr
    _ = _ := by ring

open Progress.CrossHeight

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pair_doubling (hdg : BiDegree) : Doubling := by
  intro b hb
  let γ := min 0.001 (b/7)
  have hg : 0 < γ := by unfold γ; positivity
  have hu : 6*γ < b := by linarith [show γ ≤ b/7 from min_le_right _ _]
  obtain ⟨C,hc,hC⟩ := sparse_count
  obtain ⟨A,hA,hl⟩ := bi_all_large hg (min_le_left _ _)
  obtain ⟨e,he,hs⟩ := bi_all_small (show (0:ℝ) < 0.1 by norm_num) hA hg
  obtain ⟨d,hd,hloss⟩ := deletion_power he
  have ha : 0 < A+1 := by linarith

  filter_upwards [hdg,hl,bi_region_first C hc hC,tendsto_W.eventually hs,
    bi_small_lists hA hC (by linarith),tendsto_W.eventually hloss,
    tendsto_W.eventually (pair_vector_power hg ha hu),tendsto_W.eventually (eventually_ge_atTop 1),
    tendsto_W.eventually (grows hd 64),eventually_ge_atTop 1]
    with n hdg hl hr hs hi hloss hv hw he hn P A₁ B₁ hP hcol hscore
  subst n
  have hp := hcol.bip hn (hscore.trans (by norm_num))
  obtain ⟨F,hf,⟨hF⟩⟩ := hdg P rfl hp
  have hf' : (Module.finrank ℚ F.K:ℝ) ≤ 100*(W P.card)^3 :=
    hf.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw (by decide)) (by norm_num))
  let X := Axis.original hF false
  obtain ⟨G,hG⟩ := cover_all X
  let I := G.filter fun i => (prime i:ℝ) ≤ exp (A*W P.card)
  let O := G.filter fun i => ¬(prime i:ℝ) ≤ exp (A*W P.card)
  have hO : ∀ i ∈ O, exp (A*W P.card) ≤ (prime i:ℝ) := fun i h =>
    (not_le.mp (mem_filter.mp h).2).le
  have hI : ∀ i ∈ I, (prime i:ℝ) ≤ exp (A*W P.card) := fun i h => (mem_filter.mp h).2
  have hc : G ⊆ I ∪ O := le_of_eq (filter_union_filter_not_eq _ _).symm
  obtain ⟨E,hE,h₃,ho⟩ := hl P rfl hp hF hf' O hO X
  obtain ⟨hu,hi⟩ := hi rfl hp hf' I hI

  obtain ⟨D,hD,h₁⟩ := hi X
  have hsmall := hs (hr P rfl hp _ le_rfl) hF hf' I hI X
  obtain ⟨V,_,hv₁,hv₂⟩ := cross_doubling_step hp.data hG hc hD
    (one_le_exp_iff.mpr (by have := zero_le_one.trans hw; positivity))
    h₁ hsmall (one_le_exp_iff.mpr (by have := zero_le_one.trans hw; positivity)) hu ho hE h₃
  have hpos : (0:ℝ) < P.card := by positivity
  refine ⟨V,(mul_le_mul_iff_left₀ hpos).mp (hv₁.trans ?_),
    (mul_le_mul_iff_left₀ (sq_pos_of_pos hpos)).mp (hv₂.trans ?_)⟩
  · have ht : 16 * exp (-d*W P.card) ≤ 1/4 := by
      rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
      linarith
    linarith only [hloss (P.card:ℝ),
      mul_le_mul_of_nonneg_right ht (sq_nonneg (P.card:ℝ))]
  · have hdist : (Cross661.count hp.data.A hp.data.B:ℝ) ≤ P.card := by
      have hb : (Cross661.count hp.data.A hp.data.B:ℝ) ≤ hp.data.bill := by
        apply Nat.cast_le.mpr
        unfold Scale.CrossData.bill
        omega
      exact hb.trans ((bip_bill hn hp.data).trans
        (div_le_self hpos.le (one_le_exp_iff.mpr (by linarith))))
    change 64 * ((Cross661.count hp.data.A hp.data.B:ℝ) *
      vectorCount F (A+1) γ (W P.card)) ^ 3 ≤ _
    have hn' : 0 ≤ vectorCount F (A+1) γ (W P.card) := by
      unfold vectorCount Small.patternLimit unitLimit big
      positivity
    calc
      _ ≤ 64 * ((P.card:ℝ) * vectorCount F (A+1) γ (W P.card))^3 := by gcongr
      _ = 64 * vectorCount F (A+1) γ (W P.card)^3 * (P.card:ℝ)^3 := by ring
      _ ≤ big b (W P.card) * (P.card:ℝ)^3 :=
        mul_le_mul_of_nonneg_right (hv F hf') (by positivity)
      _ = _ := by ring

end Erdos89.Growth
end
