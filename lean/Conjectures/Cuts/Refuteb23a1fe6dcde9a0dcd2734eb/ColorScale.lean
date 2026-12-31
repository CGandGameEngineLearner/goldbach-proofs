import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ColorGrid
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ColorDisk
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ColorField

/- SPDX-License-Identifier: Apache-2.0
Adapted from Liam Price, Erdős problem 89, Goldbach edition
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes for pairs of opposite colours include larger comparison thresholds and a lower first anchoring precision.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real Erdos89.Additive

variable {P S U : Finset ℂ} {q C v v' u u' : ℝ} {G G' : Motion → Prop}

variable {z : ℂ → ℂ} {N d : ℕ} {y : ℝ}

def biDiscard (N d : ℕ) (C q : ℝ) :=
  2 * ((N:ℝ)^2/exp (3000*q)) + 65 * discarded N d C q

def BiRange (q y : ℝ) : Prop := firstLevel q ≤ 2*y ∧ y ≤ exp q

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.bi_discard (h : Large N q C) (hd : Cap d (Real.log N - 50*q)) :
    Cap (biDiscard N d C q) (2*Real.log N - 15*q) := by
  have h₁ := h.num
  have h₂ := h.discard hd
  unfold biDiscard
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  simp only [max_def]
  split_ifs <;> linarith [h.size,h.big]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.bi_discard_small (h : Large N q C) (hd : Cap d (Real.log N - 50*q)) :
    100*biDiscard N d C q ≤ (N:ℝ)^2 := by
  have hh := h.bi_discard hd
  rw [h.card,← Real.exp_nat_mul]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.bi_start (h : Large P.card q C) (hp : Bip P) (hC : SparseCount C)
    (a : Coordinate P) :
    BiBudget P a.val (middle q) (exp (48000*q)) (biDiscard P.card hp.data.bill C q) := by
  have hc := h.const.nonneg
  have ht : 4 ≤ exp (3000*q) := by linarith [Real.add_one_le_exp (3000*q),h.ge]
  have hh : exp (-100*q) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [h.ge])
  have hT : exp (3000*q)^16 ≤ exp (48000*q) := by
    rw [← Real.exp_nat_mul,exp_le_exp]
    push_cast
    linarith
  have hl := a.bi_listed hp.data hC hc h.pos h.middle_ge h.Hδ (exp_pos _) (exp_pos _) hh
  exact (Coordinate.bi_to_budget (T:=exp (3000*q)) hl hC hc h.middle_ge
    (by linarith) h.pos).lift h.pos ht hT

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def biDoubling (q : ℝ) := ⌈4000000*q⌉₊

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.bi_grid_size (h : Large N q C) :
    2048000*exp (48000*q)^9 ≤ middle q ^ 2 * density q := by
  unfold middle density
  rw [← Real.exp_nat_mul (exp (8*q)) 2,← Real.exp_add]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [exp_le_exp.mpr (show 5*q ≤ 8*q by linarith [h.ge]),
    exp_le_exp.mpr (show q ≤ 8*q by linarith [h.ge]),h.poly,h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.bi_k_pos (h : Large N q C) : 0 < biDoubling q :=
  Nat.ceil_pos.mpr (by linarith [h.ge])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.bi_k_big (h : Large N q C) :
    64*exp (48000*q)^80 ≤ exp (biDoubling q) := by
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  unfold biDoubling
  linarith [Nat.le_ceil (4000000*q),h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.bi_k_small (h : Large N q C) : (biDoubling q:ℝ) ≤ 4000001*q := by
  unfold biDoubling
  linarith [Nat.ceil_lt_add_one (by linarith [h.ge] : 0 ≤ 4000000*q),h.ge]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.bi_rank (h : Large N q C) :
    Cap (rankBound (biDoubling q)) (q/8) := by
  have hk : Cap (biDoubling q) (q/64) := by
    refine ⟨Nat.cast_nonneg _,h.bi_k_small.trans ?_⟩
    have := h.q_cap
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [h.size]
  unfold rankBound
  push_cast
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.bi_loss_small (h : Large N q C) :
    Additive.loss (biDoubling q) ≤ exp q := by
  have := h.bi_rank
  unfold Additive.loss
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.bi_side_cost (h : Large N q C) :
    (4*(side q:ℝ)+1)^rankBound (biDoubling q) ≤ exp (exp (4*q)) := by
  have h₁ : 4*(side q:ℝ)+1 ≤ exp (exp (7*q/2)) := by
    have hs := h.side_bound
    have hv : 1000 * exp (3*q) ≤ exp (7*q/2) := by
      ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
      linarith [h.size]
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    rw [max_def]
    split <;> linarith [Real.add_one_le_exp (3*q),h.ge]
  apply (pow_le_pow_left₀ (by positivity) h₁ _).trans
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  have hh := h.bi_rank
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.ge]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.bi_long (h : Large N q C) :
    8*density q * exp (Additive.loss (biDoubling q)) *
      (4*(side q:ℝ)+1)^rankBound (biDoubling q) < 1 := by
  have hb : 0 ≤ 8*density q * exp (Additive.loss (biDoubling q)) := by unfold density; positivity
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left h.bi_side_cost hb)
  unfold density
  rw [← Real.exp_zero]
  have ht : 10000*exp (4*q) < exp (5*q) := by
    convert exp_step h.size 4 using 1
    norm_num
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.bi_loss_small,exp_le_exp.mpr (show q ≤ 4*q by linarith [h.ge]),
    Real.add_one_le_exp q,h.ge]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.bi_prec_size (h : Large N q C) (hy : BiRange q y) :
    4*precision y ≤ side q := by
  have hv := large_level h.size hy.1
  have hs := prec_high (show 1 ≤ y by linarith [h.ge])
  have h₁ : 4*(precision y:ℝ) ≤ exp (exp (3*q)) := by
    have h₂ := exp_step h.size 1
    have ht := exp_le_exp.mpr (show (1+1)*q ≤ 3*q by linarith [h.ge])
    rw [one_mul] at h₂
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [hy.2,Real.add_one_le_exp q,h.ge]
  exact_mod_cast (h₁.trans (Nat.le_ceil _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.bi_prec_dispersion (h : Large N q C) (hy : BiRange q y) :
    361*exp (10*biDoubling q)*exp (48000*q)^16 ≤ exp (-120*y)^2 * precision y := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (prec_low y)
    (show 0 ≤ exp (-120*y)^2 by positivity))
  rw [← Real.exp_nat_mul (-120*y),← Real.exp_add]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [large_level h.size hy.1,h.bi_k_small,h.ge]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.bi_prec_parents (h : Large N q C) (hy : BiRange q y) :
    100352*exp (48000*q)^8 ≤ exp (-120*y)*middle q*density q := by
  have hh : 10000*exp (5*q) < exp (6*q) := by
    convert exp_step h.size 5 using 1
    norm_num
  have h₁ := exp_le_exp.mpr (show 6*q ≤ 8*q by linarith [h.ge])
  have h₂ := exp_le_exp.mpr (show q ≤ 5*q by linarith [h.ge])
  unfold middle density
  rw [← Real.exp_add,← Real.exp_add]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.poly,h.ge,hy.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.bi_prec_loss (h : Large N q C) (hy : BiRange q y) :
    50000*exp (-120*y) ≤ 1 ∧ 3200000*exp (-120*y)*C*L N ≤ exp (-100*y) := by
  have hc := h.const
  have hv := large_level h.size hy.1
  constructor
  · rw [← Real.exp_zero]
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [h.ge]
  rw [h.log]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.ge]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.bi_slopes (h : Large P.card q C) (hp : Bip P)
    (hC : SparseCount C) (a : Coordinate P) :
    ∃ s E, Extraction P a.val (density q) (biDiscard P.card hp.data.bill C q) (exp (48000*q)) s E ∧
      ∀ y, BiRange q y → SlopeBound a E (middle q) (precision y) (exp (-100*y)) := by
  have h₁ : 0 < density q := exp_pos _
  have h₂ : density q ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [exp_pos (5*q)])
  have ht : 1 ≤ exp (48000*q) := Real.one_le_exp_iff.mpr (by linarith [h.ge])
  have hs : 1 ≤ side q := Nat.ceil_pos.mpr (exp_pos _)
  obtain ⟨s,E,he,hh⟩ := (h.bi_start hp hC a).slopes (M:=side q) hC h.const.nonneg h.middle_ge
    h.pos h₁ h₂ h.density_pos ht h.bi_grid_size (h.bi_discard_small (h.bi_distances hp))
    h.bi_k_big h.bi_k_pos hs h.bi_long
  refine ⟨s,E,he,?_⟩
  intro y hy
  have hv := h.bi_prec_loss hy
  exact (hh _ (prec_pos y) (h.bi_prec_size hy) _ (exp_pos _) hv.1
    (h.bi_prec_dispersion hy) (h.bi_prec_parents hy)).mono Subset.rfl hv.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.bi_w_upper (h : Large N q C) : exp (-7*q) ≤ 1/8 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<8),← exp_zero]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.bi_gap (h : Large P.card q C) (hp : Bip P) :
    16 * (hp.data.bill:ℝ) * gapCost P.card C (middle q) (exp (-200*q))
      (exp (-100*(firstLevel q/2))) < exp (-7*q)^4 * P.card := by
  have hc := h.const
  have hd := h.bi_distances hp
  have ht := large_level h.size (le_refl (firstLevel q))
  have hg : Cap (gapCost P.card C (middle q) (exp (-200*q))
      (exp (-100*(firstLevel q/2)))) (12*q) := by
    rw [gapCost,middle,Real.log_exp,h.log]
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    simp only [max_def]
    split_ifs <;> linarith [h.size]
  conv_rhs => rw [h.card,← Real.exp_nat_mul,← Real.exp_add]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.bi_round (h : Large N q C) :
    (4096*(precision (firstLevel q/2):ℝ))^2 ≤ exp (400*firstLevel q) := by
  have hv := large_level h.size (le_refl (firstLevel q))
  have := prec_high (by linarith [h.ge] : 1 ≤ firstLevel q/2)
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.ge]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.bi_rad (h : Large N q C) (hy : Range q y) :
    1000*density q*exp (48000*q)^16 < exp (-y) := by
  unfold density
  have he : 10000*exp q < exp (2*q) := by
    convert exp_step h.size 1 using 1
    all_goals norm_num
  have hh := exp_le_exp.mpr (show 2*q ≤ 5*q by linarith [h.ge])
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.ge,h.poly,hy.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.bi_disk_cost (h : Large P.card q C) (hp : Bip P) (hy : Range q y) :
    (hp.data.bill:ℝ) * (64*C*Real.log (middle q) +
      (7744*exp (48000*q)^96/exp (-y))^4*exp (-100*y)) < P.card/16 := by
  have hc := h.const
  have hd := h.bi_distances hp
  rw [middle,Real.log_exp,lt_div_iff₀ (by norm_num : (0:ℝ)<16)]
  conv_rhs => rw [h.card]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  rw [max_def]
  split <;> linarith [h.size,large_level h.size hy.1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.bi_loss_bound {s : ℝ} {E : Finset ℂ}
    (h : Large P.card q C) (hp : Bip P)
    (he : Extraction P z (density q) (biDiscard P.card hp.data.bill C q) (exp (48000*q)) s E) :
    ((P \ E).card:ℝ) ≤ exp (-10*q)*P.card ∧ 3*P.card ≤ 4*E.card := by
  have hv := h.bi_discard (h.bi_distances hp)
  have hn : (0:ℝ) < P.card := Nat.cast_pos.mpr h.pos
  have hh := he.loss
  constructor
  · apply le_of_mul_le_mul_right _ hn
    apply hh.trans
    conv_rhs => rw [h.card,← Real.exp_add,← Real.exp_add]
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [h.size]
  apply small_loss he.sub hn hh
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<4)]
  conv_rhs => rw [h.card,← Real.exp_nat_mul]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.bi_normalize (h : Large P.card q C) (hp : Bip P)
    (hC : SparseCount C) (a : Coordinate P) :
    ∃ b : Coordinate P, ∃ S, Normalized b q S ∧ b.slope = a.slope ∧
      ∃ r : ℝ, 0 < r ∧ ∃ c : ℂ, ∀ x, b.val x = (a.val x-c)/r := by
  obtain ⟨s,E,he,hs⟩ := h.bi_slopes hp hC a
  obtain ⟨hl,hl'⟩ := h.bi_loss_bound hp he
  have hw : exp (-7*q) * P.card ≤ E.card := by
    have h₁ : 3*(P.card:ℝ) ≤ 4*E.card := by exact_mod_cast hl'
    nlinarith [h.bi_w_upper]
  have hlevel := large_level h.size (le_refl (firstLevel q))
  have hr : BiRange q (firstLevel q/2) := ⟨by linarith,by linarith [h.first,h.ge]⟩
  obtain ⟨b,hb,hc,ht,r,hr',c,hb'⟩ := (hs _ hr).bi_anchor hp.data (prec_pos _)
    hC h.const.nonneg h.middle_ge h.pos he.sub hl' h.w_lower hw h.Hδ (exp_pos _)
    (exp_pos _).le (h.bi_gap hp)
  let F := fun x => (4096*(precision (firstLevel q/2):ℝ))^2 ≤ ‖b.val x‖
  let S := E.filter fun x => ¬ F x
  have hu : S ⊆ E := filter_subset _ _
  have hu' := hu.trans he.sub
  have hs' : ∀ y, Range q y → SlopeBound b E (middle q) (precision y) (exp (-100*y)) := by
    intro y hy
    have hy' : BiRange q y := ⟨by linarith [hy.1,h.ge],hy.2⟩
    simpa only [SlopeBound,Close,hb] using hs y hy'
  refine ⟨b,S,⟨hu',?_,?_,?_,fun y hy => (hs' y hy).mono hu le_rfl⟩,hb,r,hr',c,hb'⟩
  · have heq : (P \ S).card = (P \ E).card + (E.filter F).card := by
      have h₁ := card_sdiff_add_card_eq_card he.sub
      have h₂ := card_sdiff_add_card_eq_card hu'
      have h₃ : (E.filter F).card + S.card = E.card := card_filter_add_card_filter_not _
      omega
    rw [heq,Nat.cast_add]
    apply (add_le_add hl ht.le).trans
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    rw [max_def]
    split <;> linarith [h.size]
  · intro x hx
    exact (le_of_not_ge (mem_filter.mp hx).2).trans h.bi_round
  intro y hy x
  have ht' : 512*(precision y:ℝ) ≤ exp (400*y) := by linarith [h.round hy]
  exact lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hu)))
    (he.bi_disk hp.data hb' hr' hc h.bi_w_upper h.pos hl' hC h.const.nonneg h.middle_ge (hs' y hy)
      (prec_pos _) ht' (exp_pos _).le (h.bi_disk_cost hp hy) (h.bi_rad hy) (exp_pos _) x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.bi_family (h : Large P.card q C) (hp : Bip P) (hC : SparseCount C)
    {K : Subfield ℂ} (ho : Over P K) (A : Finset (K →+* ℂ)) (ha : Cap A.card q)
    (he : ∀ E ∈ conflicts A, ¬Over P E) :
    ∃ (a : A → Coordinate P) (S : Finset ℂ) (G : Motion → Prop),
      (∀ i : A, (a i).slope = multiplier i.val) ∧ Family P q a S G ∧
      ((P \ S).card:ℝ) ≤ exp (-5*q)*P.card ∧
      Supply S G (exp (-16*q)*P.card^2) (exp (24*q)*P.card^3) := by
  obtain ⟨f⟩ := lift_of_over ho
  choose a T hb using fun i : A => h.bi_normalize hp hC (f.coordinate i.val)
  have hs (i : A) : (a i).slope = multiplier i.val := (hb i).2.1
  have hw : Cap (Fintype.card A) q := by simpa using ha
  obtain ⟨S,hS,ht,hl,hb'⟩ := h.common hw (fun i => (hb i).1)
  let G₀ := fun g => Middle P (middle q) g ∧ separates A g.u
  have hg : Supply S G₀ _ _ := (h.bi_separation hp hC ho A ha he).mono hS (fun _ hg => hg)
    le_rfl le_rfl
  let G := fun g => G₀ g ∧ ∀ i, Band q ((a i).slope g)
  refine ⟨a,S,G,hs,⟨hS,fun i _ hx => (hb i).1.bounded _ (ht i hx),?_,?_,
    fun _ hh => hh.1.1,?_,fun _ hh => hh.2⟩,hl,?_⟩
  · intro i y hy c
    exact lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (ht i))))
      ((hb i).1.disk y hy c)
  · exact fun i y hy => ((hb i).1.slopes y hy).mono (ht i) le_rfl
  · intro g hh i j hij
    simp only [hs] at hij
    exact Subtype.ext (multiplier_inj hh.1.2 i.property j.property hij)
  apply (hg.inter hb').mono Subset.rfl (fun _ hh => hh) _ (by simp)
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  rw [max_self];linarith [h.size]

end Erdos89.Scale
end
