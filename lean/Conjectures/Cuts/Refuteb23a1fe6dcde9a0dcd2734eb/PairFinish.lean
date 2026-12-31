import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.Terminal
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.PairIteration
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ReboxNormalize

/- SPDX-License-Identifier: Apache-2.0
Adapted from Liam Price, Erdős problem 89, and the Goldbach port for 4.36.0.
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Use the product of the two colour sizes instead of the square of the total size.
-/

noncomputable section
open Finset Real Filter NumberField
open scoped Classical Pointwise ComplexConjugate nonZeroDivisors

namespace Erdos89.Rotation.Signal.Wide.Terminal
open Erdos89.Progress Growth Descent Initial Erdos89.FinitePlace Erdos89.Lattice
open Rebox Counting

variable {P A B : Finset ℂ} {t : ℝ} {F : StableField}

theorem cross_room (s : Start P F t) : Nonempty (Room P F (exp (3*t))) := by
  have he : exp (2*t) ≤ exp (3*t) := exp_le_exp.mpr (by linarith [s.large])
  let r := s.room
  exact ⟨{
    min := r.min.trans he
    dim := r.dim.trans he
    disc := r.disc.trans he
    den := r.den
    pos := r.pos
    den_le := fun _ h => (r.den_le _ h).trans (exp_le_exp.mpr he)
    ok := r.ok
    cap := fun _ h => (r.cap _ h).mono (by
      rw [radius,radius,exp_le_exp]
      exact add_le_add_left he _) }⟩

theorem balanced_product (ht : 100 ≤ t) (hp : P = A ∪ B) (hd : Disjoint A B)
    (he : A.card = B.card) :
    exp (-t)*(P.card:ℝ)^2 ≤ (A.card:ℝ)*B.card := by
  have hw : exp (-t) ≤ 1/4 := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp t])
  apply (mul_le_mul_of_nonneg_right hw (sq_nonneg (P.card:ℝ))).trans
  rw [hp,card_union_of_disjoint hd,he,Nat.cast_add]
  exact le_of_eq (by ring)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cross_box_terminal :
    ∀ᶠ t : ℝ in atTop, ∀ {P A B : Finset ℂ} {F : StableField},
      Start P F t → P = A ∪ B → Disjoint A B → A.card = B.card →
      exp (-114*t)*P.card ≤ (Cross661.count A B:ℝ)*√(L P.card) := by
  filter_upwards [cross_terminal_count,scale_event] with t hc hsc P A B F s hp hd he
  have ht := s.large
  have hn := s.many
  have hs : exp (1000000000000*t) ≤ L P.card :=
    (exp_le_exp.mpr (by linarith)).trans s.space
  obtain ⟨rm⟩ := cross_room s
  obtain ⟨T,hf⟩ := select F (L P.card) (exp (100*t))
  have sc := hsc _ hs
  have hm : exp (100*t) ≤ L P.card :=
    (exp_le_exp.mpr (by linarith)).trans hs
  have h := half_density (rm.interval sc.high (swap_range F (L P.card) _)) hm hf
  rw [log_exp] at h
  have ha : A ⊆ P := by rw [hp]; exact subset_union_left
  have hb : B ⊆ P := by rw [hp]; exact subset_union_right
  have hk := hc rm (by omega) hs s.deg s.nonreal ha hb (balanced_product ht hp hd he) hf
  apply le_of_mul_le_mul_left _ (exp_pos (163*t))
  calc
    _ = exp (49*t)*P.card := by rw [← mul_assoc,← exp_add]; ring_nf
    _ ≤ passingRate T * √(L P.card)*P.card :=
      mul_le_mul_of_nonneg_right ((exp_le_exp.mpr (by linarith)).trans h) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [mul_right_comm,← mul_assoc]
      exact mul_le_mul_of_nonneg_right hk (sqrt_nonneg _)

end Erdos89.Rotation.Signal.Wide.Terminal

namespace Erdos89
open Rotation.Signal.Wide.Terminal.Rebox

theorem pair_finish : ∀ᶠ t : ℝ in atTop, PairIteration.Finish exponent t := by
  filter_upwards [bi_normalize_admissible,Rotation.Signal.Wide.Terminal.cross_box_terminal,
    eventually_ge_atTop 0] with t hn ht hz
  intro A B hd he ha
  by_cases h : PairIteration.cost A B ≤ ((A ∪ B).card:ℝ)
  · obtain ⟨u,v,F,hu,⟨s⟩⟩ := hn A B hd he ha h
    obtain ⟨hp,hd',he'⟩ := split_copy hd he hu v
    have hf := ht s hp hd' he'
    rw [cross_copy A B hu v,Progress.copy_card _ hu v] at hf
    exact hf
  apply le_trans _ (le_of_not_ge h)
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) (exp_le_one_iff.mpr (by linarith))

end Erdos89
end
