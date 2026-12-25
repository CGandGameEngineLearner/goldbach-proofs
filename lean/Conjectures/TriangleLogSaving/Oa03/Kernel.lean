import Conjectures.TriangleLogSaving.Oa03.Graph

open Finset WOa01
namespace WOa03

def annih (z : Z) (v : List ℤ) : Prop := ∀ w : W, (∑ i ∈ I, (vecGet v i : ℝ) * lin (tab z i) w) = 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
lemma kernel (a b k : ℕ) (ha2 : a ∈ range 2) (hb8 : b ∈ range 8) (hk4 : k ∈ range 4) :
    annih (cfg a b k) lker0 ∧ annih (cfg a b k) (v1List.getD a []) ∧
    annih (cfg a b k) (v2List.getD b []) ∧ annih (cfg a b k) (v3List.getD k []) := by
  have h1s := tq_sub_H.1 a ha2
  have h2s := tq_sub_H.2.1 b hb8
  have h3s := tq_sub_H.2.2 k hk4
  unfold annih cfg
  refine ⟨fun w => ?_,fun w => ?_,fun w => ?_,fun w => ?_⟩
  · refine dot_zero_of_coeff_zero _ _ _ _ _ fun x hx => ?_
    dsimp only [H1, H2, H3]
    rw [coeffFix_eq_fast _ lker0_ok.1 hx,
      pair_sum_sym _ H1L _ h1s 94 95 x (lker0_ok.2.1.1 rfl),
      pair_sum_sym _ H2L _ h2s 138 140 x (lker0_ok.2.1.2.1 rfl),
      pair_sum_sym _ H3L _ h3s 175 176 x (lker0_ok.2.1.2.2 rfl)]
    exact lker0_ok.2.2 x hx
  · refine dot_zero_of_coeff_zero _ _ _ _ _ fun x hx => ?_
    dsimp only [H1, H2, H3]
    rw [coeffFix_eq_fast _ (v1_ok a ha2).1 hx,
      pair_sum_val _ H1L _ h1s 94 95 x,
      pair_sum_sym _ H2L _ h2s 138 140 x ((v1_ok a ha2).2.1.2.1 rfl),
      pair_sum_sym _ H3L _ h3s 175 176 x ((v1_ok a ha2).2.1.2.2 rfl)]
    exact (v1_ok a ha2).2.2 x hx
  · refine dot_zero_of_coeff_zero _ _ _ _ _ fun x hx => ?_
    dsimp only [H1, H2, H3]
    rw [coeffFix_eq_fast _ (v2_ok b hb8).1 hx,
      pair_sum_sym _ H1L _ h1s 94 95 x ((v2_ok b hb8).2.1.1 rfl),
      pair_sum_val _ H2L _ h2s 138 140 x,
      pair_sum_sym _ H3L _ h3s 175 176 x ((v2_ok b hb8).2.1.2.2 rfl)]
    exact (v2_ok b hb8).2.2 x hx
  · refine dot_zero_of_coeff_zero _ _ _ _ _ fun x hx => ?_
    dsimp only [H1, H2, H3]
    rw [coeffFix_eq_fast _ (v3_ok k hk4).1 hx,
      pair_sum_sym _ H1L _ h1s 94 95 x ((v3_ok k hk4).2.1.1 rfl),
      pair_sum_sym _ H2L _ h2s 138 140 x ((v3_ok k hk4).2.1.2.1 rfl),
      pair_sum_val _ H3L _ h3s 175 176 x]
    exact (v3_ok k hk4).2.2 x hx

end WOa03
