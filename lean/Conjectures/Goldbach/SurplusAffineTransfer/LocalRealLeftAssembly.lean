import Conjectures.Goldbach.SurplusAffineTransfer.LocalRealLeftPoint
import Conjectures.Goldbach.SurplusAffineTransfer.LocalRealLeftCost

noncomputable section
open Finset Filter
open scoped Classical
namespace SAXTLL

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
private lemma central {a : ℝ} (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)^(1-a) ≤ lo N := by
  obtain ⟨N₀,h₀⟩ := rpLog ha zero_lt_one 300
  filter_upwards [eventually_ge_atTop N₀,eventually_ge_atTop (4:ℕ)] with N hN hn
  have hL := hl0 hn
  have hh := h₀ N hN
  rw [one_mul] at hh
  apply (le_div_iff₀ (pow_pos hL 300)).mpr
  refine (mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg (Nat.cast_nonneg N) _)).trans_eq ?_
  rw [← Real.rpow_add (hn0 hn), sub_add_cancel,Real.rpow_one]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
private lemma combine {N : ℕ} {c ε W D a η : ℝ} (hn : 4 ≤ N)
    (hc : c ≤ 1/2) (he : ε < 1/1000) (ha : 0 < a) (ha' : a*W = η/2)
    (hl : (N:ℝ)^(1-a) ≤ lo N) (hD : 0 < D)
    (hτ : ∀ n : ℕ, 0 < n → (n.divisors.card:ℝ) ≤ D*(n:ℝ)^((1:ℝ)/12))
    (hw : (∑ x ∈ X N, (P+B N c) x * major N c (Z N ε) (N-x)) ≤ W*M N)
    (hb : (∑ x ∈ X N, if x ∈ exceptional N then 5 * (D*(N:ℝ)^((1:ℝ)/12)) else 0) ≤
      (η/2) * M N) :
    |br N (T N (Z N ε)) (S N (Z N ε) (C N c)) - br N P (S N (Z N ε) (C N c))| ≤ η := by
  rw [br,br,← sub_div,abs_div,abs_of_pos (M_pos hn),div_le_iff₀ (M_pos hn),← sum_sub_distrib]
  simp_rw [← sub_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (fun x hx => point_bound hn hc he ha hl hD hτ hx)).trans ?_
  rw [sum_add_distrib,← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left hw ha.le) hb).trans_eq ?_
  rw [← mul_assoc, ha']
  ring

set_option maxHeartbeats 2500000 in
theorem result (hs : HingeSize) :
    ∀ δ : ℝ, 0 < δ → δ < 1/20 → ∀ ε : ℝ, 0 < ε → ε < 1/1000 →
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    |br N (T N (Z N ε)) (S N (Z N ε) (C N (1/2-δ))) -
      br N P (S N (Z N ε) (C N (1/2-δ)))| ≤ η := by
  intro δ hd hd' ε he he' η hη
  obtain ⟨W,hW,hw⟩ := obtain_cost hs hd hd' he he'
  obtain ⟨D,hD,hτ,hb⟩ := divisor_cost hη
  let a := (η/2)/W
  have ha : 0 < a := by unfold a; positivity
  have ha' : a*W = η/2 := div_mul_cancel₀ _ hW.ne'
  apply eventually_atTop.mp
  filter_upwards [central ha,hw,hb,eventually_ge_atTop (4:ℕ)] with N hl h₁ h₂ hn
  intro hEven
  exact combine hn (sub_le_self _ hd.le) he' ha ha' hl hD hτ (h₁ hEven) h₂

end SAXTLL
