import Conjectures.Goldbach.SurplusAffineTransfer.LocalIdentityLocalMixedLeftLocalMarkedMoveCost
import Conjectures.Goldbach.SurplusAffineTransfer.LocalIdentityLocalMixedLeftLocalMarkedMoveExceptional

noncomputable section
open Finset Filter
open scoped Classical
namespace SAXTMV

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
lemma point_bound {N x : ℕ} {c ε D : ℝ} (hn : 4 ≤ N) (hc : c ≤ 1/2)
    (he : ε < 1/1000) (hD : 0 < D)
    (hτ : ∀ n : ℕ, 0 < n → (n.divisors.card:ℝ) ≤ D*(n:ℝ)^((1:ℝ)/12))
    (hx : x ∈ X N) :
    P x * |S N (Y N) (C N c) (N-x) - S N (Z N ε) (C N c) (N-x)| ≤
      (P+B N c) x * major N c (Z N ε) (N-x) +
      (if x ∈ exceptional N then 10 * (D*(N:ℝ)^((1:ℝ)/12)) else 0) := by
  obtain ⟨hx1,hx2⟩ := mem_Icc.mp (mem_filter.mp hx).1
  have hxN : x ≤ N := by omega
  have hy : 1 ≤ N-x := by omega
  have hyN : N-x ≤ N := Nat.sub_le _ _
  have hp : P x ≤ (P+B N c) x := by
    rw [Pi.add_apply]
    exact le_add_of_nonneg_right (by unfold B; split_ifs <;> norm_num)
  have hp' : 0 ≤ (P+B N c) x := le_trans (by unfold P; split_ifs <;> norm_num) hp
  by_cases hexc : x ∈ exceptional N
  · rw [ite_eq_left hexc]
    apply le_add_of_nonneg_of_le (mul_nonneg hp' (major_nn hn hc _ _))
    have hl := hl0 hn
    have hlY : Real.log (Y N) ≤ L N := by
      rw [Y, Real.log_mul (Real.sqrt_pos.mpr (hn0 hn)).ne' (Real.exp_pos _).ne',
        Real.log_sqrt (hn0 hn).le,Real.log_exp]
      unfold L at *
      nlinarith [pow_nonneg (sq_nonneg (Real.log (Real.log N))) 2,
        show 0 ≤ (Real.log (Real.log N))^4 by positivity]
    have hlZ : Real.log (Z N ε) ≤ L N := by
      rw [Z,Real.log_rpow (hn0 hn)]
      exact mul_le_of_le_one_left hl.le (by linarith)
    refine le_trans (mul_le_of_le_one_left (abs_nonneg _)
      (show P x ≤ 1 by unfold P; split_ifs <;> norm_num)) ?_
    refine (abs_sub _ _).trans ((add_le_add (S_bound hn hc (hy0 hn) hlY hy hyN)
      (S_bound hn hc (hz0 hn ε) hlZ hy hyN)).trans ?_)
    have hd := (hτ _ hy).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hyN) (by norm_num)) hD.le)
    linarith only [hd]
  · rw [ite_eq_right hexc,add_zero]
    have hyb : N-x ∉ rpBad N := fun h => hexc (mem_union_right _
      (mem_image.mpr ⟨N-x,h,Nat.sub_sub_self hxN⟩))
    have hs := S_major hn hc (hz0 hn ε) hy hyN (by
      intro r hr
      obtain ⟨hp,h3,_⟩ := mem_filter.mp hr
      exact rpSimple hn hy hyN hyb (Nat.mem_primeFactors.mp hp).1 h3)
    exact mul_le_mul hp hs (abs_nonneg _) hp'

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
theorem result (hs : HingeMove) :
    ∀ δ : ℝ, 0 < δ → δ < 1/20 → ∀ η : ℝ, 0 < η →
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ ε : ℝ, 0 < ε → ε < 1/1000 → ε < e₀ →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      br N P (fun n => |S N (Y N) (C N (1/2-δ)) n -
        S N (Z N ε) (C N (1/2-δ)) n|) ≤ η := by
  intro δ hd hd' η hη
  obtain ⟨D,hD,N₁,h₁⟩ := Conjectures.Goldbach.SurplusAffineMarkCost δ hd hd'
  let K := (η/2)/(1+D)
  have hk : 0 < K := by unfold K; positivity
  obtain ⟨e,he,h⟩ := hs δ hd hd' K hk
  refine ⟨e,he,?_⟩
  intro ε hε hε' hεe
  obtain ⟨N₀,h₀⟩ := h ε hε hε' hεe
  obtain ⟨D',hD',hτ,hb⟩ := divisor_cost hη
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop N₀,eventually_ge_atTop N₁,hb,
    eventually_ge_atTop (4:ℕ)] with N hN hN' hbad hn
  intro heven
  have hc : 1/2-δ ≤ 1/2 := sub_le_self _ hd.le
  have hw := total_cost (V := Z N ε) hn (by linarith) hc hk (h₀ N hN heven) (h₁ N hN' heven)
  rw [br,div_le_iff₀ (M_pos hn)]
  refine (sum_le_sum (fun x hx => point_bound hn hc hε' hD' hτ hx)).trans ?_
  rw [sum_add_distrib]
  refine (add_le_add hw hbad).trans_eq ?_
  rw [show K*(1+D) = η/2 from div_mul_cancel₀ _ (by positivity)]
  ring

end SAXTMV
