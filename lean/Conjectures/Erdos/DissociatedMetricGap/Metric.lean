import Mathlib
import Conjectures.Erdos.DissociatedMetricGap.Transfer
import Conjectures.Erdos.DissociatedMetricGap.Input

open Finset
open scoped Classical
namespace Gap963

variable {t r q h : ℕ} {δ : ℝ} {S : Finset ℝ}

private theorem lift_packet (hp : 0 < δ) (hs : Separated δ S) (C : ℕ)
    (hc : 0 < C) (hn : 512*C ≤ S.card)
    (hw : ∀ (K : ℕ) (T : Finset ℕ), 0 < K → Clear K T → C ≤ T.card → Packet K h T) :
    ∃ U ⊆ S, U.card = h ∧ Stable δ U := by
  obtain ⟨K,T,hk,ht,hn',back⟩ := discretize S h hp hs (by omega)
  obtain ⟨J,inst,hJ,x,hx,hg⟩ := hw K T hk ht (by omega)
  exact back J inst hJ x hx hg

theorem basic (hp : 0 < δ) (hs : Separated δ S) (hn : 2^246*2^h ≤ S.card) :
    ∃ U ⊆ S, U.card = h ∧ Stable δ U :=
  lift_packet hp hs (2^237*2^h) (by positivity)
    (by rw [← mul_assoc]; exact hn) (fun _ _ hk ht => packet_basic h hk ht)

/-- Every modular system distinguishing equal-sized subsets transfers to
    separated subset sums on the line with constant multiplicative overhead. -/
theorem transfer (hp : 0 < δ) (hs : Separated δ S)
    (ht : 4096 ≤ t) (hr : 0 < r) (hpow : (t+r)^10 ≤ t^96)
    (hq : 0 < q) {b : Fin r → ℕ} (hb : Oz.BalancedModular q b)
    (hn : 2^248*q*2^t ≤ S.card) :
    ∃ U ⊆ S, U.card = t+r ∧ Stable δ U :=
  lift_packet hp hs (2^239*q*2^t) (by positivity)
    (by rw [← mul_assoc,← mul_assoc]; exact hn)
    (fun _ _ hk hT => packet_transfer hk hT ht hr hpow hq hb)

private theorem half_power (ht : 4096 ≤ t) (hr : r ≤ t) : (t+r)^10 ≤ t^96 := by
  calc
    _ ≤ (2*t)^10 := Nat.pow_le_pow_left (by omega) _
    _ = 2^10*t^10 := mul_pow _ _ _
    _ ≤ t*t^10 := Nat.mul_le_mul_right _ (by omega)
    _ = t^11 := by rw [pow_succ _ 10, mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

private theorem amplified (hp : 0 < δ) (hs : Separated δ S)
    {d : ℕ} (ht : 4096 ≤ t) (hr : 0 < r) (htr : r ≤ t)
    (hd : 1 ≤ d) (hc : (2^d)^3 ≤ r)
    (hn : 249+(t+r) ≤ Nat.log 2 S.card + d) (hne : S.card ≠ 0) :
    ∃ U ⊆ S, U.card = t+r ∧ Stable δ U := by
  obtain ⟨q,b,hq,hb,_,hw⟩ := Oz.good_of_cube
    (show 2 ≤ 2^d by exact (Nat.pow_le_pow_right (by decide : 0 < 2) hd)) hc
  refine transfer hp hs ht hr (half_power ht htr) hq hw ?_
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℕ)^d by positivity)
  calc
    _ = 2^248*(2^d*q)*2^t := by ac_rfl
    _ ≤ 2^248*(2*2^r)*2^t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb)
    _ = 2^(249+(t+r)) := by
      rw [pow_add, pow_add _ t, show 249 = 248 + 1 from rfl, pow_succ _ 248]
      ac_rfl
    _ ≤ 2^(Nat.log 2 S.card+d) := Nat.pow_le_pow_right (by decide) hn
    _ ≤ _ := by rw [pow_add, mul_comm]; exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hne)

/-- A constant-loss second-order estimate for metric dissociation.
    All logarithms here are integer parts, with log(0) defined as zero. -/
theorem metric (hp : 0 < δ) (hs : Separated δ S) :
    ∃ U ⊆ S, Nat.log 2 S.card + Nat.log 2 (Nat.log 2 S.card) / 3 ≤ U.card + 250 ∧
      Stable δ U := by
  let L := Nat.log 2 S.card
  let J := Nat.log 2 L
  let h := L + J/3 - 250
  by_cases hz : h = 0
  · refine ⟨∅,empty_subset _,?_,?_⟩
    · change L + J/3 ≤ _ + 250
      omega
    · intro A hA B hB hne
      exact (hne (subset_empty.mp hA |>.trans (subset_empty.mp hB).symm)).elim
  have hn : S.card ≠ 0 := by
    intro he
    simp [h,J,L,he] at hz
  suffices hv : ∃ U ⊆ S, U.card = h ∧ Stable δ U by
    obtain ⟨U,hU,hU',hst⟩ := hv
    exact ⟨U,hU,by change L + J/3 ≤ _ + 250; omega,hst⟩
  by_cases hj : J < 15
  · apply basic hp hs
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide) (show 246+h ≤ L by omega)).trans
      (Nat.pow_log_le_self _ hn)
  have hL : L ≠ 0 := by intro he; simp [J,he] at hj
  have hJ : 2^J ≤ L := Nat.pow_log_le_self _ hL
  have hbig : 32768 ≤ L := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 15 ≤ J by omega)).trans hJ
  let r := h / 2
  let t := h - r
  let d := J / 3 - 1
  have hc : (2^d)^3 ≤ r := by
    have hh : (2^d)^3*8 ≤ L := by
      rw [← pow_mul, show 8 = 2^3 from rfl, ← pow_add]
      exact (Nat.pow_le_pow_right (by decide) (show d*3 + 3 ≤ J by omega)).trans hJ
    omega
  rw [show h = t+r by omega]
  exact amplified hp hs (by omega) (by omega) (by omega) (by omega) hc
    (by change _ ≤ L + d; omega) hn

end Gap963
