import Conjectures.OddPerfect.UpwardOrderUnconditional.QuinticMatching

/-! Uniform counting for the log-scale matching. The paper's qualitative
p-adic facts enter as separation, small exponents and colour spacing. -/
namespace UpwardOrder.Quintic
open Finset
open scoped Classical
noncomputable section

/-- When matching colours cannot recur on a dyadic shell, the growth of
the first colour component bounds the whole counting function. -/
theorem dyadic_count (S : Finset ℕ) (w h tag : ℕ → ℕ) (K : ℕ)
    (hk : 0 < K) (ht : ∀ y ∈ S, tag y < 5)
    (he : ∀ y ∈ S, 10*K*(h y + 1) ≤ w y)
    (hg : ∀ y ∈ S, ∀ z ∈ S, w y ≤ 2*w z → w z ≤ 2*w y →
      h y = h z → tag y = tag z → y = z) (X : ℕ) :
    K*(S.filter fun y => w y ≤ X).card ≤ X := by
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    by_cases hX : X = 0
    · subst X
      have hz : (S.filter fun y => w y ≤ 0) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        obtain ⟨hy,hw⟩ := mem_filter.mp hy
        have hp : 0 < 10*K*(h y + 1) := by positivity
        exact (not_lt_of_ge hw) (hp.trans_le (he y hy))
      rw [hz,card_empty,mul_zero]
    have hi := ih (X/2) (by omega)
    let A := S.filter fun y => w y ≤ X/2
    let B := S.filter fun y => X/2 < w y ∧ w y ≤ X
    let code := fun y => 5*h y + tag y
    have hinj : Set.InjOn code B := by
      intro y hy z hz heq
      obtain ⟨hy,hy₁,hy₂⟩ := mem_filter.mp hy
      obtain ⟨hz,hz₁,hz₂⟩ := mem_filter.mp hz
      have := ht y hy
      have := ht z hz
      unfold code at heq
      exact hg y hy z hz (by omega) (by omega) (by omega) (by omega)
    have hs : B.image code ⊆ range (X/(2*K)) := by
      intro a ha
      obtain ⟨y, hy, rfl⟩ := mem_image.mp ha
      obtain ⟨hy,_,hw⟩ := mem_filter.mp hy
      rw [mem_range]
      have hcode : code y + 1 ≤ 5*(h y + 1) := by
        have := ht y hy
        unfold code
        omega
      apply Nat.le_div_iff_mul_le (by positivity : 0 < 2*K) |>.mpr
      calc
        (code y+1)*(2*K) ≤ 5*(h y+1)*(2*K) := Nat.mul_le_mul_right _ hcode
        _ = 10*K*(h y+1) := by ring
        _ ≤ X := (he y hy).trans hw
    have hc := card_le_card hs
    rw [card_image_of_injOn hinj,card_range] at hc
    have hb := (Nat.le_div_iff_mul_le (by positivity : 0 < 2*K)).mp hc
    rw [show B.card*(2*K) = 2*(K*B.card) by ring] at hb
    have hu : (S.filter fun y => w y ≤ X) ⊆ A ∪ B := by
      intro y hy
      obtain ⟨hy,hw⟩ := mem_filter.mp hy
      rw [mem_union]
      by_cases hq : w y ≤ X/2
      · exact Or.inl (mem_filter.mpr ⟨hy,hq⟩)
      · exact Or.inr (mem_filter.mpr ⟨hy,by omega,hw⟩)
    have hcard := Nat.mul_le_mul_left K ((card_le_card hu).trans (card_union_le A B))
    rw [mul_add] at hcard
    change K*A.card ≤ X/2 at hi
    omega

theorem low_high (S : Finset ℕ) (w : ℕ → ℕ) {a c : ℕ}
    (hc : 0 < c) (hsum : (∑ y ∈ S, w y) ≤ a)
    (hcount : ∀ X, 16*c*c*(S.filter fun y => w y ≤ X).card ≤ X) :
    c*S.card ≤ Nat.sqrt a := by
  let s := Nat.sqrt a
  let X := 8*c*s
  let A := S.filter fun y => w y ≤ X
  let B := S.filter fun y => X < w y
  have ha : 2*(c*A.card) ≤ s := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 8*c)
    rw [show 8*c*(2*(c*A.card)) = 16*c*c*A.card by ring]
    exact hcount X
  have hb : 2*(c*B.card) ≤ s := by
    have hs : B.card*(X+1) ≤ a := by
      have ht : (∑ _y ∈ B, (X+1)) ≤ ∑ y ∈ B, w y :=
        sum_le_sum fun _ hy => (mem_filter.mp hy).2
      rw [sum_const,smul_eq_mul] at ht
      exact ht.trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => Nat.zero_le _)).trans hsum)
    have hh := Nat.lt_succ_sqrt' a
    change a < (s+1)^2 at hh
    by_cases hz : s = 0
    · rw [hz] at hh
      have hb' := Nat.mul_le_mul_left B.card (by omega : 1 ≤ X+1)
      rw [mul_one] at hb'
      rw [show B.card = 0 by omega, mul_zero,mul_zero,hz]
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 4*s)
    calc
      4*s*(2*(c*B.card)) = B.card * X := by unfold X; ring
      _ ≤ B.card * (X+1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ a := hs
      _ ≤ 4*s*s := by nlinarith [show 1 ≤ s by omega]
  have hsplit : S.card ≤ A.card + B.card := by
    refine (card_le_card ?_).trans (card_union_le A B)
    intro x hx
    rw [mem_union]
    exact (le_or_gt (w x) X).imp (fun h => mem_filter.mpr ⟨hx,h⟩)
      (fun h => mem_filter.mpr ⟨hx,h⟩)
  have hm := Nat.mul_le_mul_left c hsplit
  rw [mul_add] at hm
  change c*S.card ≤ s
  omega

#print axioms dyadic_count
#print axioms low_high


namespace Layer.Ends
variable {L : Layer} (E : Ends L) {N a c : ℕ}

/-- The input from the arithmetic and p-adic arguments at precision c.
The small-exponent threshold can depend on c. The tag is the index of
the product of the two fifth-root centres. -/
structure ScaleData (N a c : ℕ) where
  k : ℕ → ℕ
  tag : ℕ → ℕ
  hp : 1 < L.p
  matching : E.separated N
  large : ∀ u ∈ L.G, u < L.p ^ k u
  budget : (∑ u ∈ L.G, k u) ≤ a
  colours : ∀ y ∈ kept (L := L) N, tag y < 5
  small : ∀ y ∈ kept (L := L) N,
    10*(16*c*c)*(E.exponent y+1) ≤ Nat.log L.p y
  gap : ∀ y ∈ kept (L := L) N, ∀ z ∈ kept (L := L) N,
    Nat.log L.p y ≤ 2*Nat.log L.p z → Nat.log L.p z ≤ 2*Nat.log L.p y →
    E.exponent y = E.exponent z → tag y = tag z → y = z

theorem log_sum (d : E.ScaleData N a c) (hc : 0 < c) :
    (∑ y ∈ kept (L := L) N, Nat.log L.p y) ≤ a := by
  refine le_trans ?_ ((E.endpoint_sum d.matching d.k).trans d.budget)
  refine sum_le_sum fun y hy => ?_
  obtain ⟨hl,hr,_,_,he⟩ := E.row y (mem_filter.mp hy).1
  have hs := d.small y hy
  have hh : E.exponent y + 1 ≤ Nat.log L.p y := by
    have := Nat.mul_le_mul_right (E.exponent y+1)
      (by positivity : 0 < 10*(16*c*c))
    omega
  have hy' : y ≠ 0 := by
    intro hzero
    rw [hzero,Nat.log_zero_right] at hh
    omega
  have hpow := (Nat.pow_le_pow_right (by have := d.hp; omega : 0 < L.p)
    (show E.exponent y ≤ Nat.log L.p y by omega)).trans (Nat.pow_log_le_self L.p hy')
  have hprod : y < E.left y * E.right y := by
    by_contra! hn
    have ht := Nat.mul_le_mul hpow hn
    rw [← mul_assoc, ← he] at ht
    nlinarith
  have hrp := Nat.mul_lt_mul_of_lt_of_lt (d.large _ hl) (d.large _ hr)
  rw [← pow_add] at hrp
  exact (Nat.log_lt_of_lt_pow hy' (hprod.trans hrp)).le

theorem pairs_sqrt (d : E.ScaleData N a c) (hc : 0 < c) :
    c*L.pairs.card ≤ Nat.sqrt a + c*N := by
  have hcount := dyadic_count _ _ _ _ (16*c*c) (by positivity) d.colours d.small d.gap
  have hmain := low_high _ _ hc (E.log_sum d hc) hcount
  have hv := Nat.mul_le_mul_left c (discard (L := L) N)
  rw [mul_add] at hv
  omega

#print axioms log_sum
#print axioms pairs_sqrt

end Layer.Ends
end
end UpwardOrder.Quintic
