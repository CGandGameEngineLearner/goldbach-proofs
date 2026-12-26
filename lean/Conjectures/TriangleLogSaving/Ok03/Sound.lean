import Mathlib
import Conjectures.TriangleLogSaving.Ok03.Base

/- SPDX-License-Identifier: Apache-2.0 -/

namespace Conjectures.TriangleLogSaving.Ok03.Sound

open Conjectures.TriangleLogSaving.Ok03.Base

set_option maxHeartbeats 8000000 in
lemma M19_prime : Nat.Prime M19 := by norm_num [M19]

set_option maxHeartbeats 8000000 in
def lane (x w t : Nat) : Nat := (x >>> (w * t)) % (2 ^ w)

set_option maxHeartbeats 8000000 in
def IsPacked (x w n : Nat) (f : Nat → Nat) : Prop :=
  x < 2 ^ (w * n) ∧ ∀ t < n, lane x w t = f t

set_option maxHeartbeats 8000000 in
lemma lane_lt (x w t : Nat) : lane x w t < 2 ^ w :=
  Nat.mod_lt _ (by positivity)

set_option maxHeartbeats 8000000 in
lemma isPacked_lt {x w n : Nat} {f : Nat → Nat} (h : IsPacked x w n f) {t : Nat} (ht : t < n) :
    f t < 2 ^ w := by
  rw [← h.2 t ht]; exact lane_lt x w t

set_option maxHeartbeats 8000000 in
lemma testBit_lane (x w t b : Nat) :
    Nat.testBit (lane x w t) b = (decide (b < w) && Nat.testBit x (w * t + b)) := by
  unfold lane
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

set_option maxHeartbeats 8000000 in
lemma isPacked_testBit {x w n : Nat} {f : Nat → Nat} (hw : 0 < w) (h : IsPacked x w n f) (idx : Nat) :
    Nat.testBit x idx = (decide (idx / w < n) && Nat.testBit (f (idx / w)) (idx % w)) := by
  by_cases hlt : idx / w < n
  · have h1 := testBit_lane x w (idx / w) (idx % w)
    rw [h.2 (idx / w) hlt, Nat.div_add_mod idx w] at h1
    have hmod : idx % w < w := Nat.mod_lt idx hw
    simp [hlt, hmod] at h1 ⊢
    exact h1.symm
  · have hge : w * n ≤ idx := by
      have : n ≤ idx / w := by omega
      calc w * n ≤ w * (idx / w) := Nat.mul_le_mul_left w this
        _ ≤ idx := Nat.mul_div_le idx w
    have hf : Nat.testBit x idx = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le h.1 (Nat.pow_le_pow_right (by omega) hge))
    simp [hlt, hf]

set_option maxHeartbeats 8000000 in
lemma lt_two_pow_of_testBit_eq_false {x m : Nat}
    (h : ∀ idx, m ≤ idx → Nat.testBit x idx = false) : x < 2 ^ m := by
  have heq : x = x % 2 ^ m := by
    apply Nat.eq_of_testBit_eq
    intro idx
    rw [Nat.testBit_mod_two_pow]
    by_cases hlt : idx < m
    · simp [hlt]
    · simp [hlt, h idx (by omega)]
  rw [heq]
  exact Nat.mod_lt x (by positivity)

set_option maxHeartbeats 8000000 in
lemma isPacked_of_testBit {x w n : Nat} {f : Nat → Nat} (hw : 0 < w)
    (hflt : ∀ t < n, f t < 2 ^ w)
    (htb : ∀ idx, Nat.testBit x idx = (decide (idx / w < n) && Nat.testBit (f (idx / w)) (idx % w))) :
    IsPacked x w n f := by
  constructor
  · apply lt_two_pow_of_testBit_eq_false
    intro idx hge
    rw [htb idx]
    have hdiv : n ≤ idx / w := (Nat.le_div_iff_mul_le hw).mpr (by rw [mul_comm]; exact hge)
    have hnot : ¬ (idx / w < n) := by omega
    simp [hnot]
  · intro t ht
    apply Nat.eq_of_testBit_eq
    intro b
    rw [testBit_lane, htb (w * t + b)]
    by_cases hb : b < w
    · have hd : (w * t + b) / w = t := by
        rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hb, add_zero]
      have hm : (w * t + b) % w = b := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
      simp [hb, hd, hm, ht]
    · have hfb : Nat.testBit (f t) b = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (hflt t ht) (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hb, hfb]

set_option maxHeartbeats 8000000 in
lemma isPacked_eq_sum {x w n : Nat} {f : Nat → Nat} (hw : 0 < w) (h : IsPacked x w n f) :
    x = ∑ t ∈ Finset.range n, f t * 2 ^ (w * t) := by
  induction n generalizing x with
  | zero =>
    have hx : x < 1 := by simpa using h.1
    simp; omega
  | succ n ih =>
    have hlow : IsPacked (x % 2 ^ (w * n)) w n f := by
      apply isPacked_of_testBit hw (fun t ht => isPacked_lt h (by omega))
      intro idx
      rw [Nat.testBit_mod_two_pow, isPacked_testBit hw h]
      by_cases h1 : idx < w * n
      · have hdn : idx / w < n := (Nat.div_lt_iff_lt_mul hw).mpr (by linarith)
        have hdn1 : idx / w < n + 1 := by omega
        simp [h1, hdn, hdn1]
      · have hdn : ¬ (idx / w < n) := by
          intro hc
          have := (Nat.div_lt_iff_lt_mul hw).mp hc
          linarith
        simp [h1, hdn]
    have hhi : x / 2 ^ (w * n) = f n := by
      have hl := h.2 n (by omega)
      unfold lane at hl
      rw [Nat.shiftRight_eq_div_pow] at hl
      have hdiv_lt : x / 2 ^ (w * n) < 2 ^ w := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
        have heq : w + w * n = w * (n + 1) := by ring
        rw [heq]; exact h.1
      rw [Nat.mod_eq_of_lt hdiv_lt] at hl
      exact hl
    rw [Finset.sum_range_succ, ← ih hlow, ← hhi]
    have := Nat.mod_add_div x (2 ^ (w * n))
    linarith

set_option maxHeartbeats 8000000 in
lemma sum_lt_pow {w n : Nat} {f : Nat → Nat} (hflt : ∀ t < n, f t < 2 ^ w) :
    (∑ t ∈ Finset.range n, f t * 2 ^ (w * t)) < 2 ^ (w * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih (fun t ht => hflt t (by omega))
    have hpow : 2 ^ (w * (n + 1)) = 2 ^ w * 2 ^ (w * n) := by
      rw [← pow_add]; congr 1; ring
    have h3 : f n * 2 ^ (w * n) + 2 ^ (w * n) ≤ 2 ^ w * 2 ^ (w * n) := by
      have : f n + 1 ≤ 2 ^ w := hflt n (by omega)
      calc f n * 2 ^ (w * n) + 2 ^ (w * n) = (f n + 1) * 2 ^ (w * n) := by ring
        _ ≤ 2 ^ w * 2 ^ (w * n) := Nat.mul_le_mul_right _ this
    rw [hpow]; omega

set_option maxHeartbeats 8000000 in
lemma isPacked_of_sum {w n : Nat} {f : Nat → Nat}
    (hflt : ∀ t < n, f t < 2 ^ w) :
    IsPacked (∑ t ∈ Finset.range n, f t * 2 ^ (w * t)) w n f := by
  constructor
  · exact sum_lt_pow hflt
  · intro t ht
    unfold lane
    rw [Nat.shiftRight_eq_div_pow]
    have hsplit : (∑ s ∈ Finset.range n, f s * 2 ^ (w * s)) =
        (∑ s ∈ Finset.range t, f s * 2 ^ (w * s)) +
        2 ^ (w * t) * (f t + ∑ s ∈ Finset.range (n - t - 1), f (t + 1 + s) * 2 ^ (w * (s + 1))) := by
      have hlen : n = t + 1 + (n - t - 1) := by omega
      conv_lhs => rw [hlen]
      rw [Finset.sum_range_add, Finset.sum_range_succ, mul_add, Finset.mul_sum]
      have hring : ∀ s, 2 ^ (w * t) * (f (t + 1 + s) * 2 ^ (w * (s + 1))) =
          f (t + 1 + s) * 2 ^ (w * (t + 1 + s)) := by
        intro s
        have : 2 ^ (w * (t + 1 + s)) = 2 ^ (w * t) * 2 ^ (w * (s + 1)) := by
          rw [← pow_add]; congr 1; ring
        rw [this]; ring
      simp only [hring]; ring
    rw [hsplit]
    have hlo_lt : (∑ s ∈ Finset.range t, f s * 2 ^ (w * s)) < 2 ^ (w * t) :=
      sum_lt_pow (fun s hs => hflt s (by omega))
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlo_lt, zero_add]
    have hhi_div : 2 ^ w ∣ ∑ s ∈ Finset.range (n - t - 1), f (t + 1 + s) * 2 ^ (w * (s + 1)) := by
      apply Finset.dvd_sum
      intro s _
      have hpow : 2 ^ (w * (s + 1)) = 2 ^ w * 2 ^ (w * s) := by
        rw [← pow_add]; congr 1; ring
      rw [hpow]
      exact ⟨f (t + 1 + s) * 2 ^ (w * s), by ring⟩
    rcases hhi_div with ⟨q, hq⟩
    rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hflt t ht)]

set_option maxHeartbeats 8000000 in
lemma isPacked_add {x y w n : Nat} {f g : Nat → Nat} (hw : 0 < w)
    (hx : IsPacked x w n f) (hy : IsPacked y w n g)
    (hsum : ∀ t < n, f t + g t < 2 ^ w) :
    IsPacked (x + y) w n (fun t => f t + g t) := by
  rw [isPacked_eq_sum hw hx, isPacked_eq_sum hw hy, ← Finset.sum_add_distrib]
  simp only [← add_mul]
  exact isPacked_of_sum hsum

set_option maxHeartbeats 8000000 in
lemma isPacked_sub {x y w n : Nat} {f g : Nat → Nat} (hw : 0 < w)
    (hx : IsPacked x w n f) (hy : IsPacked y w n g)
    (hle : ∀ t < n, g t ≤ f t) :
    IsPacked (x - y) w n (fun t => f t - g t) := by
  have hd_lt : ∀ t < n, f t - g t < 2 ^ w := fun t ht =>
    lt_of_le_of_lt (Nat.sub_le _ _) (isPacked_lt hx ht)
  let z := ∑ t ∈ Finset.range n, (f t - g t) * 2 ^ (w * t)
  have hz : IsPacked z w n (fun t => f t - g t) := isPacked_of_sum hd_lt
  have hadd : z + y = x := by
    rw [isPacked_eq_sum hw hy, isPacked_eq_sum hw hx]
    dsimp only [z]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    rw [← add_mul, Nat.sub_add_cancel (hle t (Finset.mem_range.mp ht))]
  have hsub : x - y = z := by omega
  rw [hsub]; exact hz

set_option maxHeartbeats 8000000 in
lemma isPacked_mul_scalar {x w n a : Nat} {f : Nat → Nat} (hw : 0 < w)
    (hx : IsPacked x w n f) (hb : ∀ t < n, a * f t < 2 ^ w) :
    IsPacked (a * x) w n (fun t => a * f t) := by
  rw [isPacked_eq_sum hw hx, Finset.mul_sum]
  simp only [← mul_assoc]
  exact isPacked_of_sum hb

set_option maxHeartbeats 8000000 in
lemma isPacked_kronMul {A B w n m : Nat} {f g : Nat → Nat} (hw : 0 < w) (hm : 0 < m)
    (hA : IsPacked A (w * m) n f) (hB : IsPacked B w m g)
    (hb : ∀ a < n, ∀ b < m, f a * g b < 2 ^ w) :
    IsPacked (A * B) w (n * m) (fun t => f (t / m) * g (t % m)) := by
  have hwm : 0 < w * m := Nat.mul_pos hw hm
  rw [isPacked_eq_sum hwm hA, isPacked_eq_sum hw hB, Finset.sum_mul_sum]
  have heq : (∑ a ∈ Finset.range n, ∑ b ∈ Finset.range m,
      (f a * 2 ^ (w * m * a)) * (g b * 2 ^ (w * b))) =
      ∑ t ∈ Finset.range (n * m), (f (t / m) * g (t % m)) * 2 ^ (w * t) := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ => p.1 * m + p.2) ?_ ?_ ?_ ?_
    · intro ⟨a, b⟩ hp
      simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
      calc a * m + b < a * m + m := Nat.add_lt_add_left hp.2 _
        _ = (a + 1) * m := by ring
        _ ≤ n * m := Nat.mul_le_mul_right m hp.1
    · intro ⟨a1, b1⟩ hp1 ⟨a2, b2⟩ hp2 h
      simp only [Finset.mem_product, Finset.mem_range] at hp1 hp2
      have hq : (a1 * m + b1) / m = (a2 * m + b2) / m := congrArg (· / m) h
      have hr : (a1 * m + b1) % m = (a2 * m + b2) % m := congrArg (· % m) h
      rw [Nat.mul_comm a1 m, Nat.mul_add_div hm, Nat.div_eq_of_lt hp1.2, add_zero,
          Nat.mul_comm a2 m, Nat.mul_add_div hm, Nat.div_eq_of_lt hp2.2, add_zero] at hq
      rw [Nat.mul_comm a1 m, Nat.mul_add_mod, Nat.mod_eq_of_lt hp1.2,
          Nat.mul_comm a2 m, Nat.mul_add_mod, Nat.mod_eq_of_lt hp2.2] at hr
      exact Prod.ext hq hr
    · intro t ht
      rw [Finset.mem_range] at ht
      refine ⟨(t / m, t % m), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_range]
        exact ⟨(Nat.div_lt_iff_lt_mul hm).mpr ht, Nat.mod_lt t hm⟩
      · rw [mul_comm]; exact Nat.div_add_mod t m
    · intro ⟨a, b⟩ hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      have hq : (a * m + b) / m = a := by
        rw [Nat.mul_comm a m, Nat.mul_add_div hm, Nat.div_eq_of_lt hp.2, add_zero]
      have hr : (a * m + b) % m = b := by
        rw [Nat.mul_comm a m, Nat.mul_add_mod, Nat.mod_eq_of_lt hp.2]
      rw [hq, hr]
      have hpow : 2 ^ (w * (a * m + b)) = 2 ^ (w * m * a) * 2 ^ (w * b) := by
        rw [← pow_add]; congr 1; ring
      rw [hpow]; ring
  rw [heq]
  apply isPacked_of_sum
  intro t ht
  exact hb (t / m) ((Nat.div_lt_iff_lt_mul hm).mpr ht) (t % m) (Nat.mod_lt t hm)

set_option maxHeartbeats 8000000 in
lemma isPacked_and {x y w n : Nat} {f g : Nat → Nat} (hw : 0 < w)
    (hx : IsPacked x w n f) (hy : IsPacked y w n g) :
    IsPacked (x &&& y) w n (fun t => f t &&& g t) := by
  apply isPacked_of_testBit hw
  · intro t ht
    exact lt_of_le_of_lt Nat.and_le_left (isPacked_lt hx ht)
  · intro idx
    rw [Nat.testBit_and, isPacked_testBit hw hx, isPacked_testBit hw hy, Nat.testBit_and]
    cases decide (idx / w < n) <;> simp

set_option maxHeartbeats 8000000 in
lemma isPacked_xor {x y w n : Nat} {f g : Nat → Nat} (hw : 0 < w)
    (hx : IsPacked x w n f) (hy : IsPacked y w n g) :
    IsPacked (x ^^^ y) w n (fun t => f t ^^^ g t) := by
  apply isPacked_of_testBit hw
  · intro t ht
    exact Nat.xor_lt_two_pow (isPacked_lt hx ht) (isPacked_lt hy ht)
  · intro idx
    rw [Nat.testBit_xor, isPacked_testBit hw hx, isPacked_testBit hw hy, Nat.testBit_xor]
    cases decide (idx / w < n) <;> simp

set_option maxHeartbeats 8000000 in
lemma isPacked_shr_and {x m w n s b : Nat} {f : Nat → Nat} (hw : 0 < w)
    (hsb : s + b ≤ w)
    (hx : IsPacked x w n f) (hm : IsPacked m w n (fun _ => 2 ^ b - 1)) :
    IsPacked ((x >>> s) &&& m) w n (fun t => (f t >>> s) &&& (2 ^ b - 1)) := by
  apply isPacked_of_testBit hw
  · intro t _
    have hlt : (f t >>> s) &&& (2 ^ b - 1) < 2 ^ b := by
      rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by positivity)
    exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
  · intro idx
    rw [Nat.testBit_and, Nat.testBit_shiftRight, isPacked_testBit hw hm,
        Nat.testBit_two_pow_sub_one, Nat.testBit_and, Nat.testBit_shiftRight,
        Nat.testBit_two_pow_sub_one]
    by_cases h1 : idx / w < n
    · by_cases h2 : idx % w < b
      · have hsum : s + idx % w < w := by omega
        have hd : (s + idx) / w = idx / w := by
          have : s + idx = w * (idx / w) + (s + idx % w) := by
            have := Nat.div_add_mod idx w; omega
          rw [this, Nat.mul_add_div hw, Nat.div_eq_of_lt hsum, add_zero]
        have hrem : (s + idx) % w = s + idx % w := by
          have : s + idx = w * (idx / w) + (s + idx % w) := by
            have := Nat.div_add_mod idx w; omega
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hsum]
        rw [isPacked_testBit hw hx, hd, hrem]
        simp [h1, h2]
      · simp [h1, h2]
    · simp [h1]

set_option maxHeartbeats 8000000 in
lemma sub_mul_div_self {a b c : Nat} (hb : 0 < b) (hle : b * c ≤ a) :
    (a - b * c) / b = a / b - c := by
  have h1 : a = (a - b * c) + b * c := (Nat.sub_add_cancel hle).symm
  have h2 : a / b = (a - b * c) / b + c := by
    conv_lhs => rw [h1, Nat.add_mul_div_left _ _ hb]
  exact Nat.eq_sub_of_add_eq h2.symm

set_option maxHeartbeats 8000000 in
lemma isPacked_rep2 (d val sh : Nat) (hsh : 0 < sh) (hval : val < 2 ^ sh) :
    IsPacked (rep2 d val sh) sh (2 ^ d) (fun _ => val) := by
  induction d with
  | zero =>
    apply isPacked_of_testBit hsh (fun _ _ => hval)
    intro idx
    by_cases h0 : idx < sh
    · have hd : idx / sh = 0 := Nat.div_eq_of_lt h0
      have hm : idx % sh = idx := Nat.mod_eq_of_lt h0
      simp [rep2, hd, hm]
    · have hd : ¬ (idx / sh < 1) := by
        have : 1 ≤ idx / sh := (Nat.le_div_iff_mul_le hsh).mpr (by omega)
        omega
      have hf : Nat.testBit val idx = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hval (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [rep2, hd, hf]
  | succ d ih =>
    apply isPacked_of_testBit hsh (fun _ _ => hval)
    intro idx
    rw [rep2, Nat.testBit_or, Nat.testBit_shiftLeft, isPacked_testBit hsh ih]
    set span := sh * 2 ^ d
    by_cases hlo : idx < span
    · have h1 : idx / sh < 2 ^ d := (Nat.div_lt_iff_lt_mul hsh).mpr (by rw [mul_comm]; exact hlo)
      have h2 : idx / sh < 2 ^ (d + 1) := lt_trans h1 (Nat.pow_lt_pow_right (by omega) (by omega))
      have hge : ¬ (span ≤ idx) := by omega
      simp [h1, h2, hge]
    · have hge : span ≤ idx := by omega
      have hnot1 : ¬ (idx / sh < 2 ^ d) := by
        intro hc
        have hlt := (Nat.div_lt_iff_lt_mul hsh).mp hc
        rw [mul_comm] at hlt
        exact hlo hlt
      rw [isPacked_testBit hsh ih]
      have hsub_div : (idx - span) / sh = idx / sh - 2 ^ d := sub_mul_div_self hsh hge
      have hsub_mod : (idx - span) % sh = idx % sh := by
        have h1 : idx = (idx - span) + sh * 2 ^ d := (Nat.sub_add_cancel hge).symm
        conv_rhs => rw [h1, Nat.add_mul_mod_self_left]
      have hiff : idx / sh - 2 ^ d < 2 ^ d ↔ idx / sh < 2 ^ (d + 1) := by
        have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
        omega
      simp [hge, hnot1, hsub_div, hsub_mod, hiff]

set_option maxHeartbeats 8000000 in
lemma isPacked_repN {val w m : Nat} {f : Nat → Nat} (hw : 0 < w) (hm : 0 < m)
    (hv : IsPacked val w m f) (n : Nat) :
    IsPacked (repN val (w * m) n) w (n * m) (fun t => f (t % m)) := by
  induction n with
  | zero =>
    constructor
    · simp [repN]
    · intro t ht; simp at ht
  | succ n ih =>
    apply isPacked_of_testBit hw (fun t _ => isPacked_lt hv (Nat.mod_lt t hm))
    intro idx
    rw [repN, Nat.testBit_or, Nat.testBit_shiftLeft, isPacked_testBit hw hv]
    by_cases h1 : idx < w * m
    · have hdm : idx / w < m := (Nat.div_lt_iff_lt_mul hw).mpr (by rw [mul_comm]; exact h1)
      have hdn : idx / w < (n + 1) * m := by
        calc idx / w < m := hdm
          _ = 1 * m := by ring
          _ ≤ (n + 1) * m := Nat.mul_le_mul_right m (by omega)
      have hge : ¬ (w * m ≤ idx) := by omega
      simp [hdm, hdn, hge, Nat.mod_eq_of_lt hdm]
    · have hge : w * m ≤ idx := by omega
      have hnotm : ¬ (idx / w < m) := by
        intro hc
        have hlt := (Nat.div_lt_iff_lt_mul hw).mp hc
        rw [mul_comm] at hlt
        exact h1 hlt
      rw [isPacked_testBit hw ih]
      have hsd : (idx - w * m) / w = idx / w - m := sub_mul_div_self hw hge
      have hsm : (idx - w * m) % w = idx % w := by
        have h2 : idx = (idx - w * m) + w * m := (Nat.sub_add_cancel hge).symm
        conv_rhs => rw [h2, Nat.add_mul_mod_self_left]
      have hiff : idx / w - m < n * m ↔ idx / w < (n + 1) * m := by
        have : (n + 1) * m = n * m + m := by ring
        omega
      have hmodm : (idx / w - m) % m = idx / w % m := by
        have h2 : idx / w = (idx / w - m) + m := by omega
        conv_rhs => rw [h2, Nat.add_mod_right]
      simp [hge, hnotm, hsd, hsm, hiff, hmodm]

-- Numeric Mersenne M19 folding lemmas
set_option maxHeartbeats 8000000 in
lemma two_pow_19_mod : 2 ^ 19 % M19 = 1 := by decide

set_option maxHeartbeats 8000000 in
lemma mod_M19_split (x : Nat) : (x % 2 ^ 19 + x / 2 ^ 19) % M19 = x % M19 := by
  have hx : x = x % 2 ^ 19 + 2 ^ 19 * (x / 2 ^ 19) := (Nat.mod_add_div x (2 ^ 19)).symm
  conv_rhs => rw [hx, Nat.add_mod, Nat.mul_mod, two_pow_19_mod, one_mul, Nat.mod_mod, ← Nat.add_mod]

set_option maxHeartbeats 8000000 in
lemma foldSmall_val {v : Nat} (hv : v < 2 ^ 30) :
    let v1 := (v &&& M19) + ((v >>> 19) &&& M19)
    let v2 := (v1 &&& M19) + ((v1 >>> 19) &&& M19)
    v2 ≤ M19 ∧ v2 % M19 = v % M19 := by
  have hM : M19 = 2 ^ 19 - 1 := rfl
  have hand : ∀ y, y &&& M19 = y % 2 ^ 19 := fun y => by
    rw [hM, Nat.and_two_pow_sub_one_eq_mod]
  simp only [hand, Nat.shiftRight_eq_div_pow]
  have hq : v / 2 ^ 19 < 2 ^ 19 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; exact lt_trans hv (by decide)
  rw [Nat.mod_eq_of_lt hq]
  set v1 := v % 2 ^ 19 + v / 2 ^ 19
  have hv1_lt : v1 < 2 ^ 19 + 2 ^ 11 := by
    have h1 : v % 2 ^ 19 < 2 ^ 19 := Nat.mod_lt v (by positivity)
    have h2 : v / 2 ^ 19 < 2 ^ 11 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; exact lt_of_lt_of_le hv (by decide)
    omega
  have hq1 : v1 / 2 ^ 19 < 2 ^ 19 := by omega
  rw [Nat.mod_eq_of_lt hq1]
  constructor
  · by_cases h0 : v1 / 2 ^ 19 = 0
    · have : v1 % 2 ^ 19 < 2 ^ 19 := Nat.mod_lt v1 (by positivity)
      unfold M19; omega
    · have h1 : v1 / 2 ^ 19 = 1 := by omega
      have : v1 % 2 ^ 19 < 2 ^ 11 := by
        have := Nat.mod_add_div v1 (2 ^ 19); omega
      unfold M19; omega
  · rw [mod_M19_split v1, mod_M19_split v]

set_option maxHeartbeats 8000000 in
lemma fold2D_val {v : Nat} (hv : v < 2 ^ 39) :
    let v1 := (v &&& M19) + ((v >>> 19) &&& M19) + ((v >>> 38) &&& 3)
    let v2 := (v1 &&& M19) + ((v1 >>> 19) &&& 3)
    let v3 := (v2 &&& M19) + ((v2 >>> 19) &&& 3)
    v3 ≤ M19 ∧ v3 % M19 = v % M19 := by
  have hM : M19 = 2 ^ 19 - 1 := rfl
  have hand19 : ∀ y, y &&& M19 = y % 2 ^ 19 := fun y => by
    rw [hM, Nat.and_two_pow_sub_one_eq_mod]
  have hand3 : ∀ y, y &&& 3 = y % 4 := fun y => by
    have : (3 : Nat) = 2 ^ 2 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
  simp only [hand19, hand3, Nat.shiftRight_eq_div_pow]
  have hq38 : v / 2 ^ 38 < 4 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; exact lt_trans hv (by decide)
  rw [Nat.mod_eq_of_lt hq38]
  set v1 := v % 2 ^ 19 + (v / 2 ^ 19) % 2 ^ 19 + v / 2 ^ 38
  have hv1_mod : v1 % M19 = v % M19 := by
    have h1 := mod_M19_split v
    have h2 := mod_M19_split (v / 2 ^ 19)
    have h3 : (v / 2 ^ 19) / 2 ^ 19 = v / 2 ^ 38 := by
      rw [Nat.div_div_eq_div_mul]; congr 1
    rw [h3] at h2
    rw [← h1]
    have : v1 = v % 2 ^ 19 + ((v / 2 ^ 19) % 2 ^ 19 + v / 2 ^ 38) := by omega
    rw [this, Nat.add_mod, h2, ← Nat.add_mod]
  have hv1_le : v1 ≤ 2 ^ 20 - 1 := by
    have ha : v % 2 ^ 19 ≤ 2 ^ 19 - 1 := by have := Nat.mod_lt v (by positivity : 0 < 2 ^ 19); omega
    have hb : (v / 2 ^ 19) % 2 ^ 19 ≤ 2 ^ 19 - 1 := by have := Nat.mod_lt (v / 2 ^ 19) (by positivity : 0 < 2 ^ 19); omega
    have hc : v / 2 ^ 38 ≤ 1 := by
      have : v < 2 * 2 ^ 38 := lt_of_lt_of_le hv (by decide)
      omega
    omega
  have hq1 : v1 / 2 ^ 19 < 4 := by omega
  rw [Nat.mod_eq_of_lt hq1]
  set v2 := v1 % 2 ^ 19 + v1 / 2 ^ 19
  have hv2_le : v2 ≤ 2 ^ 19 := by
    have ha : v1 % 2 ^ 19 ≤ 2 ^ 19 - 1 := by have := Nat.mod_lt v1 (by positivity : 0 < 2 ^ 19); omega
    have hb : v1 / 2 ^ 19 ≤ 1 := by omega
    omega
  have hq2 : v2 / 2 ^ 19 < 4 := by omega
  rw [Nat.mod_eq_of_lt hq2]
  constructor
  · by_cases hlt : v2 < 2 ^ 19
    · have : v2 / 2 ^ 19 = 0 := Nat.div_eq_of_lt hlt
      have : v2 % 2 ^ 19 = v2 := Nat.mod_eq_of_lt hlt
      unfold M19; omega
    · have hv2eq : v2 = 2 ^ 19 := by omega
      rw [hv2eq]; decide
  · rw [mod_M19_split v2, mod_M19_split v1, hv1_mod]

set_option maxHeartbeats 8000000 in
lemma checkMulti3D_val {v : Nat} (hv : v < 3 * 2 ^ 38) :
    let v1 := (v &&& M19) + ((v >>> 19) &&& M19) + ((v >>> 38) &&& 3)
    let v2 := (v1 &&& M19) + ((v1 >>> 19) &&& 3)
    v2 ≤ 2 ^ 19 ∧ v2 % M19 = v % M19 ∧
    (Nat.testBit (v2 + M19) 19 = true →
     Nat.testBit ((v2 ^^^ M19) + M19) 19 = true →
     v % M19 ≠ 0) := by
  have hM : M19 = 2 ^ 19 - 1 := rfl
  have hand19 : ∀ y, y &&& M19 = y % 2 ^ 19 := fun y => by
    rw [hM, Nat.and_two_pow_sub_one_eq_mod]
  have hand3 : ∀ y, y &&& 3 = y % 4 := fun y => by
    have : (3 : Nat) = 2 ^ 2 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
  simp only [hand19, hand3, Nat.shiftRight_eq_div_pow]
  have hq38 : v / 2 ^ 38 < 4 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; exact lt_trans hv (by decide)
  rw [Nat.mod_eq_of_lt hq38]
  set v1 := v % 2 ^ 19 + (v / 2 ^ 19) % 2 ^ 19 + v / 2 ^ 38
  have hv1_mod : v1 % M19 = v % M19 := by
    have h1 := mod_M19_split v
    have h2 := mod_M19_split (v / 2 ^ 19)
    have h3 : (v / 2 ^ 19) / 2 ^ 19 = v / 2 ^ 38 := by
      rw [Nat.div_div_eq_div_mul]; congr 1
    rw [h3] at h2
    rw [← h1]
    have : v1 = v % 2 ^ 19 + ((v / 2 ^ 19) % 2 ^ 19 + v / 2 ^ 38) := by omega
    rw [this, Nat.add_mod, h2, ← Nat.add_mod]
  have hv1_le : v1 ≤ 2 ^ 20 := by
    have ha : v % 2 ^ 19 ≤ 2 ^ 19 - 1 := by have := Nat.mod_lt v (by positivity : 0 < 2 ^ 19); omega
    have hb : (v / 2 ^ 19) % 2 ^ 19 ≤ 2 ^ 19 - 1 := by have := Nat.mod_lt (v / 2 ^ 19) (by positivity : 0 < 2 ^ 19); omega
    have hc : v / 2 ^ 38 ≤ 2 := by omega
    omega
  have hq1 : v1 / 2 ^ 19 < 4 := by omega
  rw [Nat.mod_eq_of_lt hq1]
  have hv2_le : v1 % 2 ^ 19 + v1 / 2 ^ 19 ≤ 2 ^ 19 := by
    by_cases htop : v1 = 2 ^ 20
    · rw [htop]; decide
    · have ha : v1 % 2 ^ 19 ≤ 2 ^ 19 - 1 := by have := Nat.mod_lt v1 (by positivity : 0 < 2 ^ 19); omega
      have hb : v1 / 2 ^ 19 ≤ 1 := by omega
      omega
  have hv2_mod : (v1 % 2 ^ 19 + v1 / 2 ^ 19) % M19 = v % M19 := by
    rw [mod_M19_split v1, hv1_mod]
  refine ⟨hv2_le, hv2_mod, ?_⟩
  intro hnz0 hnzM h0
  rw [← hv2_mod] at h0
  have hcases : (v1 % 2 ^ 19 + v1 / 2 ^ 19) = 0 ∨ (v1 % 2 ^ 19 + v1 / 2 ^ 19) = M19 := by
    unfold M19 at h0 ⊢; omega
  rcases hcases with heq | heq
  · rw [heq] at hnz0; simp [M19] at hnz0; exact absurd hnz0 (by decide)
  · rw [heq] at hnzM; simp [M19] at hnzM; exact absurd hnzM (by decide)

-- Bound on matrix entries in Base.lean (all <= 201 and disjoint pos/neg!)
set_option maxHeartbeats 8000000 in
private def checkMatEntries : Bool :=
  (List.range 5).all (fun r =>
    (List.range 176).all (fun c =>
      decide (hoPos r c ≤ 201) && decide (hoNeg r c ≤ 201) && (hoPos r c == 0 || hoNeg r c == 0) &&
      decide (haPos r c ≤ 201) && decide (haNeg r c ≤ 201) && (haPos r c == 0 || haNeg r c == 0)))

set_option maxHeartbeats 8000000 in
private lemma matEntries_ok : checkMatEntries = true := by decide

set_option maxHeartbeats 8000000 in
lemma matEntries_spec (isAlt : Bool) (r c : Nat) (hr : r < 5) (hc : c < 176) :
    let fp := if isAlt then haPos else hoPos
    let fn := if isAlt then haNeg else hoNeg
    fp r c ≤ 201 ∧ fn r c ≤ 201 ∧ (fp r c = 0 ∨ fn r c = 0) := by
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp matEntries_ok r (List.mem_range.mpr hr))
    c (List.mem_range.mpr hc)
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
  cases isAlt
  · exact ⟨h1.1.1.1.1.1, h1.1.1.1.1.2, h1.1.1.1.2⟩
  · exact ⟨h1.1.1.2, h1.1.2, h1.2⟩

set_option maxHeartbeats 8000000 in
lemma colVal_cast (isAlt : Bool) (r c : Nat) (hr : r < 5) (hc : c < 176) :
    let fp := if isAlt then haPos else hoPos
    let fn := if isAlt then haNeg else hoNeg
    (colVal isAlt r c : ZMod M19) = (fp r c : ZMod M19) - (fn r c : ZMod M19) := by
  cases isAlt
  · obtain ⟨hpl, hnl, hdisj⟩ := matEntries_spec false r c hr hc
    simp only [Bool.false_eq_true, ↓reduceIte] at hpl hnl hdisj
    unfold colVal
    dsimp only
    rcases hdisj with hp0 | hn0
    · by_cases hn : hoNeg r c = 0
      · simp [hp0, hn]
      · have hlt : hoNeg r c ≤ M19 := by unfold M19; omega
        simp only [Bool.false_eq_true, beq_iff_eq, hn, ↓reduceIte, hp0, Nat.cast_zero, zero_sub]
        rw [Nat.cast_sub hlt, ZMod.natCast_self, zero_sub]
    · simp [hn0]
  · obtain ⟨hpl, hnl, hdisj⟩ := matEntries_spec true r c hr hc
    simp only [↓reduceIte] at hpl hnl hdisj
    unfold colVal
    dsimp only
    rcases hdisj with hp0 | hn0
    · by_cases hn : haNeg r c = 0
      · simp [hp0, hn]
      · have hlt : haNeg r c ≤ M19 := by unfold M19; omega
        simp only [beq_iff_eq, hn, ↓reduceIte, hp0, Nat.cast_zero, zero_sub]
        rw [Nat.cast_sub hlt, ZMod.natCast_self, zero_sub]
    · simp [hn0]

-- Pack block 16 soundness
set_option maxHeartbeats 8000000 in
lemma packBlock16_go_spec (f : Nat → Nat) (b stride : Nat) (hs : 0 < stride)
    (hf : ∀ d < 16, f (16 * b + d) < 2 ^ stride) :
    ∀ k acc, k ≤ 16 → IsPacked acc stride (16 - k) (fun t => f (16 * b + k + t)) →
      IsPacked (packBlock16.go f b stride k acc) stride 16 (fun t => f (16 * b + t)) := by
  intro k
  induction k with
  | zero =>
    intro acc _ hacc
    simpa [packBlock16.go] using hacc
  | succ k ih =>
    intro acc hk hacc
    rw [packBlock16.go]
    apply ih _ (by omega)
    have hstep : IsPacked ((acc <<< stride) ||| f (16 * b + k)) stride (16 - k)
        (fun t => f (16 * b + k + t)) := by
      apply isPacked_of_testBit hs (fun t ht => by
        have : k + t < 16 := by omega
        simpa [Nat.add_assoc] using hf (k + t) this)
      intro idx
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases h0 : idx < stride
      · have hge : ¬ (stride ≤ idx) := by omega
        have hd : idx / stride = 0 := Nat.div_eq_of_lt h0
        have hm : idx % stride = idx := Nat.mod_eq_of_lt h0
        have hlt : 0 < 16 - k := by omega
        simp [hge, hd, hm, hlt]
      · have hge : stride ≤ idx := by omega
        have hfb : Nat.testBit (f (16 * b + k)) idx = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (hf k (by omega)) (Nat.pow_le_pow_right (by omega) hge))
        rw [isPacked_testBit hs hacc]
        have hsd : (idx - stride) / stride = idx / stride - 1 := by
          have := sub_mul_div_self hs (c := 1) (by simpa using hge)
          simpa using this
        have hsm : (idx - stride) % stride = idx % stride := by
          have h1 : idx = (idx - stride) + stride * 1 := by omega
          conv_rhs => rw [h1, Nat.add_mul_mod_self_left]
        have hpos : 1 ≤ idx / stride := (Nat.le_div_iff_mul_le hs).mpr (by omega)
        have hiff : idx / stride - 1 < 15 - k ↔ idx / stride < 16 - k := by omega
        have hidx : 16 * b + (k + 1) + (idx / stride - 1) = 16 * b + k + idx / stride := by omega
        simp [hge, hfb, hsd, hsm, hiff, hidx]
    exact hstep

set_option maxHeartbeats 8000000 in
lemma packBlock16_spec (f : Nat → Nat) (b stride : Nat) (hs : 0 < stride)
    (hf : ∀ d < 16, f (16 * b + d) < 2 ^ stride) :
    IsPacked (packBlock16 f b stride) stride 16 (fun d => f (16 * b + d)) := by
  unfold packBlock16
  apply packBlock16_go_spec f b stride hs hf 16 0 (le_refl 16)
  constructor <;> simp

-- LinCombBlock soundness
set_option maxHeartbeats 8000000 in
def dot5Z (isAlt : Bool) (u : Vec5) (c : Nat) : ZMod M19 :=
  (u.x0 : ZMod M19) * (colVal isAlt 0 c : ZMod M19) +
  (u.x1 : ZMod M19) * (colVal isAlt 1 c : ZMod M19) +
  (u.x2 : ZMod M19) * (colVal isAlt 2 c : ZMod M19) +
  (u.x3 : ZMod M19) * (colVal isAlt 3 c : ZMod M19) +
  (u.x4 : ZMod M19) * (colVal isAlt 4 c : ZMod M19)

set_option maxHeartbeats 8000000 in
lemma linCombBlock_spec (isAlt : Bool) (u : Vec5) (b stride : Nat)
    (hb : b < 11) (hs : 40 ≤ stride)
    (hu0 : u.x0 < M19) (hu1 : u.x1 < M19) (hu2 : u.x2 < M19) (hu3 : u.x3 < M19) (hu4 : u.x4 < M19) :
    ∃ g : Nat → Nat,
      IsPacked (linCombBlock u (mkRowBlocks isAlt b stride) (rep2 4 M19 stride)) stride 16 g ∧
      ∀ d < 16, g d ≤ M19 ∧ (g d : ZMod M19) = dot5Z isAlt u (16 * b + d) := by
  have hs0 : 0 < stride := by omega
  have h2pow : 2 ^ 30 ≤ 2 ^ stride := Nat.pow_le_pow_right (by omega) (by omega)
  have h201lt : ∀ r < 5, ∀ d < 16,
      (if isAlt then haPos else hoPos) r (16 * b + d) < 2 ^ stride ∧
      (if isAlt then haNeg else hoNeg) r (16 * b + d) < 2 ^ stride := by
    intro r hr d hd
    obtain ⟨hp, hn, _⟩ := matEntries_spec isAlt r (16 * b + d) hr (by omega)
    constructor <;> exact lt_of_lt_of_le (lt_of_le_of_lt (by assumption) (by decide : 201 < 2 ^ 30)) h2pow
  let fp := if isAlt then haPos else hoPos
  let fn := if isAlt then haNeg else hoNeg
  have hterm : ∀ r < 5, ∀ a < M19,
      IsPacked (a * packBlock16 (fp r) b stride + (M19 - a) * packBlock16 (fn r) b stride) stride 16
        (fun d => a * fp r (16 * b + d) + (M19 - a) * fn r (16 * b + d)) := by
    intro r hr a ha
    have hp := packBlock16_spec (fp r) b stride hs0 (fun d hd => (h201lt r hr d hd).1)
    have hn := packBlock16_spec (fn r) b stride hs0 (fun d hd => (h201lt r hr d hd).2)
    have hbp : ∀ d < 16, a * fp r (16 * b + d) < 2 ^ stride := fun d hd => by
      obtain ⟨h1, _, _⟩ := matEntries_spec isAlt r (16 * b + d) hr (by omega)
      have hlt : a * fp r (16 * b + d) < 2 ^ 30 := by
        calc a * fp r (16 * b + d) ≤ M19 * 201 := Nat.mul_le_mul (le_of_lt ha) h1
          _ < 2 ^ 30 := by decide
      exact lt_of_lt_of_le hlt h2pow
    have hbn : ∀ d < 16, (M19 - a) * fn r (16 * b + d) < 2 ^ stride := fun d hd => by
      obtain ⟨_, h2, _⟩ := matEntries_spec isAlt r (16 * b + d) hr (by omega)
      have hlt : (M19 - a) * fn r (16 * b + d) < 2 ^ 30 := by
        calc (M19 - a) * fn r (16 * b + d) ≤ M19 * 201 := Nat.mul_le_mul (Nat.sub_le _ _) h2
          _ < 2 ^ 30 := by decide
      exact lt_of_lt_of_le hlt h2pow
    apply isPacked_add hs0 (isPacked_mul_scalar hs0 hp hbp) (isPacked_mul_scalar hs0 hn hbn)
    intro d hd
    obtain ⟨h1, h2, _⟩ := matEntries_spec isAlt r (16 * b + d) hr (by omega)
    have hlt : a * fp r (16 * b + d) + (M19 - a) * fn r (16 * b + d) < 2 ^ 30 := by
      calc a * fp r (16 * b + d) + (M19 - a) * fn r (16 * b + d)
          ≤ a * 201 + (M19 - a) * 201 := Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
        _ = M19 * 201 := by rw [← add_mul, Nat.add_sub_of_le (le_of_lt ha)]
        _ < 2 ^ 30 := by decide
    exact lt_of_lt_of_le hlt h2pow
  -- Combine all 5 terms
  let fR (r a d : Nat) := a * fp r (16 * b + d) + (M19 - a) * fn r (16 * b + d)
  have hfR_le : ∀ r < 5, ∀ a < M19, ∀ d < 16, fR r a d ≤ M19 * 201 := by
    intro r hr a ha d hd
    obtain ⟨h1, h2, _⟩ := matEntries_spec isAlt r (16 * b + d) hr (by omega)
    calc fR r a d ≤ a * 201 + (M19 - a) * 201 := Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
      _ = M19 * 201 := by rw [← add_mul, Nat.add_sub_of_le (le_of_lt ha)]
  let fS (d : Nat) := fR 0 u.x0 d + fR 1 u.x1 d + fR 2 u.x2 d + fR 3 u.x3 d + fR 4 u.x4 d
  have hfS_lt30 : ∀ d < 16, fS d < 2 ^ 30 := by
    intro d hd
    have h0 := hfR_le 0 (by omega) u.x0 hu0 d hd
    have h1 := hfR_le 1 (by omega) u.x1 hu1 d hd
    have h2 := hfR_le 2 (by omega) u.x2 hu2 d hd
    have h3 := hfR_le 3 (by omega) u.x3 hu3 d hd
    have h4 := hfR_le 4 (by omega) u.x4 hu4 d hd
    unfold fS M19 at *; omega
  have hP0 := hterm 0 (by omega) u.x0 hu0
  have hP1 := hterm 1 (by omega) u.x1 hu1
  have hP2 := hterm 2 (by omega) u.x2 hu2
  have hP3 := hterm 3 (by omega) u.x3 hu3
  have hP4 := hterm 4 (by omega) u.x4 hu4
  have hP01 := isPacked_add hs0 hP0 hP1 (fun d hd => lt_of_lt_of_le (by have := hfS_lt30 d hd; unfold fS fR at this; omega) h2pow)
  have hP012 := isPacked_add hs0 hP01 hP2 (fun d hd => lt_of_lt_of_le (by have := hfS_lt30 d hd; unfold fS fR at this; omega) h2pow)
  have hP0123 := isPacked_add hs0 hP012 hP3 (fun d hd => lt_of_lt_of_le (by have := hfS_lt30 d hd; unfold fS fR at this; omega) h2pow)
  have hPAll : IsPacked (u.x0 * (mkRowBlocks isAlt b stride).p0 + (M19 - u.x0) * (mkRowBlocks isAlt b stride).n0 +
      u.x1 * (mkRowBlocks isAlt b stride).p1 + (M19 - u.x1) * (mkRowBlocks isAlt b stride).n1 +
      u.x2 * (mkRowBlocks isAlt b stride).p2 + (M19 - u.x2) * (mkRowBlocks isAlt b stride).n2 +
      u.x3 * (mkRowBlocks isAlt b stride).p3 + (M19 - u.x3) * (mkRowBlocks isAlt b stride).n3 +
      u.x4 * (mkRowBlocks isAlt b stride).p4 + (M19 - u.x4) * (mkRowBlocks isAlt b stride).n4) stride 16 fS := by
    have hP01234 := isPacked_add hs0 hP0123 hP4 (fun d hd => lt_of_lt_of_le (hfS_lt30 d hd) h2pow)
    convert hP01234 using 1
    simp only [mkRowBlocks]; ring
  -- Now apply foldSmall!
  have hmask : IsPacked (rep2 4 M19 stride) stride 16 (fun _ => 2 ^ 19 - 1) := by
    have hltM : M19 < 2 ^ stride := lt_of_lt_of_le (by decide : M19 < 2 ^ 30) h2pow
    simpa [M19] using isPacked_rep2 4 M19 stride hs0 hltM
  have h1a := isPacked_and hs0 hPAll hmask
  have h1b := isPacked_shr_and hs0 (s := 19) (b := 19) (by omega) hPAll hmask
  let g1 (d : Nat) := (fS d &&& M19) + ((fS d >>> 19) &&& M19)
  have hg1_lt : ∀ d < 16, g1 d < 2 ^ stride := fun d hd => by
    have hlt := hfS_lt30 d hd
    have ha : fS d &&& M19 ≤ M19 := Nat.and_le_right
    have hb : (fS d >>> 19) &&& M19 ≤ M19 := Nat.and_le_right
    have h2 : M19 + M19 < 2 ^ 30 := by decide
    exact lt_of_lt_of_le (by unfold g1; omega) h2pow
  have hG1 := isPacked_add hs0 h1a h1b (by simpa [M19, g1] using hg1_lt)
  have h2a := isPacked_and hs0 hG1 hmask
  have h2b := isPacked_shr_and hs0 (s := 19) (b := 19) (by omega) hG1 hmask
  let g2 (d : Nat) := (g1 d &&& M19) + ((g1 d >>> 19) &&& M19)
  have hg2_spec : ∀ d < 16, g2 d ≤ M19 ∧ g2 d % M19 = fS d % M19 := fun d hd =>
    foldSmall_val (hfS_lt30 d hd)
  have hG2 := isPacked_add hs0 h2a h2b (fun d hd => by
    have hle := (hg2_spec d hd).1
    have hltM : M19 < 2 ^ 30 := by decide
    simpa [M19, g2, g1] using lt_of_le_of_lt hle (lt_of_lt_of_le hltM h2pow))
  refine ⟨g2, ?_, ?_⟩
  · unfold linCombBlock foldSmall
    simpa [M19, g2, g1] using hG2
  · intro d hd
    refine ⟨(hg2_spec d hd).1, ?_⟩
    have hmod := (hg2_spec d hd).2
    have hcast_mod : ∀ n : Nat, ((n % M19 : Nat) : ZMod M19) = (n : ZMod M19) := fun n => by
      rw [ZMod.natCast_mod]
    rw [← hcast_mod (g2 d), hmod, hcast_mod (fS d)]
    have hfR_z : ∀ r < 5, ∀ a < M19,
        (fR r a d : ZMod M19) = (a : ZMod M19) * (colVal isAlt r (16 * b + d) : ZMod M19) := by
      intro r hr a ha
      rw [colVal_cast isAlt r (16 * b + d) hr (by omega)]
      dsimp only [fR]
      push_cast
      rw [Nat.cast_sub (le_of_lt ha), ZMod.natCast_self]
      ring
    unfold fS dot5Z
    push_cast
    rw [hfR_z 0 (by omega) u.x0 hu0, hfR_z 1 (by omega) u.x1 hu1,
        hfR_z 2 (by omega) u.x2 hu2, hfR_z 3 (by omega) u.x3 hu3,
        hfR_z 4 (by omega) u.x4 hu4]

-- Fold2DC soundness
set_option maxHeartbeats 8000000 in
lemma fold2DC_spec {pA pB qC qD : Nat} {fA fB gC gD : Nat → Nat}
    (hpA : IsPacked pA 640 16 fA) (hpB : IsPacked pB 640 16 fB)
    (hqC : IsPacked qC 40 16 gC) (hqD : IsPacked qD 40 16 gD)
    (hfA : ∀ t < 16, fA t ≤ M19) (hfB : ∀ t < 16, fB t ≤ M19)
    (hgC : ∀ t < 16, gC t ≤ M19) (hgD : ∀ t < 16, gD t ≤ M19) :
    ∃ h : Nat → Nat,
      IsPacked (fold2DC mkShapeCache (pA * qC + mkShapeCache.b2D - pB * qD)) 40 256 h ∧
      ∀ dl < 16, ∀ dm < 16,
        h (16 * dl + dm) ≤ M19 ∧
        (h (16 * dl + dm) : ZMod M19) =
          (fA dl : ZMod M19) * (gC dm : ZMod M19) - (fB dl : ZMod M19) * (gD dm : ZMod M19) := by
  have h40 : (0 : Nat) < 40 := by omega
  have h16 : (0 : Nat) < 16 := by omega
  have hM2 : M19 * M19 < 2 ^ 38 := by decide
  have hAC := isPacked_kronMul h40 h16 (by simpa using hpA) hqC (fun a ha b hb => by
    calc fA a * gC b ≤ M19 * M19 := Nat.mul_le_mul (hfA a ha) (hgC b hb)
      _ < 2 ^ 40 := by decide)
  have hBD := isPacked_kronMul h40 h16 (by simpa using hpB) hqD (fun a ha b hb => by
    calc fB a * gD b ≤ M19 * M19 := Nat.mul_le_mul (hfB a ha) (hgD b hb)
      _ < 2 ^ 40 := by decide)
  have hbias : IsPacked mkShapeCache.b2D 40 256 (fun _ => M19 * M19) := by
    simpa [mkShapeCache, bias2D] using isPacked_rep2 8 (M19 * M19) 40 h40 (by decide)
  have hadd := isPacked_add h40 hAC hbias (fun t ht => by
    have ha : t / 16 < 16 := by omega
    have hb : t % 16 < 16 := by omega
    calc fA (t / 16) * gC (t % 16) + M19 * M19
        ≤ M19 * M19 + M19 * M19 := Nat.add_le_add_right (Nat.mul_le_mul (hfA _ ha) (hgC _ hb)) _
      _ < 2 ^ 40 := by decide)
  have hraw := isPacked_sub h40 hadd hBD (fun t ht => by
    have ha : t / 16 < 16 := by omega
    have hb : t % 16 < 16 := by omega
    have hle : fB (t / 16) * gD (t % 16) ≤ M19 * M19 := Nat.mul_le_mul (hfB _ ha) (hgD _ hb)
    omega)
  let rawF (t : Nat) := fA (t / 16) * gC (t % 16) + M19 * M19 - fB (t / 16) * gD (t % 16)
  have hraw_lt39 : ∀ t < 256, rawF t < 2 ^ 39 := fun t ht => by
    have ha : t / 16 < 16 := by omega
    have hb : t % 16 < 16 := by omega
    have h1 : fA (t / 16) * gC (t % 16) ≤ M19 * M19 := Nat.mul_le_mul (hfA _ ha) (hgC _ hb)
    have h2 : M19 * M19 + M19 * M19 < 2 ^ 39 := by decide
    unfold rawF; omega
  have hm19 : IsPacked mkShapeCache.m19_8 40 256 (fun _ => 2 ^ 19 - 1) := by
    simpa [mkShapeCache, mask19_8, M19] using isPacked_rep2 8 M19 40 h40 (by decide)
  have hm3 : IsPacked mkShapeCache.m3_8 40 256 (fun _ => 2 ^ 2 - 1) := by
    simpa [mkShapeCache, mask3_8] using isPacked_rep2 8 3 40 h40 (by decide)
  have hx1a := isPacked_and h40 hraw hm19
  have hx1b := isPacked_shr_and h40 (s := 19) (b := 19) (by omega) hraw hm19
  have hx1c := isPacked_shr_and h40 (s := 38) (b := 2) (by omega) hraw hm3
  have hx1ab := isPacked_add h40 hx1a hx1b (fun _ _ =>
    lt_of_le_of_lt (Nat.add_le_add Nat.and_le_right Nat.and_le_right) (by decide))
  have hx1 := isPacked_add h40 hx1ab hx1c (fun _ _ =>
    lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add Nat.and_le_right Nat.and_le_right) Nat.and_le_right) (by decide))
  have hx2a := isPacked_and h40 hx1 hm19
  have hx2b := isPacked_shr_and h40 (s := 19) (b := 2) (by omega) hx1 hm3
  have hx2 := isPacked_add h40 hx2a hx2b (fun _ _ =>
    lt_of_le_of_lt (Nat.add_le_add Nat.and_le_right Nat.and_le_right) (by decide))
  have hx3a := isPacked_and h40 hx2 hm19
  have hx3b := isPacked_shr_and h40 (s := 19) (b := 2) (by omega) hx2 hm3
  have hx3 := isPacked_add h40 hx3a hx3b (fun _ _ =>
    lt_of_le_of_lt (Nat.add_le_add Nat.and_le_right Nat.and_le_right) (by decide))
  let f1 (t : Nat) := (rawF t &&& M19) + ((rawF t >>> 19) &&& M19) + ((rawF t >>> 38) &&& 3)
  let f2 (t : Nat) := (f1 t &&& M19) + ((f1 t >>> 19) &&& 3)
  let f3 (t : Nat) := (f2 t &&& M19) + ((f2 t >>> 19) &&& 3)
  refine ⟨f3, ?_, ?_⟩
  · unfold fold2DC
    simpa [f3, f2, f1, rawF, M19] using hx3
  · intro dl hdl dm hdm
    have ht : 16 * dl + dm < 256 := by omega
    have hfv := fold2D_val (hraw_lt39 (16 * dl + dm) ht)
    refine ⟨?_, ?_⟩
    · simpa [f3, f2, f1, M19] using hfv.1
    · have hcast : (f3 (16 * dl + dm) : ZMod M19) = (rawF (16 * dl + dm) : ZMod M19) := by
        rw [← ZMod.natCast_mod, ← ZMod.natCast_mod (rawF (16 * dl + dm))]
        exact congrArg (Nat.cast : Nat → ZMod M19) (by simpa [f3, f2, f1, M19] using hfv.2)
      rw [hcast]
      unfold rawF
      have hq : (16 * dl + dm) / 16 = dl := by
        rw [Nat.mul_add_div h16, Nat.div_eq_of_lt hdm, add_zero]
      have hr : (16 * dl + dm) % 16 = dm := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hdm]
      rw [hq, hr]
      have hle : fB dl * gD dm ≤ fA dl * gC dm + M19 * M19 := by
        have := Nat.mul_le_mul (hfB dl hdl) (hgD dm hdm); omega
      rw [Nat.cast_sub hle]
      push_cast
      simp [ZMod.natCast_self]

set_option maxHeartbeats 8000000 in
lemma vec11_ofFn_get {α : Type} (f : Nat → α) {b : Nat} (hb : b < 11) :
    (Vec11.ofFn f).get b = f b := by
  interval_cases b <;> rfl

-- Now connect buildKPrefix, MultiMasks, checkMulti3D, clearExcMulti, nullspace2x5, and checkPairList!
set_option maxHeartbeats 8000000 in
lemma buildKPrefix_spec (isAlt : Bool) (u : Vec5) (bj : Nat)
    (hu0 : u.x0 < M19) (hu1 : u.x1 < M19) (hu2 : u.x2 < M19) (hu3 : u.x3 < M19) (hu4 : u.x4 < M19)
    (hbj : bj < 11) :
    ∃ g : Nat → Nat,
      (∀ k < 176, g k ≤ M19 ∧ (g k : ZMod M19) = dot5Z isAlt u k) ∧
      ∀ bl, bj ≤ bl → bl < 11 →
        IsPacked ((buildKPrefix (mkMatTables isAlt).kb u mkShapeCache.m19_k bj).get bl)
          10240 (16 * (bl + 1 - bj)) (fun t => g (16 * bj + t)) := by
  have hblk : ∀ b < 11, ∃ gb : Nat → Nat,
      IsPacked (linCombBlock u ((mkMatTables isAlt).kb.get b) mkShapeCache.m19_k) 10240 16 gb ∧
      ∀ d < 16, gb d ≤ M19 ∧ (gb d : ZMod M19) = dot5Z isAlt u (16 * b + d) := by
    intro b hb
    have hget : (mkMatTables isAlt).kb.get b = mkRowBlocks isAlt b 10240 :=
      vec11_ofFn_get (fun x => mkRowBlocks isAlt x 10240) hb
    rw [hget]
    exact linCombBlock_spec isAlt u b 10240 hb (by omega) hu0 hu1 hu2 hu3 hu4
  choose gb hgb_pack hgb_spec using hblk
  let g (k : Nat) : Nat := if hk : k < 176 then gb (k / 16) (by omega) (k % 16) else 0
  refine ⟨g, ?_, ?_⟩
  · intro k hk
    dsimp only [g]
    rw [dif_pos hk]
    have h1 := hgb_spec (k / 16) (by omega) (k % 16) (by omega)
    have hdiv : 16 * (k / 16) + k % 16 = k := Nat.div_add_mod k 16
    rwa [hdiv] at h1
  · -- Prove concatenation step lemma!
    have hcat : ∀ (acc kbVal n : Nat) (f : Nat → Nat),
        IsPacked acc 10240 (16 * n) f →
        IsPacked kbVal 10240 16 (fun d => g (16 * bj + 16 * n + d)) →
        (∀ t < 16 * n, f t = g (16 * bj + t)) →
        IsPacked (acc ||| (kbVal <<< (blkBits * n))) 10240 (16 * (n + 1)) (fun t => g (16 * bj + t)) := by
      intro acc kbVal n f hacc hkb hf
      have hw : (0 : Nat) < 10240 := by omega
      have hspan : blkBits * n = 10240 * (16 * n) := by unfold blkBits; ring
      apply isPacked_of_testBit hw
      · intro t ht
        by_cases hlt : t < 16 * n
        · rw [← hf t hlt]; exact isPacked_lt hacc hlt
        · have hd : t - 16 * n < 16 := by omega
          have heq : 16 * bj + 16 * n + (t - 16 * n) = 16 * bj + t := by omega
          rw [← heq]; exact isPacked_lt hkb hd
      · intro idx
        rw [Nat.testBit_or, Nat.testBit_shiftLeft, hspan, isPacked_testBit hw hacc]
        by_cases hlo : idx < 10240 * (16 * n)
        · have hd1 : idx / 10240 < 16 * n := (Nat.div_lt_iff_lt_mul hw).mpr (by linarith)
          have hd2 : idx / 10240 < 16 * (n + 1) := by omega
          have hge : ¬ (10240 * (16 * n) ≤ idx) := by omega
          simp [hd1, hd2, hge, hf _ hd1]
        · have hge : 10240 * (16 * n) ≤ idx := by omega
          have hnot : ¬ (idx / 10240 < 16 * n) := by
            intro hc; have := (Nat.div_lt_iff_lt_mul hw).mp hc; omega
          rw [isPacked_testBit hw hkb]
          have hsd : (idx - 10240 * (16 * n)) / 10240 = idx / 10240 - 16 * n :=
            sub_mul_div_self hw hge
          have hsm : (idx - 10240 * (16 * n)) % 10240 = idx % 10240 := by
            have h1 : idx = (idx - 10240 * (16 * n)) + 10240 * (16 * n) := (Nat.sub_add_cancel hge).symm
            conv_rhs => rw [h1, Nat.add_mul_mod_self_left]
          have hiff : idx / 10240 - 16 * n < 16 ↔ idx / 10240 < 16 * (n + 1) := by omega
          have hidx : 16 * bj + 16 * n + (idx / 10240 - 16 * n) = 16 * bj + idx / 10240 := by omega
          simp [hge, hnot, hsd, hsm, hiff, hidx]
    -- Show each single block kb[b] matches g (16 * b + d)
    have hgb_g : ∀ b (hb : b < 11),
        IsPacked (linCombBlock u ((mkMatTables isAlt).kb.get b) mkShapeCache.m19_k) 10240 16
          (fun d => g (16 * b + d)) := by
      intro b hb
      refine ⟨(hgb_pack b hb).1, fun d hd => ?_⟩
      rw [(hgb_pack b hb).2 d hd]
      dsimp only [g]
      have hlt : 16 * b + d < 176 := by omega
      rw [dif_pos hlt]
      have hq : (16 * b + d) / 16 = b := by
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hd, add_zero]
      have hr : (16 * b + d) % 16 = d := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hd]
      simp [hq, hr]
    intro bl hle hbl
    -- Unfold buildKPrefix by cases on bj and bl? Better: prove inductively over b = 0..10!
    -- Since bj < 11 and bl < 11, let's check via 11-step chain of p0..p10!
    have hstep : ∀ b (hb : b < 11) (prev : Nat),
        (bj < b → IsPacked prev 10240 (16 * (b - bj)) (fun t => g (16 * bj + t))) →
        bj ≤ b →
        IsPacked (if b < bj then 0 else if b == bj then linCombBlock u ((mkMatTables isAlt).kb.get b) mkShapeCache.m19_k
          else prev ||| (linCombBlock u ((mkMatTables isAlt).kb.get b) mkShapeCache.m19_k <<< (blkBits * (b - bj))))
          10240 (16 * (b + 1 - bj)) (fun t => g (16 * bj + t)) := by
      intro b hb prev hprev hleb
      have hnotlt : ¬ (b < bj) := by omega
      rw [if_neg hnotlt]
      by_cases heq : b = bj
      · subst heq
        simp only [beq_self_eq_true, ↓reduceIte, Nat.add_sub_cancel_left, mul_one]
        exact hgb_g b hb
      · have hne : (b == bj) = false := beq_false_of_ne heq
        rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hltb : bj < b := by omega
        have h1 := hcat prev (linCombBlock u ((mkMatTables isAlt).kb.get b) mkShapeCache.m19_k) (b - bj)
          (fun t => g (16 * bj + t)) (hprev hltb)
          (by
            have hidx : ∀ d, 16 * bj + 16 * (b - bj) + d = 16 * b + d := fun d => by omega
            simpa [hidx] using hgb_g b hb)
          (fun _ _ => rfl)
        have heqn : b - bj + 1 = b + 1 - bj := by omega
        rwa [heqn] at h1
    -- Apply hstep sequentially for p0..p10!
    unfold buildKPrefix
    dsimp only
    have hstep' : ∀ b (hb : b < 11) (prev : Nat),
        (bj < b → IsPacked prev 10240 (16 * (b - bj)) (fun t => g (16 * bj + t))) →
        bj ≤ b →
        let kb := if b < bj then 0 else linCombBlock u ((mkMatTables isAlt).kb.get b) mkShapeCache.m19_k
        IsPacked (if b < bj then 0 else if b == bj then kb else prev ||| (kb <<< (blkBits * (b - bj))))
          10240 (16 * (b + 1 - bj)) (fun t => g (16 * bj + t)) := by
      intro b hb prev hprev hleb
      dsimp only
      have hnl : ¬ (b < bj) := by omega
      simp only [hnl, ↓reduceIte]
      have h1 := hstep b hb prev hprev hleb
      simpa [hnl] using h1
    have hp0 : bj ≤ 0 → IsPacked (if 0 < bj then 0 else linCombBlock u (mkMatTables isAlt).kb.b0 mkShapeCache.m19_k)
        10240 (16 * (0 + 1 - bj)) (fun t => g (16 * bj + t)) := fun h => by
      have h0 : bj = 0 := by omega
      subst h0; simpa [Vec11.get] using hgb_g 0 (by omega)
    set k0 := if 0 < bj then 0 else linCombBlock u (mkMatTables isAlt).kb.b0 mkShapeCache.m19_k
    set k1 := if 1 < bj then 0 else linCombBlock u (mkMatTables isAlt).kb.b1 mkShapeCache.m19_k
    set k2 := if 2 < bj then 0 else linCombBlock u (mkMatTables isAlt).kb.b2 mkShapeCache.m19_k
    set k3 := if 3 < bj then 0 else linCombBlock u (mkMatTables isAlt).kb.b3 mkShapeCache.m19_k
    set k4 := if 4 < bj then 0 else linCombBlock u (mkMatTables isAlt).kb.b4 mkShapeCache.m19_k
    set k5 := if 5 < bj then 0 else linCombBlock u (mkMatTables isAlt).kb.b5 mkShapeCache.m19_k
    set k6 := if 6 < bj then 0 else linCombBlock u (mkMatTables isAlt).kb.b6 mkShapeCache.m19_k
    set k7 := if 7 < bj then 0 else linCombBlock u (mkMatTables isAlt).kb.b7 mkShapeCache.m19_k
    set k8 := if 8 < bj then 0 else linCombBlock u (mkMatTables isAlt).kb.b8 mkShapeCache.m19_k
    set k9 := if 9 < bj then 0 else linCombBlock u (mkMatTables isAlt).kb.b9 mkShapeCache.m19_k
    set k10 := linCombBlock u (mkMatTables isAlt).kb.b10 mkShapeCache.m19_k
    set p0 := k0
    set p1 := if 1 < bj then 0 else if 1 == bj then k1 else p0 ||| (k1 <<< (blkBits * (1 - bj)))
    set p2 := if 2 < bj then 0 else if 2 == bj then k2 else p1 ||| (k2 <<< (blkBits * (2 - bj)))
    set p3 := if 3 < bj then 0 else if 3 == bj then k3 else p2 ||| (k3 <<< (blkBits * (3 - bj)))
    set p4 := if 4 < bj then 0 else if 4 == bj then k4 else p3 ||| (k4 <<< (blkBits * (4 - bj)))
    set p5 := if 5 < bj then 0 else if 5 == bj then k5 else p4 ||| (k5 <<< (blkBits * (5 - bj)))
    set p6 := if 6 < bj then 0 else if 6 == bj then k6 else p5 ||| (k6 <<< (blkBits * (6 - bj)))
    set p7 := if 7 < bj then 0 else if 7 == bj then k7 else p6 ||| (k7 <<< (blkBits * (7 - bj)))
    set p8 := if 8 < bj then 0 else if 8 == bj then k8 else p7 ||| (k8 <<< (blkBits * (8 - bj)))
    set p9 := if 9 < bj then 0 else if 9 == bj then k9 else p8 ||| (k9 <<< (blkBits * (9 - bj)))
    set p10 := if 10 == bj then k10 else p9 ||| (k10 <<< (blkBits * (10 - bj)))
    have hp1 : bj ≤ 1 → IsPacked p1 10240 (16 * (1 + 1 - bj)) (fun t => g (16 * bj + t)) := fun h => by
      simpa [p1, k1, Vec11.get] using hstep' 1 (by omega) p0 (fun _ => hp0 (by omega)) h
    have hp2 : bj ≤ 2 → IsPacked p2 10240 (16 * (2 + 1 - bj)) (fun t => g (16 * bj + t)) := fun h => by
      simpa [p2, k2, Vec11.get] using hstep' 2 (by omega) p1 (fun _ => hp1 (by omega)) h
    have hp3 : bj ≤ 3 → IsPacked p3 10240 (16 * (3 + 1 - bj)) (fun t => g (16 * bj + t)) := fun h => by
      simpa [p3, k3, Vec11.get] using hstep' 3 (by omega) p2 (fun _ => hp2 (by omega)) h
    have hp4 : bj ≤ 4 → IsPacked p4 10240 (16 * (4 + 1 - bj)) (fun t => g (16 * bj + t)) := fun h => by
      simpa [p4, k4, Vec11.get] using hstep' 4 (by omega) p3 (fun _ => hp3 (by omega)) h
    have hp5 : bj ≤ 5 → IsPacked p5 10240 (16 * (5 + 1 - bj)) (fun t => g (16 * bj + t)) := fun h => by
      simpa [p5, k5, Vec11.get] using hstep' 5 (by omega) p4 (fun _ => hp4 (by omega)) h
    have hp6 : bj ≤ 6 → IsPacked p6 10240 (16 * (6 + 1 - bj)) (fun t => g (16 * bj + t)) := fun h => by
      simpa [p6, k6, Vec11.get] using hstep' 6 (by omega) p5 (fun _ => hp5 (by omega)) h
    have hp7 : bj ≤ 7 → IsPacked p7 10240 (16 * (7 + 1 - bj)) (fun t => g (16 * bj + t)) := fun h => by
      simpa [p7, k7, Vec11.get] using hstep' 7 (by omega) p6 (fun _ => hp6 (by omega)) h
    have hp8 : bj ≤ 8 → IsPacked p8 10240 (16 * (8 + 1 - bj)) (fun t => g (16 * bj + t)) := fun h => by
      simpa [p8, k8, Vec11.get] using hstep' 8 (by omega) p7 (fun _ => hp7 (by omega)) h
    have hp9 : bj ≤ 9 → IsPacked p9 10240 (16 * (9 + 1 - bj)) (fun t => g (16 * bj + t)) := fun h => by
      simpa [p9, k9, Vec11.get] using hstep' 9 (by omega) p8 (fun _ => hp8 (by omega)) h
    have hp10 : bj ≤ 10 → IsPacked p10 10240 (16 * (10 + 1 - bj)) (fun t => g (16 * bj + t)) := fun h => by
      have h10 := hstep 10 (by omega) p9 (fun _ => hp9 (by omega)) h
      have hnl : ¬ (10 < bj) := by omega
      simp only [hnl, ↓reduceIte] at h10
      simpa [p10, k10, Vec11.get] using h10
    interval_cases bl
    · exact hp0 hle
    · exact hp1 hle
    · exact hp2 hle
    · exact hp3 hle
    · exact hp4 hle
    · exact hp5 hle
    · exact hp6 hle
    · exact hp7 hle
    · exact hp8 hle
    · exact hp9 hle
    · exact hp10 hle

-- Shape mask bit verification (checked once by decide!)
set_option maxHeartbeats 8000000 in
private def checkShapeBits : Bool :=
  (List.range 16).all (fun dk =>
    (List.range 16).all (fun dl =>
      (List.range 16).all (fun dm =>
        let pos := 40 * (256 * dk + 16 * dl + dm) + 19
        (Nat.testBit shapeEQ_LT pos == decide (dk < dl)) &&
        (Nat.testBit shapeLT_EQ pos == decide (dl < dm)) &&
        (Nat.testBit shapeEQ_EQ pos == (decide (dk < dl) && decide (dl < dm))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private lemma shapeBits_ok : checkShapeBits = true := by decide

set_option maxHeartbeats 8000000 in
lemma shape_testBit (dk dl dm : Nat) (hk : dk < 16) (hl : dl < 16) (hm : dm < 16) :
    let pos := 40 * (256 * dk + 16 * dl + dm) + 19
    Nat.testBit shapeEQ_LT pos = decide (dk < dl) ∧
    Nat.testBit shapeLT_EQ pos = decide (dl < dm) ∧
    Nat.testBit shapeEQ_EQ pos = (decide (dk < dl) && decide (dl < dm)) := by
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp shapeBits_ok
    dk (List.mem_range.mpr hk)) dl (List.mem_range.mpr hl)) dm (List.mem_range.mpr hm)
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  exact ⟨h1.1.1, h1.1.2, h1.2⟩

set_option maxHeartbeats 8000000 in
lemma lt_two_pow_of_shr_eq_zero {x n : Nat} (h : x >>> n = 0) : x < 2 ^ n := by
  rw [Nat.shiftRight_eq_div_pow] at h
  by_contra hge
  push_neg at hge
  have : 1 ≤ x / 2 ^ n := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hge)
  omega

set_option maxHeartbeats 8000000 in
lemma testBit_repN_block {val blk : Nat} (hval : val < 2 ^ blk) (cnt off pos : Nat)
    (hoff : off < cnt) (hpos : pos < blk) :
    Nat.testBit (repN val blk cnt) (blk * off + pos) = Nat.testBit val pos := by
  induction cnt generalizing off with
  | zero => omega
  | succ cnt ih =>
    rw [repN, Nat.testBit_or, Nat.testBit_shiftLeft]
    cases off with
    | zero =>
      have hge : ¬ (blk ≤ pos) := by omega
      simp [hge]
    | succ off =>
      have hge : blk ≤ blk * (off + 1) + pos := by
        calc blk = blk * 1 := by ring
          _ ≤ blk * (off + 1) := Nat.mul_le_mul_left blk (by omega)
          _ ≤ blk * (off + 1) + pos := Nat.le_add_right _ _
      have hv0 : Nat.testBit val (blk * (off + 1) + pos) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hval (Nat.pow_le_pow_right (by omega) hge))
      have hsub : blk * (off + 1) + pos - blk = blk * off + pos := by
        have : blk * (off + 1) = blk * off + blk := by ring
        omega
      simp [hge, hv0, hsub, ih off (by omega)]

set_option maxHeartbeats 8000000 in
lemma bit19_12_packed : IsPacked bit19_12 40 4096 (fun _ => 1 <<< 19) := by
  simpa [bit19_12] using isPacked_rep2 12 (1 <<< 19) 40 (by omega) (by decide)

set_option maxHeartbeats 8000000 in
lemma bit19_12_lt : bit19_12 < 2 ^ blkBits := by
  simpa [blkBits] using bit19_12_packed.1

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
lemma tri2D_lt : tri2D < 2 ^ (40 * 256) :=
  lt_two_pow_of_shr_eq_zero (by rfl)

set_option maxHeartbeats 8000000 in
lemma shapeLT_EQ_lt : shapeLT_EQ < 2 ^ blkBits := by
  have h := (isPacked_rep2 4 tri2D (40 * 256) (by omega) tri2D_lt).1
  simpa [shapeLT_EQ, blkBits] using h

set_option maxHeartbeats 8000000 in
lemma testBit_bit19_12 {subLane : Nat} (hsub : subLane < 4096) :
    Nat.testBit bit19_12 (40 * subLane + 19) = true := by
  rw [isPacked_testBit (by omega) bit19_12_packed]
  have hd : (40 * subLane + 19) / 40 = subLane := by omega
  have hm : (40 * subLane + 19) % 40 = 19 := by omega
  rw [hd, hm]
  simp [hsub]; decide

set_option maxHeartbeats 8000000 in
lemma reqBase_testBit (bj bk bl bm dk dl dm : Nat)
    (hbj : bj ≤ bk) (hbk : bk ≤ bl) (hbl : bl ≤ bm) (hbm : bm < 11)
    (hdk : dk < 16) (hdl : dl < 16) (hdm : dm < 16)
    (hkl : 16 * bk + dk < 16 * bl + dl) (hlm : 16 * bl + dl < 16 * bm + dm) :
    let cnt := bl - bj
    let mm := mkShapeCache.mm.get cnt
    let reqBase := if bl == bm then mm.reqEQ else mm.reqLT
    let laneIdx := 4096 * (bk - bj) + 256 * dk + 16 * dl + dm
    Nat.testBit reqBase (40 * laneIdx + 19) = true := by
  dsimp only
  have hcnt : bl - bj < 11 := by omega
  have hmm : mkShapeCache.mm.get (bl - bj) = mkMultiMasks (bl - bj) :=
    vec11_ofFn_get mkMultiMasks hcnt
  rw [hmm]
  unfold mkMultiMasks
  dsimp only
  set cnt := bl - bj
  set subLane := 256 * dk + 16 * dl + dm
  set pos := 40 * subLane + 19
  have hsub_lt : subLane < 4096 := by omega
  have hpos_lt : pos < blkBits := by unfold blkBits pos subLane; omega
  have hpos_eq : 40 * (4096 * (bk - bj) + 256 * dk + 16 * dl + dm) + 19 =
      blkBits * (bk - bj) + pos := by unfold blkBits pos subLane; ring
  rw [hpos_eq]
  obtain ⟨hEQ_LT, hLT_EQ, hEQ_EQ⟩ := shape_testBit dk dl dm hdk hdl hdm
  by_cases hkb : bk < bl
  · have hoff : bk - bj < cnt := by omega
    by_cases heq : bl = bm
    · have hdlm : dl < dm := by omega
      simp only [heq, beq_self_eq_true, ↓reduceIte, Nat.testBit_or]
      rw [testBit_repN_block shapeLT_EQ_lt cnt (bk - bj) pos hoff hpos_lt]
      simp [pos, subLane, hLT_EQ, hdlm]
    · have hne : (bl == bm) = false := beq_false_of_ne heq
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.testBit_or]
      rw [testBit_repN_block bit19_12_lt cnt (bk - bj) pos hoff hpos_lt]
      simp [pos, testBit_bit19_12 hsub_lt]
  · have hkeq : bk = bl := by omega
    have hoff_eq : bk - bj = cnt := by omega
    have hdkl : dk < dl := by omega
    rw [hoff_eq]
    have hge : blkBits * cnt ≤ blkBits * cnt + pos := Nat.le_add_right _ _
    have hsub : blkBits * cnt + pos - blkBits * cnt = pos := Nat.add_sub_cancel_left _ _
    by_cases heq : bl = bm
    · have hdlm : dl < dm := by omega
      simp only [heq, beq_self_eq_true, ↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft, hge, hsub]
      simp [pos, subLane, hEQ_EQ, hdkl, hdlm]
    · have hne : (bl == bm) = false := beq_false_of_ne heq
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft, hge, hsub]
      simp [pos, subLane, hEQ_LT, hdkl]

set_option maxHeartbeats 8000000 in
lemma testBit_shr_shl {x s idx : Nat} (hge : s ≤ idx) :
    Nat.testBit ((x >>> s) <<< s) idx = Nat.testBit x idx := by
  rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  simp [hge, Nat.add_sub_of_le hge]

set_option maxHeartbeats 8000000 in
lemma testBit_one_shiftLeft (a b : Nat) : Nat.testBit (1 <<< a) b = decide (a = b) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : a ≤ b
  · simp only [h, decide_true, Bool.true_and]
    cases hba : b - a with
    | zero =>
      have : a = b := by omega
      simp [this]
    | succ k =>
      have hne : a ≠ b := by omega
      have hlt : 1 < 2 ^ (k + 1) := Nat.one_lt_two_pow (by omega)
      simp [hne, Nat.testBit_lt_two_pow hlt]
  · have hne : a ≠ b := by omega
    simp [h, hne]

set_option maxHeartbeats 8000000 in
lemma testBit_b19_multi {cnt t : Nat} (ht : t < (cnt + 1) * 4096) :
    Nat.testBit (mkMultiMasks cnt).b19 (40 * t + 19) = true := by
  have hblk : blkBits = 40 * 4096 := rfl
  have hp : IsPacked (mkMultiMasks cnt).b19 40 ((cnt + 1) * 4096) (fun _ => 1 <<< 19) := by
    change IsPacked (repN bit19_12 blkBits (cnt + 1)) 40 ((cnt + 1) * 4096) (fun _ => 1 <<< 19)
    rw [hblk]; exact isPacked_repN (by omega) (by omega) bit19_12_packed (cnt + 1)
  rw [isPacked_testBit (by omega) hp]
  have hd : (40 * t + 19) / 40 = t := by omega
  have hm : (40 * t + 19) % 40 = 19 := by omega
  rw [hd, hm]
  simp [ht]
  decide

set_option maxHeartbeats 8000000 in
lemma clearExcMulti_testBit (b19 req : Nat) (exc : List (Nat × Nat × Nat)) (bj bl bm k0 l0 m0 : Nat)
    (hbj : bj ≤ k0 / 16) (hl0 : l0 / 16 = bl) (hm0 : m0 / 16 = bm)
    (hexc : ∀ t ∈ exc, bj ≤ t.1 / 16) (hnot : (k0, l0, m0) ∉ exc) :
    let bitIdx := 40 * (4096 * (k0 / 16 - bj) + 256 * (k0 % 16) + 16 * (l0 % 16) + m0 % 16) + 19
    Nat.testBit b19 bitIdx = true →
    Nat.testBit req bitIdx = true →
    Nat.testBit (clearExcMulti b19 req exc bj bl bm) bitIdx = true := by
  dsimp only
  intro hb19 hreq
  unfold clearExcMulti
  set bitIdx := 40 * (4096 * (k0 / 16 - bj) + 256 * (k0 % 16) + 16 * (l0 % 16) + m0 % 16) + 19
  suffices h : ∀ (l : List (Nat × Nat × Nat)) (acc : Nat),
      (∀ t ∈ l, bj ≤ t.1 / 16) → (k0, l0, m0) ∉ l →
      Nat.testBit acc bitIdx = true →
      Nat.testBit (clearExcMultiGo b19 bj bl bm acc l) bitIdx = true by
    exact h exc req hexc hnot hreq
  intro l
  induction l with
  | nil =>
    intro acc _ _ hacc
    simpa [clearExcMultiGo] using hacc
  | cons hd tl ih =>
    intro acc hge hnm hacc
    rcases hd with ⟨k, l', m⟩
    rw [clearExcMultiGo]
    apply ih
    · intro t ht; exact hge t (List.mem_cons_of_mem _ ht)
    · intro hm; exact hnm (List.mem_cons_of_mem _ hm)
    · dsimp only
      split_ifs with hcond
      · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        have hkge : bj ≤ k / 16 := hge (k, l', m) List.mem_cons_self
        have hne_tuple : (k, l', m) ≠ (k0, l0, m0) := fun heq => hnm (heq ▸ List.mem_cons_self)
        set bitIdx' := 40 * (4096 * (k / 16 - bj) + 256 * (k % 16) + 16 * (l' % 16) + m % 16) + 19
        have hne_bit : bitIdx' ≠ bitIdx := by
          intro heqb
          have h1 : k / 16 = k0 / 16 ∧ k % 16 = k0 % 16 ∧ l' % 16 = l0 % 16 ∧ m % 16 = m0 % 16 := by
            unfold bitIdx' bitIdx at heqb
            omega
          have hk_eq : k = k0 := by omega
          have hl_eq : l' = l0 := by omega
          have hm_eq : m = m0 := by omega
          exact hne_tuple (by rw [hk_eq, hl_eq, hm_eq])
        rw [Nat.testBit_and, Nat.testBit_xor, testBit_one_shiftLeft]
        simp [hacc, hb19, hne_bit]
      · exact hacc

set_option maxHeartbeats 8000000 in
lemma checkMulti3D_sound_gen {mm : MultiMasks} {N d reqBits : Nat} {fD : Nat → Nat}
    (hm19 : IsPacked mm.m19 40 N (fun _ => 2 ^ 19 - 1))
    (hm3 : IsPacked mm.m3 40 N (fun _ => 2 ^ 2 - 1))
    (hb19 : IsPacked mm.b19 40 N (fun _ => 1 <<< 19))
    (hd : IsPacked d 40 N fD)
    (hfD : ∀ t < N, fD t < 3 * 2 ^ 38)
    (hchk : checkMulti3D mm d reqBits = true)
    {t : Nat} (ht : t < N)
    (hreq : Nat.testBit reqBits (40 * t + 19) = true) :
    fD t % M19 ≠ 0 := by
  have h40 : (0 : Nat) < 40 := by omega
  have hx1a := isPacked_and h40 hd hm19
  have hx1b := isPacked_shr_and h40 (s := 19) (b := 19) (by omega) hd hm19
  have hx1c := isPacked_shr_and h40 (s := 38) (b := 2) (by omega) hd hm3
  have hx1ab := isPacked_add h40 hx1a hx1b (fun _ _ =>
    lt_of_le_of_lt (Nat.add_le_add Nat.and_le_right Nat.and_le_right) (by decide))
  have hx1 := isPacked_add h40 hx1ab hx1c (fun _ _ =>
    lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add Nat.and_le_right Nat.and_le_right) Nat.and_le_right) (by decide))
  have hx2a := isPacked_and h40 hx1 hm19
  have hx2b := isPacked_shr_and h40 (s := 19) (b := 2) (by omega) hx1 hm3
  have hx2 := isPacked_add h40 hx2a hx2b (fun _ _ =>
    lt_of_le_of_lt (Nat.add_le_add Nat.and_le_right Nat.and_le_right) (by decide))
  set x1 := (d &&& mm.m19) + ((d >>> 19) &&& mm.m19) + ((d >>> 38) &&& mm.m3)
  set x2 := (x1 &&& mm.m19) + ((x1 >>> 19) &&& mm.m3)
  let f1 (s : Nat) := (fD s &&& M19) + ((fD s >>> 19) &&& M19) + ((fD s >>> 38) &&& 3)
  let f2 (s : Nat) := (f1 s &&& M19) + ((f1 s >>> 19) &&& 3)
  have hx2' : IsPacked x2 40 N f2 := hx2
  have hf2_le : ∀ s < N, f2 s ≤ 2 ^ 19 := fun s hs =>
    (checkMulti3D_val (hfD s hs)).1
  have hnz0_add := isPacked_add h40 hx2' hm19 (fun s hs => by
    have := hf2_le s hs; omega)
  have hnz0 := isPacked_and h40 hnz0_add hb19
  have hxor := isPacked_xor h40 hx2' hm19
  have hnzM_add := isPacked_add h40 hxor hm19 (fun s hs => by
    have h1 : f2 s < 2 ^ 20 := by have := hf2_le s hs; omega
    have h2 : 2 ^ 19 - 1 < 2 ^ 20 := by decide
    have h3 : f2 s ^^^ (2 ^ 19 - 1) < 2 ^ 20 := Nat.xor_lt_two_pow h1 h2
    omega)
  have hnzM := isPacked_and h40 hnzM_add hb19
  have hok := isPacked_and h40 hnz0 hnzM
  unfold checkMulti3D at hchk
  simp only [beq_iff_eq] at hchk
  have hbit_eq : Nat.testBit ((((x2 + mm.m19) &&& mm.b19) &&& (((x2 ^^^ mm.m19) + mm.m19) &&& mm.b19)) &&& reqBits) (40 * t + 19) =
      Nat.testBit reqBits (40 * t + 19) := congrArg (fun z => Nat.testBit z (40 * t + 19)) hchk
  rw [Nat.testBit_and, hreq, Bool.and_true] at hbit_eq
  rw [isPacked_testBit h40 hok] at hbit_eq
  have hd_t : (40 * t + 19) / 40 = t := by omega
  have hm_t : (40 * t + 19) % 40 = 19 := by omega
  rw [hd_t, hm_t] at hbit_eq
  simp only [ht, decide_true, Bool.true_and, Nat.testBit_and] at hbit_eq
  have hb19_19 : Nat.testBit (1 <<< 19) 19 = true := by decide
  simp only [hb19_19, Bool.and_true, Bool.and_eq_true] at hbit_eq
  exact (checkMulti3D_val (hfD t ht)).2.2 hbit_eq.1 hbit_eq.2

set_option maxHeartbeats 8000000 in
lemma checkMulti3D_sound {cnt d reqBits : Nat} {fD : Nat → Nat}
    (hd : IsPacked d 40 ((cnt + 1) * 4096) fD)
    (hfD : ∀ t < (cnt + 1) * 4096, fD t < 3 * 2 ^ 38)
    (hchk : checkMulti3D (mkMultiMasks cnt) d reqBits = true)
    {t : Nat} (ht : t < (cnt + 1) * 4096)
    (hreq : Nat.testBit reqBits (40 * t + 19) = true) :
    fD t % M19 ≠ 0 := by
  have h40 : (0 : Nat) < 40 := by omega
  have h4096 : (0 : Nat) < 4096 := by omega
  have hblk : blkBits = 40 * 4096 := rfl
  have hm19_12 : IsPacked mask19_12 40 4096 (fun _ => 2 ^ 19 - 1) := by
    simpa [mask19_12, M19] using isPacked_rep2 12 M19 40 h40 (by decide)
  have hm3_12 : IsPacked mask3_12 40 4096 (fun _ => 2 ^ 2 - 1) := by
    simpa [mask3_12] using isPacked_rep2 12 3 40 h40 (by decide)
  have hm19 : IsPacked (mkMultiMasks cnt).m19 40 ((cnt + 1) * 4096) (fun _ => 2 ^ 19 - 1) := by
    change IsPacked (repN mask19_12 blkBits (cnt + 1)) 40 ((cnt + 1) * 4096) (fun _ => 2 ^ 19 - 1)
    rw [hblk]; exact isPacked_repN h40 h4096 hm19_12 (cnt + 1)
  have hm3 : IsPacked (mkMultiMasks cnt).m3 40 ((cnt + 1) * 4096) (fun _ => 2 ^ 2 - 1) := by
    change IsPacked (repN mask3_12 blkBits (cnt + 1)) 40 ((cnt + 1) * 4096) (fun _ => 2 ^ 2 - 1)
    rw [hblk]; exact isPacked_repN h40 h4096 hm3_12 (cnt + 1)
  have hb19 : IsPacked (mkMultiMasks cnt).b19 40 ((cnt + 1) * 4096) (fun _ => 1 <<< 19) := by
    change IsPacked (repN bit19_12 blkBits (cnt + 1)) 40 ((cnt + 1) * 4096) (fun _ => 1 <<< 19)
    rw [hblk]; exact isPacked_repN h40 h4096 bit19_12_packed (cnt + 1)
  exact checkMulti3D_sound_gen hm19 hm3 hb19 hd hfD hchk ht hreq

-- Modular arithmetic and nullspace2x5 soundness over ZMod M19
set_option maxHeartbeats 8000000 in
lemma powMod19_go_spec : ∀ f b r e, e < 2 ^ f →
    (powMod19Go f b r e : ZMod M19) = (r : ZMod M19) * (b : ZMod M19) ^ e := by
  intro f
  induction f with
  | zero =>
    intro b r e he
    have he0 : e = 0 := by omega
    subst he0; simp [powMod19Go]
  | succ f ih =>
    intro b r e he
    rw [powMod19Go]
    by_cases h0 : e = 0
    · subst h0; simp
    · have hne : (e == 0) = false := beq_false_of_ne h0
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hdiv : e / 2 < 2 ^ f := by
        have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
      rw [ih ((b * b) % M19) (if (e % 2 == 1) = true then (r * b) % M19 else r) (e / 2) hdiv]
      rw [ZMod.natCast_mod]
      have he_split : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
      by_cases hodd : e % 2 = 1
      · simp only [hodd, beq_self_eq_true, ↓reduceIte, ZMod.natCast_mod]
        push_cast
        conv_rhs => rw [he_split, hodd]
        ring
      · have hev : e % 2 = 0 := by omega
        simp only [hev, beq_iff_eq, zero_ne_one, ↓reduceIte]
        push_cast
        conv_rhs => rw [he_split, hev]
        ring

set_option maxHeartbeats 8000000 in
lemma inv19_mul {a : Nat} (ha : (a : ZMod M19) ≠ 0) :
    (a : ZMod M19) * (inv19 a : ZMod M19) = 1 := by
  haveI : Fact (Nat.Prime M19) := ⟨M19_prime⟩
  unfold inv19 powMod19
  rw [powMod19_go_spec 20 (a % M19) 1 (M19 - 2) (by decide)]
  rw [ZMod.natCast_mod, Nat.cast_one, one_mul]
  have h1 : (a : ZMod M19) * (a : ZMod M19) ^ (M19 - 2) = (a : ZMod M19) ^ (M19 - 1) := by
    rw [← pow_succ']
    congr 1
  rw [h1]
  exact ZMod.pow_card_sub_one_eq_one ha

set_option maxHeartbeats 8000000 in
lemma sub19_lt {a b : Nat} (ha : a < M19) (hb : b < M19) : sub19 a b < M19 := by
  unfold sub19
  split_ifs <;> omega

set_option maxHeartbeats 8000000 in
lemma sub19_cast {a b : Nat} (ha : a < M19) (hb : b < M19) :
    (sub19 a b : ZMod M19) = (a : ZMod M19) - (b : ZMod M19) := by
  unfold sub19
  split_ifs with h
  · rw [Nat.cast_sub h]
  · have hle : b ≤ a + M19 := by omega
    rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero]

set_option maxHeartbeats 8000000 in
lemma findNz5_spec {v : Vec5} {p : Nat} (h : findNz5 v = some p) :
    p < 5 ∧ (v.get p : ZMod M19) ≠ 0 := by
  have hmod_ne : ∀ n, n % M19 ≠ 0 → (n : ZMod M19) ≠ 0 := fun n hne h0 => by
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact hne (Nat.mod_eq_zero_of_dvd h0)
  unfold findNz5 at h
  split_ifs at h with h0 h1 h2 h3 h4
  · injection h with hp; subst hp
    exact ⟨by omega, hmod_ne v.x0 (by simpa using h0)⟩
  · injection h with hp; subst hp
    exact ⟨by omega, hmod_ne v.x1 (by simpa using h1)⟩
  · injection h with hp; subst hp
    exact ⟨by omega, hmod_ne v.x2 (by simpa using h2)⟩
  · injection h with hp; subst hp
    exact ⟨by omega, hmod_ne v.x3 (by simpa using h3)⟩
  · injection h with hp; subst hp
    exact ⟨by omega, hmod_ne v.x4 (by simpa using h4)⟩

set_option maxHeartbeats 8000000 in
lemma vec5_ofFn_get (f : Nat → Nat) {c : Nat} (hc : c < 5) :
    (Vec5.ofFn f).get c = f c := by
  interval_cases c <;> rfl

set_option maxHeartbeats 8000000 in
lemma nullspace2x5_spec {vi vj u0 u1 u2 : Vec5}
    (h : nullspace2x5 vi vj = some (u0, u1, u2)) :
    (u0.x0 < M19 ∧ u0.x1 < M19 ∧ u0.x2 < M19 ∧ u0.x3 < M19 ∧ u0.x4 < M19) ∧
    (u1.x0 < M19 ∧ u1.x1 < M19 ∧ u1.x2 < M19 ∧ u1.x3 < M19 ∧ u1.x4 < M19) ∧
    (u2.x0 < M19 ∧ u2.x1 < M19 ∧ u2.x2 < M19 ∧ u2.x3 < M19 ∧ u2.x4 < M19) ∧
    (∀ a b : ZMod M19,
      (∀ r < 5, a * (vi.get r : ZMod M19) + b * (vj.get r : ZMod M19) = 0) →
      a = 0 ∧ b = 0) := by
  haveI : Fact (Nat.Prime M19) := ⟨M19_prime⟩
  have hMpos : 0 < M19 := by decide
  unfold nullspace2x5 at h
  cases hf0 : findNz5 vi with
  | none => rw [hf0] at h; cases h
  | some p0 =>
    rw [hf0] at h
    dsimp only at h
    obtain ⟨hp0_lt, hp0_nz⟩ := findNz5_spec hf0
    have hinv0_eq : (vi.get p0 : ZMod M19) * (inv19 (vi.get p0) : ZMod M19) = 1 := inv19_mul hp0_nz
    generalize inv19 (vi.get p0) = inv0 at h hinv0_eq
    generalize hr0_def : Vec5.ofFn (fun c => (vi.get c * inv0) % M19) = r0 at h
    generalize hf1_def : vj.get p0 % M19 = f1 at h
    generalize hr1_def : Vec5.ofFn (fun c => sub19 (vj.get c % M19) ((f1 * r0.get c) % M19)) = r1 at h
    cases hf1 : findNz5 r1 with
    | none => rw [hf1] at h; cases h
    | some p1 =>
      rw [hf1] at h
      dsimp only at h
      obtain ⟨hp1_lt, hp1_nz⟩ := findNz5_spec hf1
      generalize inv19 (r1.get p1) = inv1 at h
      generalize hr1'_def : Vec5.ofFn (fun c => (r1.get c * inv1) % M19) = r1' at h
      generalize hf0_def : r0.get p1 % M19 = f0 at h
      generalize hr0'_def : Vec5.ofFn (fun c => sub19 (r0.get c) ((f0 * r1'.get c) % M19)) = r0' at h
      have hr0_lt : ∀ c, r0.get c < M19 := fun c => by
        rw [← hr0_def]
        cases c with
        | zero => exact Nat.mod_lt _ hMpos
        | succ c => cases c with
          | zero => exact Nat.mod_lt _ hMpos
          | succ c => cases c with
            | zero => exact Nat.mod_lt _ hMpos
            | succ c => cases c with
              | zero => exact Nat.mod_lt _ hMpos
              | succ _ => exact Nat.mod_lt _ hMpos
      have hr1'_lt : ∀ c, r1'.get c < M19 := fun c => by
        rw [← hr1'_def]
        cases c with
        | zero => exact Nat.mod_lt _ hMpos
        | succ c => cases c with
          | zero => exact Nat.mod_lt _ hMpos
          | succ c => cases c with
            | zero => exact Nat.mod_lt _ hMpos
            | succ c => cases c with
              | zero => exact Nat.mod_lt _ hMpos
              | succ _ => exact Nat.mod_lt _ hMpos
      have hr0'_lt : ∀ c, r0'.get c < M19 := fun c => by
        rw [← hr0'_def]
        cases c with
        | zero => exact sub19_lt (hr0_lt 0) (Nat.mod_lt _ hMpos)
        | succ c => cases c with
          | zero => exact sub19_lt (hr0_lt 1) (Nat.mod_lt _ hMpos)
          | succ c => cases c with
            | zero => exact sub19_lt (hr0_lt 2) (Nat.mod_lt _ hMpos)
            | succ c => cases c with
              | zero => exact sub19_lt (hr0_lt 3) (Nat.mod_lt _ hMpos)
              | succ _ => exact sub19_lt (hr0_lt 4) (Nat.mod_lt _ hMpos)
      have hmk_lt : ∀ fc c, (if c == fc then 1 else if c == p0 then sub19 0 (r0'.get fc)
          else if c == p1 then sub19 0 (r1'.get fc) else 0) < M19 := fun fc c => by
        split_ifs
        · decide
        · exact sub19_lt hMpos (hr0'_lt fc)
        · exact sub19_lt hMpos (hr1'_lt fc)
        · exact hMpos
      have hmk5 : ∀ fc,
          let v := Vec5.ofFn (fun c => if c == fc then 1 else if c == p0 then sub19 0 (r0'.get fc)
            else if c == p1 then sub19 0 (r1'.get fc) else 0)
          v.x0 < M19 ∧ v.x1 < M19 ∧ v.x2 < M19 ∧ v.x3 < M19 ∧ v.x4 < M19 := fun fc =>
        ⟨hmk_lt fc 0, hmk_lt fc 1, hmk_lt fc 2, hmk_lt fc 3, hmk_lt fc 4⟩
      have hindep : ∀ a b : ZMod M19,
          (∀ r < 5, a * (vi.get r : ZMod M19) + b * (vj.get r : ZMod M19) = 0) →
          a = 0 ∧ b = 0 := by
        intro a b hlin
        have hr1_cast : (r1.get p1 : ZMod M19) =
            (vj.get p1 : ZMod M19) - (vj.get p0 : ZMod M19) * (inv0 : ZMod M19) * (vi.get p1 : ZMod M19) := by
          have hg1 : r1.get p1 = sub19 (vj.get p1 % M19) ((f1 * r0.get p1) % M19) := by
            rw [← hr1_def]; exact vec5_ofFn_get _ hp1_lt
          have hg0 : r0.get p1 = (vi.get p1 * inv0) % M19 := by
            rw [← hr0_def]; exact vec5_ofFn_get _ hp1_lt
          rw [hg1, sub19_cast (Nat.mod_lt _ hMpos) (Nat.mod_lt _ hMpos),
              ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_mul, hg0, ZMod.natCast_mod,
              Nat.cast_mul, ← hf1_def, ZMod.natCast_mod]
          ring
        have hlin0 := hlin p0 hp0_lt
        have hlin1 := hlin p1 hp1_lt
        by_cases hb : b = 0
        · subst hb
          simp only [zero_mul, add_zero] at hlin0
          exact ⟨(mul_eq_zero.mp hlin0).resolve_right hp0_nz, rfl⟩
        · exfalso
          have hcoef0 : (a + b * (vj.get p0 : ZMod M19) * (inv0 : ZMod M19)) * (vi.get p0 : ZMod M19) = 0 := by
            calc (a + b * (vj.get p0 : ZMod M19) * (inv0 : ZMod M19)) * (vi.get p0 : ZMod M19)
                = a * (vi.get p0 : ZMod M19) + b * (vj.get p0 : ZMod M19) * ((vi.get p0 : ZMod M19) * (inv0 : ZMod M19)) := by ring
              _ = a * (vi.get p0 : ZMod M19) + b * (vj.get p0 : ZMod M19) * 1 := by rw [hinv0_eq]
              _ = 0 := by simpa using hlin0
          have hcoef : a + b * (vj.get p0 : ZMod M19) * (inv0 : ZMod M19) = 0 :=
            (mul_eq_zero.mp hcoef0).resolve_right hp0_nz
          have hbr1 : b * (r1.get p1 : ZMod M19) = 0 := by
            rw [hr1_cast]
            calc b * ((vj.get p1 : ZMod M19) - (vj.get p0 : ZMod M19) * (inv0 : ZMod M19) * (vi.get p1 : ZMod M19))
                = (a * (vi.get p1 : ZMod M19) + b * (vj.get p1 : ZMod M19)) -
                  (a + b * (vj.get p0 : ZMod M19) * (inv0 : ZMod M19)) * (vi.get p1 : ZMod M19) := by ring
              _ = 0 - 0 * (vi.get p1 : ZMod M19) := by rw [hlin1, hcoef]
              _ = 0 := by ring
          exact hb ((mul_eq_zero.mp hbr1).resolve_right hp1_nz)
      cases hpf : pickFrees5 p0 p1 5 with
      | nil => rw [hpf] at h; cases h
      | cons c0 l1 =>
        cases l1 with
        | nil => rw [hpf] at h; cases h
        | cons c1 l2 =>
          cases l2 with
          | nil => rw [hpf] at h; cases h
          | cons c2 l3 =>
            cases l3 with
            | cons _ _ => rw [hpf] at h; cases h
            | nil =>
              rw [hpf] at h
              injection h with htuple
              have hu0 : u0 = _ := congrArg Prod.fst htuple |>.symm
              have hu1 : u1 = _ := congrArg (fun p => p.2.1) htuple |>.symm
              have hu2 : u2 = _ := congrArg (fun p => p.2.2) htuple |>.symm
              exact ⟨hu0 ▸ hmk5 c0, hu1 ▸ hmk5 c1, hu2 ▸ hmk5 c2, hindep⟩

set_option maxHeartbeats 8000000 in
lemma dot5_eq_zero_zmod {isAlt : Bool} {u : Vec5} {col : Nat}
    (h : dot5 u (Vec5.ofFn (fun r => colVal isAlt r col)) = 0) :
    dot5Z isAlt u col = 0 := by
  unfold dot5 at h
  have hdvd : M19 ∣ (u.x0 * colVal isAlt 0 col + u.x1 * colVal isAlt 1 col +
      u.x2 * colVal isAlt 2 col + u.x3 * colVal isAlt 3 col + u.x4 * colVal isAlt 4 col) :=
    Nat.dvd_of_mod_eq_zero h
  have hz : ((u.x0 * colVal isAlt 0 col + u.x1 * colVal isAlt 1 col +
      u.x2 * colVal isAlt 2 col + u.x3 * colVal isAlt 3 col + u.x4 * colVal isAlt 4 col : Nat) : ZMod M19) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  unfold dot5Z
  simpa [Nat.cast_add, Nat.cast_mul] using hz

set_option maxHeartbeats 8000000 in
lemma det3_cramer {R : Type*} [Field R]
    {a0 b0 c0 a1 b1 c1 a2 b2 c2 ck cl cm : R}
    (h0 : a0 * ck + b0 * cl + c0 * cm = 0)
    (h1 : a1 * ck + b1 * cl + c1 * cm = 0)
    (h2 : a2 * ck + b2 * cl + c2 * cm = 0)
    (hdet : a0 * (b1 * c2 - b2 * c1) + a1 * (b2 * c0 - b0 * c2) + a2 * (b0 * c1 - b1 * c0) ≠ 0) :
    ck = 0 ∧ cl = 0 ∧ cm = 0 := by
  set det := a0 * (b1 * c2 - b2 * c1) + a1 * (b2 * c0 - b0 * c2) + a2 * (b0 * c1 - b1 * c0)
  have hck : det * ck = 0 := by
    linear_combination (b1 * c2 - b2 * c1) * h0 + (b2 * c0 - b0 * c2) * h1 + (b0 * c1 - b1 * c0) * h2
  have hcl : det * cl = 0 := by
    linear_combination (c1 * a2 - c2 * a1) * h0 + (c2 * a0 - c0 * a2) * h1 + (c0 * a1 - c1 * a0) * h2
  have hcm : det * cm = 0 := by
    linear_combination (a1 * b2 - a2 * b1) * h0 + (a2 * b0 - a0 * b2) * h1 + (a0 * b1 - a1 * b0) * h2
  exact ⟨(mul_eq_zero.mp hck).resolve_left hdet,
         (mul_eq_zero.mp hcl).resolve_left hdet,
         (mul_eq_zero.mp hcm).resolve_left hdet⟩

set_option maxHeartbeats 8000000 in
lemma checkPairLoopBL_sound (sc : ShapeCache) (exc : List (Nat × Nat × Nat)) (bj shJ : Nat)
    (hasExc : Bool) (pX pY pZ qX qY qZ kPX kPY kPZ : Vec11 Nat) :
    ∀ (cur rem : Nat),
      checkPairLoopBL sc exc bj shJ hasExc pX pY pZ qX qY qZ kPX kPY kPZ cur rem = true →
      ∀ b, cur ≤ b → b < cur + rem →
        checkPairLoopBM sc exc bj shJ hasExc qX qY qZ b
          (sc.mm.get (b - bj)) (pX.get b) (pY.get b) (pZ.get b)
          (kPX.get b) (kPY.get b) (kPZ.get b) b (11 - b) = true := by
  intro cur rem
  induction rem generalizing cur with
  | zero => intro _ b h1 h2; omega
  | succ rem ih =>
    intro h b h1 h2
    rw [checkPairLoopBL] at h
    split_ifs at h with hbm_ok
    by_cases heq : b = cur
    · subst heq; exact hbm_ok
    · exact ih (cur + 1) h b (by omega) (by omega)

set_option maxHeartbeats 8000000 in
lemma checkPairLoopBM_sound (sc : ShapeCache) (exc : List (Nat × Nat × Nat)) (bj shJ : Nat)
    (hasExc : Bool) (qX qY qZ : Vec11 Nat) (bl : Nat) (mm : MultiMasks) (pXl pYl pZl kx ky kz : Nat) :
    ∀ (cur rem : Nat),
      checkPairLoopBM sc exc bj shJ hasExc qX qY qZ bl mm pXl pYl pZl kx ky kz cur rem = true →
      ∀ b, cur ≤ b → b < cur + rem →
        let qXm := qX.get b; let qYm := qY.get b; let qZm := qZ.get b
        let mYZ := fold2DC sc (pYl * qZm + sc.b2D - pZl * qYm)
        let mZX := fold2DC sc (pZl * qXm + sc.b2D - pXl * qZm)
        let mXY := fold2DC sc (pXl * qYm + sc.b2D - pYl * qXm)
        let reqBase := if bl == b then mm.reqEQ else mm.reqLT
        let req0 := (reqBase >>> shJ) <<< shJ
        let req := if hasExc then clearExcMulti mm.b19 req0 exc bj bl b else req0
        req = 0 ∨ checkMulti3D mm (kx * mYZ + ky * mZX + kz * mXY) req = true := by
  intro cur rem
  induction rem generalizing cur with
  | zero => intro _ b h1 h2; omega
  | succ rem ih =>
    intro h b h1 h2
    rw [checkPairLoopBM] at h
    dsimp only at h
    set reqCur := if hasExc = true then
      clearExcMulti mm.b19 ((if (bl == cur) = true then mm.reqEQ else mm.reqLT) >>> shJ <<< shJ) exc bj bl cur
      else (if (bl == cur) = true then mm.reqEQ else mm.reqLT) >>> shJ <<< shJ
    by_cases hreq0 : reqCur = 0
    · simp only [hreq0, beq_self_eq_true, ↓reduceIte] at h
      by_cases heq : b = cur
      · subst heq; left; exact hreq0
      · exact ih (cur + 1) h b (by omega) (by omega)
    · have hne : (reqCur == 0) = false := beq_false_of_ne hreq0
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hcm3 : checkMulti3D mm
          (kx * fold2DC sc (pYl * qZ.get cur + sc.b2D - pZl * qY.get cur) +
           ky * fold2DC sc (pZl * qX.get cur + sc.b2D - pXl * qZ.get cur) +
           kz * fold2DC sc (pXl * qY.get cur + sc.b2D - pYl * qX.get cur)) reqCur = true
      · simp only [hcm3, ↓reduceIte] at h
        by_cases heq : b = cur
        · subst heq; right; exact hcm3
        · exact ih (cur + 1) h b (by omega) (by omega)
      · simp only [hcm3, ↓reduceIte] at h; cases h

set_option maxHeartbeats 8000000 in
lemma checkPair_sound (isAlt : Bool) (i j : Nat) (exc : List (Nat × Nat × Nat))
    (hi : i < 176) (hj : j < 176)
    (hexc : ∀ t ∈ exc, j < t.1)
    (hchk : checkPair mkShapeCache (mkMatTables isAlt) i j exc = true)
    (k l m : Nat) (hjk : j < k) (hkl : k < l) (hlm : l < m) (hm : m < 176)
    (hnot : (k, l, m) ∉ exc) :
    ∀ ci cj ck cl cm : ZMod M19,
      (∀ r < 5,
        ci * (colVal isAlt r i : ZMod M19) +
        cj * (colVal isAlt r j : ZMod M19) +
        ck * (colVal isAlt r k : ZMod M19) +
        cl * (colVal isAlt r l : ZMod M19) +
        cm * (colVal isAlt r m : ZMod M19) = 0) →
      ci = 0 ∧ cj = 0 ∧ ck = 0 ∧ cl = 0 ∧ cm = 0 := by
  haveI : Fact (Nat.Prime M19) := ⟨M19_prime⟩
  unfold checkPair at hchk
  dsimp only at hchk
  have hisAlt : (mkMatTables isAlt).isAlt = isAlt := rfl
  rw [hisAlt] at hchk
  set vi := Vec5.ofFn (fun r => colVal isAlt r i)
  set vj := Vec5.ofFn (fun r => colVal isAlt r j)
  cases hns : nullspace2x5 vi vj with
  | none => rw [hns] at hchk; simp at hchk
  | some triple =>
    rcases triple with ⟨u0, u1, u2⟩
    rw [hns] at hchk
    dsimp only at hchk
    split_ifs at hchk with hdots
    obtain ⟨⟨hu00, hu01, hu02, hu03, hu04⟩, ⟨hu10, hu11, hu12, hu13, hu14⟩,
            ⟨hu20, hu21, hu22, hu23, hu24⟩, hindep⟩ := nullspace2x5_spec hns
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at hdots
    have hdot_u0i : dot5Z isAlt u0 i = 0 := dot5_eq_zero_zmod hdots.1.1.1.1.1
    have hdot_u1i : dot5Z isAlt u1 i = 0 := dot5_eq_zero_zmod hdots.1.1.1.1.2
    have hdot_u2i : dot5Z isAlt u2 i = 0 := dot5_eq_zero_zmod hdots.1.1.1.2
    have hdot_u0j : dot5Z isAlt u0 j = 0 := dot5_eq_zero_zmod hdots.1.1.2
    have hdot_u1j : dot5Z isAlt u1 j = 0 := dot5_eq_zero_zmod hdots.1.2
    have hdot_u2j : dot5Z isAlt u2 j = 0 := dot5_eq_zero_zmod hdots.2
    set bj := j / 16
    set dj := j % 16
    set bk := k / 16
    set dk := k % 16
    set bl := l / 16
    set dl := l % 16
    set bm := m / 16
    set dm := m % 16
    have hbj_lt : bj < 11 := by omega
    have hbl_lt : bl < 11 := by omega
    have hbm_lt : bm < 11 := by omega
    have hbj_bk : bj ≤ bk := by omega
    have hbk_bl : bk ≤ bl := by omega
    have hbl_bm : bl ≤ bm := by omega
    have hdk_lt : dk < 16 := by omega
    have hdl_lt : dl < 16 := by omega
    have hdm_lt : dm < 16 := by omega
    set shJ := 40 * 256 * (dj + 1)
    set mk11 := fun (arr : Vec11 RowBlocks) (u : Vec5) (mask : Nat) =>
      Vec11.ofFn (fun b => if b < bj then 0 else linCombBlock u (arr.get b) mask)
    set pX := mk11 (mkMatTables isAlt).pb u0 mkShapeCache.m19_p
    set pY := mk11 (mkMatTables isAlt).pb u1 mkShapeCache.m19_p
    set pZ := mk11 (mkMatTables isAlt).pb u2 mkShapeCache.m19_p
    set qX := mk11 (mkMatTables isAlt).qb u0 mkShapeCache.m19_q
    set qY := mk11 (mkMatTables isAlt).qb u1 mkShapeCache.m19_q
    set qZ := mk11 (mkMatTables isAlt).qb u2 mkShapeCache.m19_q
    set kPX := buildKPrefix (mkMatTables isAlt).kb u0 mkShapeCache.m19_k bj
    set kPY := buildKPrefix (mkMatTables isAlt).kb u1 mkShapeCache.m19_k bj
    set kPZ := buildKPrefix (mkMatTables isAlt).kb u2 mkShapeCache.m19_k bj
    set hasExc := match exc with | [] => false | _ => true
    have hbm_true := checkPairLoopBL_sound mkShapeCache exc bj shJ hasExc pX pY pZ qX qY qZ kPX kPY kPZ
      bj (11 - bj) hchk bl (by omega) (by omega)
    have hbm_res := checkPairLoopBM_sound mkShapeCache exc bj shJ hasExc qX qY qZ bl
      (mkShapeCache.mm.get (bl - bj)) (pX.get bl) (pY.get bl) (pZ.get bl)
      (kPX.get bl) (kPY.get bl) (kPZ.get bl) bl (11 - bl) hbm_true bm (by omega) (by omega)
    dsimp only at hbm_res
    set cnt := bl - bj
    set laneIdx := 4096 * (bk - bj) + 256 * dk + 16 * dl + dm
    have hlane_lt : laneIdx < (cnt + 1) * 4096 := by unfold laneIdx cnt; omega
    have hcnt_lt : cnt < 11 := by omega
    have hmm_eq : mkShapeCache.mm.get cnt = mkMultiMasks cnt :=
      vec11_ofFn_get mkMultiMasks hcnt_lt
    have hreqBase_bit : Nat.testBit (if bl == bm then (mkShapeCache.mm.get cnt).reqEQ else (mkShapeCache.mm.get cnt).reqLT)
        (40 * laneIdx + 19) = true := by
      have hkl' : 16 * bk + dk < 16 * bl + dl := by omega
      have hlm' : 16 * bl + dl < 16 * bm + dm := by omega
      exact reqBase_testBit bj bk bl bm dk dl dm hbj_bk hbk_bl hbl_bm hbm_lt hdk_lt hdl_lt hdm_lt hkl' hlm'
    have hshJ_le : shJ ≤ 40 * laneIdx + 19 := by
      unfold shJ laneIdx
      by_cases hbk_eq : bk = bj
      · have hdj_dk : dj < dk := by omega
        omega
      · have : 1 ≤ bk - bj := by omega
        omega
    have hreq0_bit : Nat.testBit (((if bl == bm then (mkShapeCache.mm.get cnt).reqEQ else (mkShapeCache.mm.get cnt).reqLT) >>> shJ) <<< shJ)
        (40 * laneIdx + 19) = true := by
      rw [testBit_shr_shl hshJ_le]; exact hreqBase_bit
    set req0 := ((if bl == bm then (mkShapeCache.mm.get cnt).reqEQ else (mkShapeCache.mm.get cnt).reqLT) >>> shJ) <<< shJ
    set req := if hasExc then clearExcMulti (mkShapeCache.mm.get cnt).b19 req0 exc bj bl bm else req0
    have hreq_bit : Nat.testBit req (40 * laneIdx + 19) = true := by
      dsimp only [req]
      split_ifs
      · rw [hmm_eq]
        have hb19_bit := testBit_b19_multi hlane_lt
        have hexc_bj : ∀ t ∈ exc, bj ≤ t.1 / 16 := fun t ht => by have := hexc t ht; omega
        have hce := clearExcMulti_testBit (mkMultiMasks cnt).b19 req0 exc bj bl bm k l m hbj_bk rfl rfl hexc_bj hnot hb19_bit hreq0_bit
        exact hce
      · exact hreq0_bit
    have hreq_ne0 : req ≠ 0 := by
      intro hz; rw [hz] at hreq_bit; simp at hreq_bit
    have hcm3_ok : checkMulti3D (mkMultiMasks cnt)
        (kPX.get bl * fold2DC mkShapeCache (pY.get bl * qZ.get bm + mkShapeCache.b2D - pZ.get bl * qY.get bm) +
         kPY.get bl * fold2DC mkShapeCache (pZ.get bl * qX.get bm + mkShapeCache.b2D - pX.get bl * qZ.get bm) +
         kPZ.get bl * fold2DC mkShapeCache (pX.get bl * qY.get bm + mkShapeCache.b2D - pY.get bl * qX.get bm)) req = true := by
      rw [← hmm_eq]
      exact hbm_res.resolve_left hreq_ne0
    have hmk_get : ∀ (arr : Vec11 RowBlocks) (u : Vec5) (mask b : Nat), b < 11 → bj ≤ b →
        (mk11 arr u mask).get b = linCombBlock u (arr.get b) mask := fun arr u mask b hb hleb => by
      have hnl : ¬ (b < bj) := by omega
      have h1 := vec11_ofFn_get (fun x => if x < bj then 0 else linCombBlock u (arr.get x) mask) hb
      simp only [hnl, ↓reduceIte] at h1
      exact h1
    have hpb_get : ∀ b < 11, (mkMatTables isAlt).pb.get b = mkRowBlocks isAlt b 640 := fun b hb =>
      vec11_ofFn_get (fun x => mkRowBlocks isAlt x 640) hb
    have hqb_get : ∀ b < 11, (mkMatTables isAlt).qb.get b = mkRowBlocks isAlt b 40 := fun b hb =>
      vec11_ofFn_get (fun x => mkRowBlocks isAlt x 40) hb
    obtain ⟨fpX, hpX_p, hpX_s⟩ := linCombBlock_spec isAlt u0 bl 640 hbl_lt (by omega) hu00 hu01 hu02 hu03 hu04
    obtain ⟨fpY, hpY_p, hpY_s⟩ := linCombBlock_spec isAlt u1 bl 640 hbl_lt (by omega) hu10 hu11 hu12 hu13 hu14
    obtain ⟨fpZ, hpZ_p, hpZ_s⟩ := linCombBlock_spec isAlt u2 bl 640 hbl_lt (by omega) hu20 hu21 hu22 hu23 hu24
    obtain ⟨fqX, hqX_p, hqX_s⟩ := linCombBlock_spec isAlt u0 bm 40 hbm_lt (by omega) hu00 hu01 hu02 hu03 hu04
    obtain ⟨fqY, hqY_p, hqY_s⟩ := linCombBlock_spec isAlt u1 bm 40 hbm_lt (by omega) hu10 hu11 hu12 hu13 hu14
    obtain ⟨fqZ, hqZ_p, hqZ_s⟩ := linCombBlock_spec isAlt u2 bm 40 hbm_lt (by omega) hu20 hu21 hu22 hu23 hu24
    rw [← hpb_get bl hbl_lt] at hpX_p hpY_p hpZ_p
    rw [← hqb_get bm hbm_lt] at hqX_p hqY_p hqZ_p
    have hpX_eq : pX.get bl = linCombBlock u0 ((mkMatTables isAlt).pb.get bl) mkShapeCache.m19_p := hmk_get _ _ _ bl hbl_lt (by omega)
    have hpY_eq : pY.get bl = linCombBlock u1 ((mkMatTables isAlt).pb.get bl) mkShapeCache.m19_p := hmk_get _ _ _ bl hbl_lt (by omega)
    have hpZ_eq : pZ.get bl = linCombBlock u2 ((mkMatTables isAlt).pb.get bl) mkShapeCache.m19_p := hmk_get _ _ _ bl hbl_lt (by omega)
    have hqX_eq : qX.get bm = linCombBlock u0 ((mkMatTables isAlt).qb.get bm) mkShapeCache.m19_q := hmk_get _ _ _ bm hbm_lt (by omega)
    have hqY_eq : qY.get bm = linCombBlock u1 ((mkMatTables isAlt).qb.get bm) mkShapeCache.m19_q := hmk_get _ _ _ bm hbm_lt (by omega)
    have hqZ_eq : qZ.get bm = linCombBlock u2 ((mkMatTables isAlt).qb.get bm) mkShapeCache.m19_q := hmk_get _ _ _ bm hbm_lt (by omega)
    have hm19p : mkShapeCache.m19_p = rep2 4 M19 640 := rfl
    have hm19q : mkShapeCache.m19_q = rep2 4 M19 40 := rfl
    rw [hm19p] at hpX_eq hpY_eq hpZ_eq
    rw [hm19q] at hqX_eq hqY_eq hqZ_eq
    rw [← hpX_eq] at hpX_p; rw [← hpY_eq] at hpY_p; rw [← hpZ_eq] at hpZ_p
    rw [← hqX_eq] at hqX_p; rw [← hqY_eq] at hqY_p; rw [← hqZ_eq] at hqZ_p
    obtain ⟨fmYZ, hmYZ_p, hmYZ_s⟩ := fold2DC_spec hpY_p hpZ_p hqZ_p hqY_p
      (fun t ht => (hpY_s t ht).1) (fun t ht => (hpZ_s t ht).1) (fun t ht => (hqZ_s t ht).1) (fun t ht => (hqY_s t ht).1)
    obtain ⟨fmZX, hmZX_p, hmZX_s⟩ := fold2DC_spec hpZ_p hpX_p hqX_p hqZ_p
      (fun t ht => (hpZ_s t ht).1) (fun t ht => (hpX_s t ht).1) (fun t ht => (hqX_s t ht).1) (fun t ht => (hqZ_s t ht).1)
    obtain ⟨fmXY, hmXY_p, hmXY_s⟩ := fold2DC_spec hpX_p hpY_p hqY_p hqX_p
      (fun t ht => (hpX_s t ht).1) (fun t ht => (hpY_s t ht).1) (fun t ht => (hqY_s t ht).1) (fun t ht => (hqX_s t ht).1)
    obtain ⟨fkX, hkX_s, hkX_p⟩ := buildKPrefix_spec isAlt u0 bj hu00 hu01 hu02 hu03 hu04 hbj_lt
    obtain ⟨fkY, hkY_s, hkY_p⟩ := buildKPrefix_spec isAlt u1 bj hu10 hu11 hu12 hu13 hu14 hbj_lt
    obtain ⟨fkZ, hkZ_s, hkZ_p⟩ := buildKPrefix_spec isAlt u2 bj hu20 hu21 hu22 hu23 hu24 hbj_lt
    have hkX_bl := hkX_p bl (by omega) hbl_lt
    have hkY_bl := hkY_p bl (by omega) hbl_lt
    have hkZ_bl := hkZ_p bl (by omega) hbl_lt
    have hlen_eq : 16 * (bl + 1 - bj) = 16 * (cnt + 1) := by unfold cnt; omega
    have hw_eq : (10240 : Nat) = 40 * 256 := rfl
    rw [hlen_eq, hw_eq] at hkX_bl hkY_bl hkZ_bl
    have h40 : (0 : Nat) < 40 := by omega
    have h256 : (0 : Nat) < 256 := by omega
    have hmul_b : ∀ (a b : Nat), a ≤ M19 → b ≤ M19 → a * b < 2 ^ 38 := fun a b ha hb =>
      lt_of_le_of_lt (Nat.mul_le_mul ha hb) (by decide)
    have hk_le : ∀ (f : Nat → Nat), (∀ s < 176, f s ≤ M19) → ∀ a < 16 * (cnt + 1), f (16 * bj + a) ≤ M19 :=
      fun f hf a ha => hf (16 * bj + a) (by unfold cnt at ha; omega)
    have hm_le : ∀ (f : Nat → Nat), (∀ dl' < 16, ∀ dm' < 16, f (16 * dl' + dm') ≤ M19) → ∀ b < 256, f b ≤ M19 :=
      fun f hf b hb => by
        have := hf (b / 16) (by omega) (b % 16) (by omega)
        rwa [Nat.div_add_mod b 16] at this
    have hX_prod := isPacked_kronMul h40 h256 hkX_bl hmYZ_p (fun a ha b hb =>
      lt_trans (hmul_b _ _ (hk_le fkX (fun s hs => (hkX_s s hs).1) a ha) (hm_le fmYZ (fun x hx y hy => (hmYZ_s x hx y hy).1) b hb)) (by decide))
    have hY_prod := isPacked_kronMul h40 h256 hkY_bl hmZX_p (fun a ha b hb =>
      lt_trans (hmul_b _ _ (hk_le fkY (fun s hs => (hkY_s s hs).1) a ha) (hm_le fmZX (fun x hx y hy => (hmZX_s x hx y hy).1) b hb)) (by decide))
    have hZ_prod := isPacked_kronMul h40 h256 hkZ_bl hmXY_p (fun a ha b hb =>
      lt_trans (hmul_b _ _ (hk_le fkZ (fun s hs => (hkZ_s s hs).1) a ha) (hm_le fmXY (fun x hx y hy => (hmXY_s x hx y hy).1) b hb)) (by decide))
    have hXY_sum := isPacked_add h40 hX_prod hY_prod (fun t ht => by
      have ha : t / 256 < 16 * (cnt + 1) := by omega
      have hb : t % 256 < 256 := by omega
      have h1 := hmul_b _ _ (hk_le fkX (fun s hs => (hkX_s s hs).1) _ ha) (hm_le fmYZ (fun x hx y hy => (hmYZ_s x hx y hy).1) _ hb)
      have h2 := hmul_b _ _ (hk_le fkY (fun s hs => (hkY_s s hs).1) _ ha) (hm_le fmZX (fun x hx y hy => (hmZX_s x hx y hy).1) _ hb)
      omega)
    have hXYZ_sum := isPacked_add h40 hXY_sum hZ_prod (fun t ht => by
      have ha : t / 256 < 16 * (cnt + 1) := by omega
      have hb : t % 256 < 256 := by omega
      have h1 := hmul_b _ _ (hk_le fkX (fun s hs => (hkX_s s hs).1) _ ha) (hm_le fmYZ (fun x hx y hy => (hmYZ_s x hx y hy).1) _ hb)
      have h2 := hmul_b _ _ (hk_le fkY (fun s hs => (hkY_s s hs).1) _ ha) (hm_le fmZX (fun x hx y hy => (hmZX_s x hx y hy).1) _ hb)
      have h3 := hmul_b _ _ (hk_le fkZ (fun s hs => (hkZ_s s hs).1) _ ha) (hm_le fmXY (fun x hx y hy => (hmXY_s x hx y hy).1) _ hb)
      omega)
    have hN_eq : 16 * (cnt + 1) * 256 = (cnt + 1) * 4096 := by ring
    rw [hN_eq] at hXYZ_sum
    have hD_ne0 := checkMulti3D_sound hXYZ_sum (fun t ht => by
      have ha : t / 256 < 16 * (cnt + 1) := by omega
      have hb : t % 256 < 256 := by omega
      have h1 := hmul_b _ _ (hk_le fkX (fun s hs => (hkX_s s hs).1) _ ha) (hm_le fmYZ (fun x hx y hy => (hmYZ_s x hx y hy).1) _ hb)
      have h2 := hmul_b _ _ (hk_le fkY (fun s hs => (hkY_s s hs).1) _ ha) (hm_le fmZX (fun x hx y hy => (hmZX_s x hx y hy).1) _ hb)
      have h3 := hmul_b _ _ (hk_le fkZ (fun s hs => (hkZ_s s hs).1) _ ha) (hm_le fmXY (fun x hx y hy => (hmXY_s x hx y hy).1) _ hb)
      omega) hcm3_ok hlane_lt hreq_bit
    have hD_z_ne0 : ((fkX (16 * bj + laneIdx / 256) * fmYZ (laneIdx % 256) +
        fkY (16 * bj + laneIdx / 256) * fmZX (laneIdx % 256) +
        fkZ (16 * bj + laneIdx / 256) * fmXY (laneIdx % 256) : Nat) : ZMod M19) ≠ 0 := by
      intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      exact hD_ne0 (Nat.mod_eq_zero_of_dvd h0)
    have hl_div : 16 * bj + laneIdx / 256 = k := by unfold laneIdx bk dk; omega
    have hl_mod : laneIdx % 256 = 16 * dl + dm := by unfold laneIdx; omega
    have hl_eq : 16 * bl + dl = l := by unfold bl dl; omega
    have hm_eq : 16 * bm + dm = m := by unfold bm dm; omega
    rw [hl_div, hl_mod] at hD_z_ne0
    push_cast at hD_z_ne0
    rw [(hkX_s k (by omega)).2, (hkY_s k (by omega)).2, (hkZ_s k (by omega)).2,
        (hmYZ_s dl hdl_lt dm hdm_lt).2, (hmZX_s dl hdl_lt dm hdm_lt).2, (hmXY_s dl hdl_lt dm hdm_lt).2,
        (hpX_s dl hdl_lt).2, (hpY_s dl hdl_lt).2, (hpZ_s dl hdl_lt).2,
        (hqX_s dm hdm_lt).2, (hqY_s dm hdm_lt).2, (hqZ_s dm hdm_lt).2,
        hl_eq, hm_eq] at hD_z_ne0
    intro ci cj ck cl cm hrel
    have hdot_rel : ∀ u : Vec5, dot5Z isAlt u i = 0 → dot5Z isAlt u j = 0 →
        dot5Z isAlt u k * ck + dot5Z isAlt u l * cl + dot5Z isAlt u m * cm = 0 := by
      intro u hui huj
      have hr0 := hrel 0 (by omega)
      have hr1 := hrel 1 (by omega)
      have hr2 := hrel 2 (by omega)
      have hr3 := hrel 3 (by omega)
      have hr4 := hrel 4 (by omega)
      unfold dot5Z at hui huj ⊢
      linear_combination (u.x0 : ZMod M19) * hr0 + (u.x1 : ZMod M19) * hr1 +
        (u.x2 : ZMod M19) * hr2 + (u.x3 : ZMod M19) * hr3 + (u.x4 : ZMod M19) * hr4 -
        ci * hui - cj * huj
    obtain ⟨hck, hcl, hcm⟩ := det3_cramer
      (hdot_rel u0 hdot_u0i hdot_u0j)
      (hdot_rel u1 hdot_u1i hdot_u1j)
      (hdot_rel u2 hdot_u2i hdot_u2j)
      hD_z_ne0
    have hij_rel : ∀ r < 5, ci * (vi.get r : ZMod M19) + cj * (vj.get r : ZMod M19) = 0 := by
      intro r hr
      have h1 := hrel r hr
      rw [hck, hcl, hcm] at h1
      have hvi : vi.get r = colVal isAlt r i := vec5_ofFn_get _ hr
      have hvj : vj.get r = colVal isAlt r j := vec5_ofFn_get _ hr
      rw [hvi, hvj]
      simpa using h1
    obtain ⟨hci, hcj⟩ := hindep ci cj hij_rel
    exact ⟨hci, hcj, hck, hcl, hcm⟩

set_option maxHeartbeats 8000000 in
lemma checkPairListGo_mem {sc : ShapeCache} {tbl : MatTables}
    {pairs : List (Nat × Nat × List (Nat × Nat × Nat))}
    (hchk : checkPairListGo sc tbl pairs = true)
    {i j : Nat} {exc : List (Nat × Nat × Nat)} (hmem : (i, j, exc) ∈ pairs) :
    checkPair sc tbl i j exc = true := by
  induction pairs with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨i', j', exc'⟩
    rw [checkPairListGo] at hchk
    split_ifs at hchk with h1
    rcases List.mem_cons.mp hmem with heq | htl
    · injection heq with h_i h_rest
      injection h_rest with h_j h_exc
      subst h_i; subst h_j; subst h_exc; exact h1
    · exact ih hchk htl

set_option maxHeartbeats 8000000 in
lemma checkPairList_sound (isAlt : Bool) (pairs : List (Nat × Nat × List (Nat × Nat × Nat)))
    (hchk : checkPairList isAlt pairs = true)
    {i j : Nat} {exc : List (Nat × Nat × Nat)} (hmem : (i, j, exc) ∈ pairs)
    (hi : i < 176) (hj : j < 176)
    (hexc : ∀ t ∈ exc, j < t.1)
    (k l m : Nat) (hjk : j < k) (hkl : k < l) (hlm : l < m) (hm : m < 176)
    (hnot : (k, l, m) ∉ exc) :
    ∀ ci cj ck cl cm : ZMod M19,
      (∀ r < 5,
        ci * (colVal isAlt r i : ZMod M19) +
        cj * (colVal isAlt r j : ZMod M19) +
        ck * (colVal isAlt r k : ZMod M19) +
        cl * (colVal isAlt r l : ZMod M19) +
        cm * (colVal isAlt r m : ZMod M19) = 0) →
      ci = 0 ∧ cj = 0 ∧ ck = 0 ∧ cl = 0 ∧ cm = 0 :=
  checkPair_sound isAlt i j exc hi hj hexc (checkPairListGo_mem hchk hmem) k l m hjk hkl hlm hm hnot

end Conjectures.TriangleLogSaving.Ok03.Sound
