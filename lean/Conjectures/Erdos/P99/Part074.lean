import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part054
import Conjectures.Erdos.P99.Part059
import Conjectures.Erdos.P99.Part060
import Conjectures.Erdos.P99.Part061
import Conjectures.Erdos.P99.Part062
import Conjectures.Erdos.P99.Part066
import Conjectures.Erdos.P99.Part067
import Conjectures.Erdos.P99.Part069
import Conjectures.Erdos.P99.Part070
import Conjectures.Erdos.P99.Part073

/-!
Port of HAClinton/erdos99-lean (v1.2.0, commit 9b6fb00edb36e2997ea757fab97ef02ad00e53ec)
Copyright 2026 Hunter Clinton. Licensed under the Apache License, Version 2.0.
Includes files from factory-ahmet-demirbas/erdos99-reduction (commit 6ac62e9, Apache-2.0),
which adapts Naveen18888/Erdos-99-Partial (commit d2bab08, Apache-2.0) and a lemma by
sanchan in lefttosolve2/open-math-agents (Apache-2.0).
Statement matches google-deepmind/formal-conjectures ErdosProblems/99 (commit 9097e2f,
Apache-2.0) and the frozen Goldbach task L-erdos-p99.
Adaptations: bundled and split for file-size and file-count limits, comments stripped,
inline FC99 defs, scoped limit options, instance fields exposed directly, root-prefixed
declarations placed at root scope, add-prefixed continuation lines joined, module-local
helper names disambiguated. Mathematical content unchanged.
-/

section -- E99Hoop.Slim.W4.CombE
namespace E99Hoop.Slim.W4.E
open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S02.Lev
open E99Hoop.Slim.W4.H
variable {n : ℕ}
set_option maxRecDepth 100000 in
theorem blk_bd {e : ℕ → ℤ} (he : ∀ y < 24, 0 ≤ e y ∧ e y < 2 ^ 42) : 0 ≤ pz 42 24 e ∧ pz 42 24 e < 2 ^ 1024 := by
  constructor
  · exact Finset.sum_nonneg fun y hy => mul_nonneg (he y (Finset.mem_range.1 hy)).1 (by positivity)
  · have h1 := abs_block fun y hy => abs_lt.2 ⟨by linarith [(he y hy).1], (he y hy).2⟩
    have h2 : (2 : ℤ) ^ 1008 ≤ 2 ^ 1024 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    exact lt_of_le_of_lt ((abs_le.1 h1).2.trans (sub_le_sub_right h2 1)) (sub_lt_self _ zero_lt_one)
set_option maxRecDepth 100000 in
theorem land_blk {x : ℕ} {G : ℤ} {e : ℕ → ℕ → ℤ} (hx : (x : ℤ) = G * 2 ^ (1024 * n) + pn n e) (he : ∀ j < n, ∀ y < 24, 0 ≤ e j y ∧ e j y < 2 ^ 42) {s c : ℕ} (hs : s + c ≤ 24) :
    ((x &&& (2 ^ (42 * s) * (2 ^ (42 * c) - 1) * rep 1024 n) : ℕ) : ℤ) = pz 1024 n fun j => 2 ^ (42 * s) * pz 42 c fun i => e j (s + i) := by
  have hb0 : ∀ j < n, 0 ≤ pz 42 24 (e j) := fun j hj => (blk_bd (he j hj)).1
  have hb1 : ∀ j < n, pz 42 24 (e j) < 2 ^ 1024 := fun j hj => (blk_bd (he j hj)).2
  have hp0 : 0 ≤ pn n e := Finset.sum_nonneg fun j hj => mul_nonneg (hb0 j (Finset.mem_range.1 hj)) (by positivity)
  have hp1 : pn n e < 2 ^ (1024 * n) := (abs_lt.1 (abs_pn fun j hj y hy => abs_lt.2 ⟨by linarith [(he j hj y hy).1], (he j hj y hy).2⟩)).2
  have hP : IsPack 1024 n (x % 2 ^ (1024 * n)) (fun j => pz 42 24 (e j)) := by
    show ((x % 2 ^ (1024 * n) : ℕ) : ℤ) = pn n e
    rw [Int.natCast_mod, Nat.cast_pow, Nat.cast_ofNat, hx, add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hp0 hp1]
  have hμ1 : 2 ^ (42 * s) * (2 ^ (42 * c) - 1) < 2 ^ 1024 := by
    calc 2 ^ (42 * s) * (2 ^ (42 * c) - 1) < 2 ^ (42 * s) * 2 ^ (42 * c) := Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (by positivity) one_pos) (by positivity)
      _ = 2 ^ (42 * (s + c)) := by rw [← pow_add]; congr 1; ring
      _ ≤ 2 ^ 1024 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hM : 2 ^ (42 * s) * (2 ^ (42 * c) - 1) * rep 1024 n < 2 ^ (1024 * n) :=
    (const_pack (w := 1024) (by norm_num) n _).lt (fun _ _ => Int.natCast_nonneg _) (fun _ _ => by exact_mod_cast hμ1)
  have h1 : x &&& (2 ^ (42 * s) * (2 ^ (42 * c) - 1) * rep 1024 n) = (x % 2 ^ (1024 * n)) &&& (2 ^ (42 * s) * (2 ^ (42 * c) - 1) * rep 1024 n) := by
    generalize 2 ^ (42 * s) * (2 ^ (42 * c) - 1) * rep 1024 n = M at hM
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_mod_two_pow]
    by_cases hi : i < 1024 * n
    · simp [hi]
    · rw [Nat.testBit_lt_two_pow (hM.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hi)))]; simp
  have h2 := H.cut_blocks (s := 0) (by norm_num) (by rw [Nat.sub_zero]; exact hμ1) hP hb0 hb1
  rw [Nat.shiftRight_zero] at h2
  unfold IsPack at h2
  rw [h1, h2]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  beta_reduce
  rw [Nat.shiftRight_zero, LPack.and_shift]
  have hpj : IsPack 42 24 (pz 42 24 (e j)).toNat (e j) := Int.toNat_of_nonneg (hb0 j hj)
  have a1 := hpj.drop (fun i hi => (he j hj i hi).1) (fun i hi => (he j hj i hi).2) s
  have a2 := a1.take (m := c) (fun i hi => (he j hj _ (by omega)).1) (fun i hi => (he j hj _ (by omega)).2) (by omega)
  unfold IsPack at a2
  rw [Nat.cast_mul, a2, Nat.cast_pow, Nat.cast_ofNat]; rfl
set_option maxRecDepth 100000 in
theorem lo_eq (n : ℕ) : (ceOf n).lo = 2 ^ (42 * 0) * (2 ^ (42 * 13) - 1) * rep 1024 n := by
  show Nat.sub (Nat.shiftLeft 1 546) 1 * repR n n = _
  rw [repR_eq, show Nat.sub (Nat.shiftLeft 1 546) 1 = 2 ^ (42 * 0) * (2 ^ (42 * 13) - 1) by decide +kernel]
set_option maxRecDepth 100000 in
theorem mi_eq (n : ℕ) : (ceOf n).mi = 2 ^ (42 * 1) * (2 ^ (42 * 11) - 1) * rep 1024 n := by
  show Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 462) 1) 42 * repR n n = _
  rw [repR_eq, show Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 462) 1) 42 = 2 ^ (42 * 1) * (2 ^ (42 * 11) - 1) by decide +kernel]
set_option maxRecDepth 100000 in
theorem hi_eq (n : ℕ) : (ceOf n).hi = 2 ^ (42 * 13) * (2 ^ (42 * 11) - 1) * rep 1024 n := by
  show Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 462) 1) 546 * repR n n = _
  rw [repR_eq, show Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 462) 1) 546 = 2 ^ (42 * 13) * (2 ^ (42 * 11) - 1) by decide +kernel]
set_option maxRecDepth 100000 in
def o11 : ℤ := pz 42 11 fun _ => 1
set_option maxRecDepth 100000 in
theorem cst_val {κ : ℕ} {t : ℤ} (h : (κ : ℤ) = t) : ((κ * repR n n : ℕ) : ℤ) = pz 1024 n fun _ => t := by
  rw [repR_eq, Nat.cast_mul, h, pz_const (by norm_num)]
set_option maxRecDepth 100000 in
theorem kp_val (n : ℕ) : (((ceOf n).kp : ℕ) : ℤ) = pz 1024 n fun _ => pz 42 24 (fun _ => 2 ^ 16) + 2 ^ 42 * (2 ^ 41 * o11) :=
  cst_val (κ := Nat.add (Nat.mul 65536 (repS 42 24)) (Nat.shiftLeft (Nat.mul 2199023255552 (repS 42 11)) 42)) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem kn_val (n : ℕ) : (((ceOf n).kn : ℕ) : ℤ) = pz 1024 n fun _ => 2 ^ 546 * (2 ^ 41 * o11) :=
  cst_val (κ := Nat.shiftLeft (Nat.mul 2199023255552 (repS 42 11)) 546) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem jp_val (n : ℕ) : (((ceOf n).jp : ℕ) : ℤ) = pz 1024 n fun _ => pz 42 24 (fun _ => 2 ^ 16) + 2 ^ 546 * (2 ^ 41 * o11) :=
  cst_val (κ := Nat.add (Nat.mul 65536 (repS 42 24)) (Nat.shiftLeft (Nat.mul 2199023255552 (repS 42 11)) 546)) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem jn_val (n : ℕ) : (((ceOf n).jn : ℕ) : ℤ) = pz 1024 n fun _ => 2 ^ 42 * (2 ^ 41 * o11) :=
  cst_val (κ := Nat.shiftLeft (Nat.mul 2199023255552 (repS 42 11)) 42) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem split13 (f : ℕ → ℤ) : pz 42 13 f = f 0 + 2 ^ 42 * pz 42 11 (fun i => f (1 + i)) + 2 ^ 504 * f 12 := by
  have hsp : ∀ a b (g : ℕ → ℤ), pz 42 (a + b) g = pz 42 a g + 2 ^ (42 * a) * pz 42 b (fun i => g (a + i)) := fun a b g => by
    simp only [pz, Finset.sum_range_add, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_add, pow_add]; ring
  rw [show (13 : ℕ) = 12 + 1 by rfl, hsp 12 1, show (12 : ℕ) = 1 + 11 by rfl, hsp 1 11]
  simp only [pz, Finset.sum_range_one, mul_zero, pow_zero, mul_one, add_zero]
set_option maxRecDepth 100000 in
theorem split24 (f : ℕ → ℤ) : pz 42 24 f = f 0 + 2 ^ 42 * pz 42 11 (fun i => f (1 + i)) + 2 ^ 504 * f 12 + 2 ^ 546 * pz 42 11 (fun i => f (13 + i)) := by
  have hsp : ∀ a b (g : ℕ → ℤ), pz 42 (a + b) g = pz 42 a g + 2 ^ (42 * a) * pz 42 b (fun i => g (a + i)) := fun a b g => by
    simp only [pz, Finset.sum_range_add, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_add, pow_add]; ring
  rw [show (24 : ℕ) = 13 + 11 by rfl, hsp 13 11, split13]
set_option maxRecDepth 100000 in
theorem c11 (c : ℤ) (g : ℕ → ℤ) : pz 42 11 (fun i => c + g i) = c * o11 + pz 42 11 g := by
  rw [pz_add]; congr 1
  rw [o11, ← pz_smul]; exact pz_congr fun _ _ => by ring
set_option maxRecDepth 100000 in
theorem blk_eq {a b r : ℕ → ℤ} {σ : ℤ} (h0 : r 0 = a 0) (h12 : r 12 = a 12) (h1 : ∀ y < 11, r (1 + y) = a (1 + y) + σ * b (13 + y)) (h2 : ∀ y < 11, r (13 + y) = a (1 + y) - σ * b (13 + y)) :
    pz 42 24 (fun l => 2 ^ 41 + 2 ^ 16 + r l) = pz 42 13 (fun l => 2 ^ 41 + a l) + 2 ^ 504 * (2 ^ 42 * pz 42 11 fun i => 2 ^ 41 + a (1 + i)) + pz 42 24 (fun _ => 2 ^ 16) +
      σ * (2 ^ 42 * (pz 42 11 fun i => 2 ^ 41 + b (13 + i)) - 2 ^ 546 * (pz 42 11 fun i => 2 ^ 41 + b (13 + i))) - σ * (2 ^ 42 * (2 ^ 41 * o11) - 2 ^ 546 * (2 ^ 41 * o11)) := by
  rw [split24, split13, split24 (fun _ => 2 ^ 16)]
  have e1 : pz 42 11 (fun i => 2 ^ 41 + 2 ^ 16 + r (1 + i)) = (2 ^ 41 + 2 ^ 16) * o11 + (pz 42 11 (fun i => a (1 + i)) + σ * pz 42 11 (fun i => b (13 + i))) := by
    rw [c11, ← pz_smul, ← pz_add]; exact congrArg _ (pz_congr h1)
  have e2 : pz 42 11 (fun i => 2 ^ 41 + 2 ^ 16 + r (13 + i)) = (2 ^ 41 + 2 ^ 16) * o11 + (pz 42 11 (fun i => a (1 + i)) - σ * pz 42 11 (fun i => b (13 + i))) := by
    rw [c11, ← pz_smul, ← pz_sub]; exact congrArg _ (pz_congr h2)
  have e3 : pz 42 11 (fun _ => (2 : ℤ) ^ 16) = 2 ^ 16 * o11 := by rw [o11, ← pz_smul]; exact pz_congr fun _ _ => by ring
  beta_reduce
  rw [e1, e2, e3, c11, c11, h0, h12]
  rw [show (2 : ℤ) ^ 546 = 2 ^ 504 * 2 ^ 42 by rw [← pow_add]]
  ring
section Comb
variable {U W : ℕ} {G G' : ℤ} {a b r : ℕ → ℕ → ℤ}
set_option maxRecDepth 100000 in
theorem bias_bd {a : ℕ → ℕ → ℤ} (ha : ∀ j < n, ∀ l < 24, |a j l| ≤ 2 ^ 40) : ∀ j < n, ∀ l < 24, 0 ≤ 2 ^ 41 + a j l ∧ 2 ^ 41 + a j l < 2 ^ 42 := fun j hj l hl => by
  have h := abs_le.1 (ha j hj l hl)
  constructor <;> linarith [h.1, h.2]
set_option maxRecDepth 100000 in
theorem hi_half {x : ℕ} {G : ℤ} {b : ℕ → ℕ → ℤ} (hx : (x : ℤ) = G * 2 ^ (1024 * n) + pn n (fun j l => 2 ^ 41 + b j l)) (hb : ∀ j < n, ∀ l < 24, |b j l| ≤ 2 ^ 40) :
    ((x &&& (ceOf n).hi : ℕ) : ℤ) = pz 1024 n (fun j => 2 ^ 546 * pz 42 11 fun i => 2 ^ 41 + b j (13 + i)) ∧
      (((x &&& (ceOf n).hi) >>> 504 : ℕ) : ℤ) = pz 1024 n (fun j => 2 ^ 42 * pz 42 11 fun i => 2 ^ 41 + b j (13 + i)) := by
  have hB := bias_bd hb
  have p := land_blk hx hB (s := 13) (c := 11) (by norm_num)
  rw [← hi_eq] at p
  refine ⟨p, ?_⟩
  have hT0 : 0 ≤ pz 1024 n (fun j => 2 ^ 42 * pz 42 11 fun i => 2 ^ 41 + b j (13 + i)) := Finset.sum_nonneg fun j hj => mul_nonneg (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i hi => mul_nonneg (hB j (Finset.mem_range.1 hj) _ (by have := Finset.mem_range.1 hi; omega)).1 (by positivity))) (by positivity)
  obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le hT0
  have h : (x &&& (ceOf n).hi) = 2 ^ 504 * t := by
    have h' : ((x &&& (ceOf n).hi : ℕ) : ℤ) = ((2 ^ 504 * t : ℕ) : ℤ) := by
      rw [p, Nat.cast_mul, ← ht, Nat.cast_pow, Nat.cast_ofNat, ← pz_smul]
      exact pz_congr fun j _ => by
        rw [← mul_assoc, ← pow_add]
    exact_mod_cast h'
  rw [h, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (by positivity), ht]
set_option maxRecDepth 100000 in
theorem sub_val {x A B C K H k : ℕ} {t : ℤ} (e : x = A + B * 2 ^ 504 + C + K - (H + k)) (h : (A : ℤ) + (B : ℤ) * (2 : ℤ) ^ 504 + (C : ℤ) + (K : ℤ) - ((H : ℤ) + (k : ℤ)) = t) (h0 : 0 ≤ t) :
    (x : ℤ) = t := by
  have c1 : ((A + B * 2 ^ 504 + C + K : ℕ) : ℤ) = (A : ℤ) + (B : ℤ) * (2 : ℤ) ^ 504 + (C : ℤ) + (K : ℤ) := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have c2 : ((H + k : ℕ) : ℤ) = (H : ℤ) + (k : ℤ) := Nat.cast_add _ _
  have hle : H + k ≤ A + B * 2 ^ 504 + C + K := by
    have h1 : ((H + k : ℕ) : ℤ) ≤ ((A + B * 2 ^ 504 + C + K : ℕ) : ℤ) := by rw [c1, c2]; linarith
    exact_mod_cast h1
  rw [e, Nat.cast_sub hle, c1, c2, h]
set_option maxRecDepth 100000 in
theorem lanes_nonneg (hr : ∀ j < n, ∀ l < 24, |r j l| ≤ 2 ^ 40) : 0 ≤ pn n fun j l => 2 ^ 41 + 2 ^ 16 + r j l := by
  have h2 : ∀ (w m : ℕ) (f : ℕ → ℤ), (∀ i < m, 0 ≤ f i) → 0 ≤ pz w m f := fun w m f h =>
    Finset.sum_nonneg fun i hi => mul_nonneg (h i (Finset.mem_range.1 hi)) (pow_nonneg (by norm_num) _)
  refine h2 1024 n _ fun j hj => h2 42 24 _ fun l hl => ?_
  have h := abs_le.1 (hr j hj l hl)
  show (0 : ℤ) ≤ 2 ^ 41 + 2 ^ 16 + r j l
  linarith [h.1]
set_option maxRecDepth 100000 in
theorem reE_val (hU : (U : ℤ) = G * 2 ^ (1024 * n) + pn n (fun j l => 2 ^ 41 + a j l)) (hW : (W : ℤ) = G' * 2 ^ (1024 * n) + pn n (fun j l => 2 ^ 41 + b j l))
    (ha : ∀ j < n, ∀ l < 24, |a j l| ≤ 2 ^ 40) (hb : ∀ j < n, ∀ l < 24, |b j l| ≤ 2 ^ 40) (hr : ∀ j < n, ∀ l < 24, |r j l| ≤ 2 ^ 40)
    (h0 : ∀ j < n, r j 0 = a j 0 ∧ r j 12 = a j 12) (h1 : ∀ j < n, ∀ y < 11, r j (1 + y) = a j (1 + y) - b j (13 + y) ∧ r j (13 + y) = a j (1 + y) + b j (13 + y)) :
    ((reE (ceOf n) U W : ℕ) : ℤ) = pn n fun j l => 2 ^ 41 + 2 ^ 16 + r j l := by
  have p1 := land_blk hU (bias_bd ha) (s := 0) (c := 13) (by norm_num)
  have p2 := land_blk hU (bias_bd ha) (s := 1) (c := 11) (by norm_num)
  rw [← lo_eq] at p1
  rw [← mi_eq] at p2
  obtain ⟨p3, p4⟩ := hi_half hW hb
  have key : ((U &&& (ceOf n).lo : ℕ) : ℤ) + ((U &&& (ceOf n).mi : ℕ) : ℤ) * (2 : ℤ) ^ 504 + ((W &&& (ceOf n).hi : ℕ) : ℤ) + (((ceOf n).kp : ℕ) : ℤ) -
      ((((W &&& (ceOf n).hi) >>> 504 : ℕ) : ℤ) + (((ceOf n).kn : ℕ) : ℤ)) = pn n fun j l => 2 ^ 41 + 2 ^ 16 + r j l := by
    rw [p1, p2, p3, p4, kp_val, kn_val, mul_comm (pz 1024 n _) (2 ^ 504), ← pz_smul, ← pz_add, ← pz_add, ← pz_add, ← pz_add, ← pz_sub]
    refine pz_congr fun j hj => ?_
    rw [blk_eq (a := a j) (b := b j) (r := r j) (σ := -1) (h0 j hj).1 (h0 j hj).2 (fun y hy => by rw [(h1 j hj y hy).1]; ring) (fun y hy => by rw [(h1 j hj y hy).2]; ring)]
    simp only [Nat.zero_add, mul_zero, pow_zero, one_mul, mul_one]
    ring
  have h0' := lanes_nonneg hr
  have e : reE (ceOf n) U W = ((U &&& (ceOf n).lo) + (U &&& (ceOf n).mi) <<< 504 + (W &&& (ceOf n).hi) + (ceOf n).kp) - ((W &&& (ceOf n).hi) >>> 504 + (ceOf n).kn) := rfl
  rw [Nat.shiftLeft_eq] at e
  exact sub_val e key h0'
set_option maxRecDepth 100000 in
theorem imE_val (hU : (U : ℤ) = G * 2 ^ (1024 * n) + pn n (fun j l => 2 ^ 41 + a j l)) (hW : (W : ℤ) = G' * 2 ^ (1024 * n) + pn n (fun j l => 2 ^ 41 + b j l))
    (ha : ∀ j < n, ∀ l < 24, |a j l| ≤ 2 ^ 40) (hb : ∀ j < n, ∀ l < 24, |b j l| ≤ 2 ^ 40) (hr : ∀ j < n, ∀ l < 24, |r j l| ≤ 2 ^ 40)
    (h0 : ∀ j < n, r j 0 = b j 0 ∧ r j 12 = b j 12) (h1 : ∀ j < n, ∀ y < 11, r j (1 + y) = b j (1 + y) + a j (13 + y) ∧ r j (13 + y) = b j (1 + y) - a j (13 + y)) :
    ((imE (ceOf n) U W : ℕ) : ℤ) = pn n fun j l => 2 ^ 41 + 2 ^ 16 + r j l := by
  have p1 := land_blk hW (bias_bd hb) (s := 0) (c := 13) (by norm_num)
  have p2 := land_blk hW (bias_bd hb) (s := 1) (c := 11) (by norm_num)
  rw [← lo_eq] at p1
  rw [← mi_eq] at p2
  obtain ⟨p3, p4⟩ := hi_half hU ha
  have key : ((W &&& (ceOf n).lo : ℕ) : ℤ) + ((W &&& (ceOf n).mi : ℕ) : ℤ) * (2 : ℤ) ^ 504 + (((U &&& (ceOf n).hi) >>> 504 : ℕ) : ℤ) + (((ceOf n).jp : ℕ) : ℤ) -
      (((U &&& (ceOf n).hi : ℕ) : ℤ) + (((ceOf n).jn : ℕ) : ℤ)) = pn n fun j l => 2 ^ 41 + 2 ^ 16 + r j l := by
    rw [p1, p2, p3, p4, jp_val, jn_val, mul_comm (pz 1024 n _) (2 ^ 504), ← pz_smul, ← pz_add, ← pz_add, ← pz_add, ← pz_add, ← pz_sub]
    refine pz_congr fun j hj => ?_
    rw [blk_eq (a := b j) (b := a j) (r := r j) (σ := 1) (h0 j hj).1 (h0 j hj).2 (fun y hy => by rw [(h1 j hj y hy).1]; ring) (fun y hy => by rw [(h1 j hj y hy).2]; ring)]
    simp only [Nat.zero_add, mul_zero, pow_zero, one_mul, mul_one]
    ring
  have h0' := lanes_nonneg hr
  have e : imE (ceOf n) U W = ((W &&& (ceOf n).lo) + (W &&& (ceOf n).mi) <<< 504 + (U &&& (ceOf n).hi) >>> 504 + (ceOf n).jp) - ((U &&& (ceOf n).hi) + (ceOf n).jn) := rfl
  rw [Nat.shiftLeft_eq] at e
  exact sub_val e key h0'
end Comb
set_option maxRecDepth 100000 in
theorem kf_val (hn : 0 < n) {g : ℕ} (hg : 1 ≤ g) : (((cmD n).kf g : ℕ) : ℤ) = g * 2 ^ (1024 * n) - 2 ^ 24 * ((rep 42 24 : ℕ) * (rep 1024 n : ℕ)) := by
  have hR := rep1024 n
  have e1 : (cmD n).kf g = g * 2 ^ (1024 * n) - 16777216 * (rep 42 24 * rep 1024 n) := by
    show Nat.sub (Nat.mul g (Nat.shiftLeft 1 (Nat.mul 1024 n))) (Nat.mul 16777216 (Nat.mul (repS 42 24) (repR n n))) = _
    rw [repS_eq, repR_eq]
    show g * (1 <<< (1024 * n)) - 16777216 * (rep 42 24 * rep 1024 n) = _
    rw [Nat.shiftLeft_eq, one_mul]
  have hle : 16777216 * (rep 42 24 * rep 1024 n) ≤ g * 2 ^ (1024 * n) := by
    have hr : 16777216 * rep 42 24 ≤ 2 ^ 1024 - 1 := by decide +kernel
    have h3 : ((16777216 * (rep 42 24 * rep 1024 n) : ℕ) : ℤ) ≤ ((g * 2 ^ (1024 * n) : ℕ) : ℤ) := by
      have h4 : ((16777216 * rep 42 24 : ℕ) : ℤ) ≤ 2 ^ 1024 - 1 := by
        have := (Nat.cast_le (α := ℤ)).2 hr
        rw [Nat.cast_sub (Nat.one_le_two_pow)] at this
        exact_mod_cast this
      have h5 : ((16777216 * rep 42 24 : ℕ) : ℤ) * (rep 1024 n : ℕ) ≤ (2 ^ 1024 - 1) * (rep 1024 n : ℕ) := mul_le_mul_of_nonneg_right h4 (Int.natCast_nonneg _)
      have h6 : (2 : ℤ) ^ (1024 * n) ≤ g * 2 ^ (1024 * n) :=
        le_mul_of_one_le_left (by positivity) (by exact_mod_cast hg)
      have h7 : ((2 : ℤ) ^ 1024 - 1) * (rep 1024 n : ℕ) = 2 ^ (1024 * n) - 1 := by rw [← hR]; ring
      push_cast at h5 ⊢
      linarith
    exact_mod_cast h3
  rw [e1, Nat.cast_sub hle]
  push_cast; ring
set_option maxRecDepth 100000 in
theorem cutE_Ge (hn : 0 < n) {g : ℕ} (hg : 1 ≤ g) {x : ℕ} {r : ℕ → ℕ → ℤ} (hr : ∀ j < n, ∀ y < 24, |r j y| ≤ 2 ^ 40) (hx : (x : ℤ) = pn n fun j l => 2 ^ 41 + 2 ^ 16 + r j l) :
    Ge n (cutE (ceOf n) (cmD n) g x) g (fun j l => (r j l + 2 ^ 16) / 2 ^ 17) (-8388608) 8388608 := by
  have he0 : ∀ j < n, ∀ y < 24, 0 ≤ 2 ^ 41 + 2 ^ 16 + r j y ∧ 2 ^ 41 + 2 ^ 16 + r j y < 2 ^ 42 := fun j hj y hy => by
    have := abs_le.1 (hr j hj y hy)
    constructor <;> linarith [this.1, this.2]
  refine ⟨?_, fun j hj y hy => ?_⟩
  · have hP : IsPack 1024 n x (fun j => pz 42 24 fun l => 2 ^ 41 + 2 ^ 16 + r j l) := hx
    have hml : (ceOf n).ml = 33554431 * rep 42 24 * rep 1024 n := by
      show Nat.mul (Nat.mul 33554431 (repS 42 24)) (repR n n) = _
      rw [repS_eq, repR_eq]; rfl
    have hm := H.cut_blocks (μ := 33554431 * rep 42 24) (s := 17) (by norm_num) (by decide +kernel) hP (fun j hj => (blk_bd (he0 j hj)).1) (fun j hj => (blk_bd (he0 j hj)).2)
    unfold IsPack at hm
    have e1 : cutE (ceOf n) (cmD n) g x = ((x >>> 17) &&& (33554431 * rep 42 24 * rep 1024 n)) + (cmD n).kf g := by
      show ((x >>> 17) &&& (ceOf n).ml) + (cmD n).kf g = _
      rw [hml]
    have hc := pn_const n (2 ^ 24)
    have e2 : ∑ j ∈ Finset.range n, (((pz 42 24 fun l => 2 ^ 41 + 2 ^ 16 + r j l).toNat >>> 17 &&& (33554431 * rep 42 24) : ℕ) : ℤ) * 2 ^ (1024 * j) =
        pn n (fun j y => (2 ^ 41 + 2 ^ 16 + r j y) / 2 ^ 17) :=
      Finset.sum_congr rfl fun j hj => by
        have hj := Finset.mem_range.1 hj
        have hp : IsPack 42 24 (pz 42 24 fun l => 2 ^ 41 + 2 ^ 16 + r j l).toNat (fun l => 2 ^ 41 + 2 ^ 16 + r j l) := Int.toNat_of_nonneg (blk_bd (he0 j hj)).1
        have h2 := hp.mask (s := 17) (m := 25) (by norm_num) (fun y hy => (he0 j hj y hy).1) (fun y hy => (he0 j hj y hy).2) (by norm_num) (fun y hy => (he0 j hj y hy).2)
        exact congrArg (· * (2 : ℤ) ^ (1024 * j)) h2
    have e3 : pn n (fun j y => (2 ^ 41 + 2 ^ 16 + r j y) / 2 ^ 17) = pn n (fun j y => (r j y + 2 ^ 16) / 2 ^ 17) + pn n (fun _ _ => 2 ^ 24) := by
      rw [← pn_add]
      refine pn_congr fun j hj y hy => ?_
      rw [show (2 : ℤ) ^ 41 + 2 ^ 16 + r j y = r j y + 2 ^ 16 + 2 ^ 24 * 2 ^ 17 by ring, Int.add_mul_ediv_right _ _ (by positivity)]
    rw [e1, Nat.cast_add, kf_val hn hg, hm, e2, e3, hc]
    ring
  · have h1 := abs_le.1 (hr j hj y hy)
    norm_num at h1 ⊢
    omega
set_option maxRecDepth 100000 in
def ylE (l : ℕ) : ℕ := if l ≤ 12 then l else 36 - l
set_option maxRecDepth 100000 in
theorem trig0 : ∀ q < 4, snv (q * 0) = 0 ∧ snv (q * 12) = 0 := by decide
set_option maxRecDepth 100000 in
theorem trig24 : ∀ q < 4, ∀ y < 11, ctv (q * (23 - y)) = ctv (q * (1 + y)) ∧ snv (q * (23 - y)) = -snv (q * (1 + y)) := by decide
variable {d : ℕ → ℕ → ℤ}
set_option maxRecDepth 100000 in
theorem rvF (g : List PairCert.Wave) (s j y : ℕ) :
    rvN d (tNG false g s) j y = gsum (fun i w => d (2 * i) j * ctv (w.q * y) + d (2 * i + 1) j * (if w.up = true then -snv (w.q * y) else snv (w.q * y))) g s := by
  rw [rvN, tNG_F]
  simp only [fN_c, fN_s, Bool.false_eq_true, if_false]
set_option maxRecDepth 100000 in
theorem rvT (g : List PairCert.Wave) (s j y : ℕ) :
    rvN d (tNG true g s) j y = gsum (fun i w => d (2 * i + 1) j * ctv (w.q * y) + d (2 * i) j * (if notB w.up = true then -snv (w.q * y) else snv (w.q * y))) g s := by
  rw [rvN, tNG_T]
  simp only [fN_c, fN_s, Bool.false_eq_true, if_false]
set_option maxRecDepth 100000 in
theorem clE_lo (w : PairCert.Wave) {l : ℕ} (h : l ≤ 12) : clE w l = ctv (w.q * l) := by unfold clE; rw [if_pos h]
set_option maxRecDepth 100000 in
theorem clE_hi (w : PairCert.Wave) (y : ℕ) : clE w (13 + y) = if w.up = true then snv (w.q * (1 + y)) else -snv (w.q * (1 + y)) := by
  unfold clE; rw [if_neg (by omega), show 13 + y - 12 = 1 + y by omega]
set_option maxRecDepth 100000 in
theorem rel_re {g : List PairCert.Wave} (hq : ∀ w ∈ g, w.q < 4) (s j : ℕ) :
    (rvN d (tNG false g s) j (ylE 0) = rowX d 0 g s j 0 ∧ rvN d (tNG false g s) j (ylE 12) = rowX d 0 g s j 12) ∧
    ∀ y < 11, rvN d (tNG false g s) j (ylE (1 + y)) = rowX d 0 g s j (1 + y) - rowX d 1 g s j (13 + y) ∧
      rvN d (tNG false g s) j (ylE (13 + y)) = rowX d 0 g s j (1 + y) + rowX d 1 g s j (13 + y) := by
  refine ⟨⟨?_, ?_⟩, fun y hy => ⟨?_, ?_⟩⟩
  · rw [rvF]; unfold rowX
    refine gsum_congr g s fun i w hw _ _ => ?_
    rw [show ylE 0 = 0 from rfl, clE_lo w (by norm_num), (trig0 _ (hq w hw)).1, add_zero]
    split_ifs <;> ring
  · rw [rvF]; unfold rowX
    refine gsum_congr g s fun i w hw _ _ => ?_
    rw [show ylE 12 = 12 from rfl, clE_lo w (by norm_num), (trig0 _ (hq w hw)).2, add_zero]
    split_ifs <;> ring
  · rw [rvF]; unfold rowX
    rw [← gsum_sub]
    refine gsum_congr g s fun i w hw _ _ => ?_
    rw [show ylE (1 + y) = 1 + y by unfold ylE; rw [if_pos (by omega)], clE_lo w (by omega), clE_hi, add_zero]
    split_ifs <;> ring
  · rw [rvF]; unfold rowX
    rw [← gsum_add]
    refine gsum_congr g s fun i w hw _ _ => ?_
    have h := trig24 _ (hq w hw) y hy
    rw [show ylE (13 + y) = 23 - y by unfold ylE; rw [if_neg (by omega)]; omega, clE_lo w (by omega), clE_hi, h.1, h.2, add_zero]
    split_ifs <;> ring
set_option maxRecDepth 100000 in
theorem rel_im {g : List PairCert.Wave} (hq : ∀ w ∈ g, w.q < 4) (s j : ℕ) :
    (rvN d (tNG true g s) j (ylE 0) = rowX d 1 g s j 0 ∧ rvN d (tNG true g s) j (ylE 12) = rowX d 1 g s j 12) ∧
    ∀ y < 11, rvN d (tNG true g s) j (ylE (1 + y)) = rowX d 1 g s j (1 + y) + rowX d 0 g s j (13 + y) ∧
      rvN d (tNG true g s) j (ylE (13 + y)) = rowX d 1 g s j (1 + y) - rowX d 0 g s j (13 + y) := by
  refine ⟨⟨?_, ?_⟩, fun y hy => ⟨?_, ?_⟩⟩
  · rw [rvT]; unfold rowX
    refine gsum_congr g s fun i w hw _ _ => ?_
    rw [show ylE 0 = 0 from rfl, clE_lo w (by norm_num), (trig0 _ (hq w hw)).1]
    split_ifs <;> ring
  · rw [rvT]; unfold rowX
    refine gsum_congr g s fun i w hw _ _ => ?_
    rw [show ylE 12 = 12 from rfl, clE_lo w (by norm_num), (trig0 _ (hq w hw)).2]
    split_ifs <;> ring
  · rw [rvT]; unfold rowX
    rw [← gsum_add]
    refine gsum_congr g s fun i w hw _ _ => ?_
    rw [show ylE (1 + y) = 1 + y by unfold ylE; rw [if_pos (by omega)], clE_lo w (by omega), clE_hi, add_zero]
    cases w.up <;> simp [notB]
  · rw [rvT]; unfold rowX
    rw [← gsum_sub]
    refine gsum_congr g s fun i w hw _ _ => ?_
    have h := trig24 _ (hq w hw) y hy
    rw [show ylE (13 + y) = 23 - y by unfold ylE; rw [if_neg (by omega)]; omega, clE_lo w (by omega), clE_hi, h.1, h.2, add_zero]
    cases w.up
    · simp [notB]
    · simp [notB]; ring
end E99Hoop.Slim.W4.E
end

section -- E99Hoop.Slim.S04.Join
open E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd
namespace E99Hoop.Slim.S04
noncomputable section
variable {T : List IntWave} {K : LConst} {C C₁ : StepConst} {cn : KConst}
def ClaimsOK (T : List IntWave) (c : List (List PanE)) : Prop := ∀ e ∈ c.flatten, e.toRec.Claim (tablePhi (T.map IntWave.toCoef))
def recsJ (L : List (List (List PanE))) : List Rec := L.flatten.flatten.map PanE.toRec
theorem ClaimsOK.of_forall {c : List (List PanE)} (h : ∀ lev ∈ c, ∀ e ∈ lev, e.toRec.Claim (tablePhi (T.map IntWave.toCoef))) : ClaimsOK T c := fun e he => by
  obtain ⟨lev, hl, he⟩ := List.mem_flatten.1 he
  exact h lev hl e he
theorem ChunkG.claims {s : List ℤ} {N : ℕ} (g : GridOK (T.map IntWave.toCoef) s N C₁ cn) {c : List (List PanE)} (h : ChunkG s N T cn c) : ClaimsOK T c := fun e he =>
  g.claims (l := c.flatten) (fun x hx => by
    obtain ⟨lev, hl, hx⟩ := List.mem_flatten.1 hx
    exact (h.holds lev hl).of_map x hx) h.errs _ (List.mem_map.2 ⟨e, he, rfl⟩)
theorem ChunkOK.claims (g : GridOK (T.map IntWave.toCoef) s24 24 C₁ cn) {c : List (List PanE)} (h : ChunkOK T cn c) : ClaimsOK T c := ChunkG.claims g h.toG
structure CertJ (T : List IntWave) (K : LConst) (L : List (List (List PanE))) (w : ℕ) (Tr : LvT) (R : List Rec) : Prop where
  chunks : ∀ c ∈ L, ClaimsOK T c
  recs : R = recsJ L
  tip : tipRB K w R = true
  cov : covB K w R Tr 0 1048576 0 1572864 0 1572864 = true
theorem CertJ.sorted (hK : K.Is C) (hC : StepBounds (T.map IntWave.toCoef) C) (hG : Good C) (hs : ClaimSymm (tablePhi (T.map IntWave.toCoef)))
    (hd : ∀ w ∈ T.map IntWave.toCoef, w.p.natAbs ≤ 3 ∧ w.q.natAbs ≤ 3) {L : List (List (List PanE))} {w : ℕ} {Tr : LvT} {R : List Rec} (c : CertJ T K L w Tr R) :
    SortedCert (tablePhi (T.map IntWave.toCoef)) := by
  refine sortedCert_of_records hK hC hG (fun w hw => ⟨(hd w hw).1.trans (by norm_num), (hd w hw).2.trans (by norm_num)⟩) hs (R := R) ?_ c.tip c.cov
  intro r hr
  rw [c.recs] at hr
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
  obtain ⟨lev, hl, he⟩ := List.mem_flatten.1 he
  obtain ⟨d, hd, hl⟩ := List.mem_flatten.1 hl
  exact c.chunks d hd e (List.mem_flatten.2 ⟨lev, hl, he⟩)
theorem CertJ.sorted_R {L : List (List (List PanE))} {w : ℕ} {Tr : LvT} {R : List Rec} (c : CertJ W15b198.tableR lR15 L w Tr R) : SortedCert W15b198.phiR :=
  c.sorted lR15_is stepBounds_R15 good_R15 claimSymm_R15 grid24_R.deg
theorem CertJ.sorted_A {L : List (List (List PanE))} {w : ℕ} {Tr : LvT} {R : List Rec} (c : CertJ W15b198.tableA lA15 L w Tr R) : SortedCert W15b198.phiA :=
  c.sorted lA15_is stepBounds_A15 good_A15 claimSymm_A15 grid24_A.deg
theorem existsWave_of_joined {L : List (List (List PanE))} {w : ℕ} {Tr : LvT} {R : List Rec} (cR : CertJ W15b198.tableR lR15 L w Tr R)
    {L' : List (List (List PanE))} {w' : ℕ} {Tr' : LvT} {R' : List Rec} (cA : CertJ W15b198.tableA lA15 L' w' Tr' R') : ExistsWave 0.198 :=
  W15b198.existsWave_of_sortedCert cR.sorted_R cA.sorted_A
end
end E99Hoop.Slim.S04
end

section -- E99Hoop.Slim.S08.LevPart
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04 E99Hoop.Slim.S05
namespace E99Hoop.Slim.S08.LevEnd
variable {T : List IntWave}
theorem holdL_parts {s : List ℤ} (hp : GroupPerm T) {P : Par} {G : Glob} {circ : Circ} {C : StepConst} {D1 gs : ℝ} {l : S02.Lev.LP}
    (hT : S02.Lev.TabL (S02.Kn.groupsC s T) P G circ gs) (hR : S02.Lev.LevRoom (S02.Kn.groupsC s T) P C D1 gs l 324) {N : ℕ} (hN : 2 * l.H = N) {ps : List Pan}
    (hn : ∀ p ∈ ps, p.n = P.n) {c k : ℕ} (h0 : S02.Lev.headOK P.con.st c k ps = true) (h : ∀ i < k, S02.Lev.partOK P l G circ c i ps = true) : HoldL s N T ps := by
  subst hN
  exact holdL_of hp (S02.Lev.pan_parts hT hR h0 h) hn
end E99Hoop.Slim.S08.LevEnd
end

section -- E99Hoop.Slim.W5.LevW
namespace E99Hoop.Slim.W5
open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 E99Hoop.Slim.S02.Lev E99Hoop.Slim E99Hoop.Slim.S08.LevEnd
def PosGStmt : Prop := ∀ (P : Par) (groups : List (List PairCert.Wave)) (l : LP) (Z a θ : ℕ) (z : ℕ → ℕ → ℕ → ℤ × ℤ), P.F = 64 → 16 ∣ P.n → 0 < P.n →
  (l.H = 12 ∧ l.tt = 32312 ∧ l.bw = 22) → W4.rowsN groups = true → kwOf groups = 15 → ZHolds P l groups Z z → W4.posGL P.n groups Z a θ = true →
  ∀ x y j : ℕ, x < 2 * l.H → y < 2 * l.H → j < P.n → Vz l groups z x y j + l.tt * a ≤ θ
def posW (P : Par) (l : LP) (G : Glob) (Z a : Nat) : Bool := W4.posGL (Nat.mul P.c P.nc) G.groups Z a (thMax P l 324)
def panOKW (P : Par) (l : LP) (G : Glob) (T : Circ) (ps : List S04.Pan) : Bool := panOKP (posW P l G) P l G T ps
def layW (P : Par) (l : LP) (G : Glob) : Bool :=
  andB (andB (Nat.beq P.F 64) (andB (Nat.beq (Nat.mod (Nat.mul P.c P.nc) 16) 0) (Nat.ble 1 (Nat.mul P.c P.nc))))
    (andB (andB (Nat.beq l.H 12) (andB (Nat.beq l.tt 32312) (Nat.beq l.bw 22))) (andB (W4.rowsN G.groups) (Nat.beq (lenL (flatL G.groups)) 15)))
variable {P : Par} {l : LP} {G : Glob}
theorem posW_ok (h4 : PosGStmt) (h : layW P l G = true) : PosOK (posW P l G) P l G.groups (thMax P l 324) := by
  obtain ⟨a, b⟩ := andB_iff.1 h
  obtain ⟨a1, a⟩ := andB_iff.1 a
  obtain ⟨a2, a3⟩ := andB_iff.1 a
  obtain ⟨b, c⟩ := andB_iff.1 b
  obtain ⟨b1, b⟩ := andB_iff.1 b
  obtain ⟨b2, b3⟩ := andB_iff.1 b
  obtain ⟨c1, c2⟩ := andB_iff.1 c
  have hk : kwOf G.groups = 15 := (slotStmt G.groups).2.2.symm.trans (Nat.eq_of_beq_eq_true c2)
  exact fun Z a z hz hp => h4 P G.groups l Z a (thMax P l 324) z (Nat.eq_of_beq_eq_true a1) (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true a2)) (Nat.le_of_ble_eq_true a3)
    ⟨Nat.eq_of_beq_eq_true b1, Nat.eq_of_beq_eq_true b2, Nat.eq_of_beq_eq_true b3⟩ c1 hk hz hp
theorem panW (h4 : PosGStmt) {Ws : List (List WaveCoef)} {circ : Circ} {C : StepConst} {D1 gs : ℝ} {ps : List S04.Pan} (hT : TabL Ws P G circ gs) (hL : LevRoom Ws P C D1 gs l 324)
    (hl : layW P l G = true) (h : panOKW P l G circ ps = true) : ∀ p ∈ ps, p.n = P.n → p.Holds Ws.flatten (2 * l.H) := panP hT hL (posW_ok h4 hl) h
theorem chunkW (h4 : PosGStmt) {T : List IntWave} {s : List ℤ} (hp : GroupPerm T) {circ : Circ} {C : StepConst} {D1 gs : ℝ} (hT : TabL (S02.Kn.groupsC s T) P G circ gs)
    (hR : LevRoom (S02.Kn.groupsC s T) P C D1 gs l 324) (hl : layW P l G = true) {N : ℕ} (hN : 2 * l.H = N) {cn : KConst} {c : List (List S04.PanE)}
    (h : ∀ lev ∈ c, panOKW P l G circ (lev.map S04.PanE.p) = true) (hn : ∀ lev ∈ c, ∀ e ∈ lev, e.p.n = P.n) (he : S04.errsB cn c.flatten = true) : ChunkG s N T cn c := by
  subst hN
  exact ⟨fun lev hm => holdL_of hp (panW h4 hT hR hl (h lev hm)) fun p hq => by
    obtain ⟨e, h1, rfl⟩ := List.mem_map.1 hq
    exact hn lev hm e h1, he⟩
end E99Hoop.Slim.W5
end

section -- E99Hoop.Slim.W6.Low
open E99Hoop.Slim.S04
namespace E99Hoop.Slim.W6.L
def pick (c : List (List PanE)) (ids : List ℕ) : List (List PanE) := ids.map (fun i : ℕ => c.getD i [])
def cutM : ℕ := 3458764513821
def low (c : List (List PanE)) : List (List PanE) := c.map (fun l : List PanE => l.map (fun e : PanE => { p := { e.p with m := e.p.m - cutM }, n1 := e.n1, n3 := e.n3, m' := e.m' - cutM }))
end E99Hoop.Slim.W6.L
end

section -- E99Hoop.Slim.W3.ZeroN
open E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S04
namespace E99Hoop.Slim.W3.N
noncomputable section
def shortV (d b : ℕ) : SB ℕ :=
  letN (mu b b) fun bb => letN (mu bb b) fun b3 => letN (mu d d) fun dd =>
  mkV 866 Hf (fr 8661 10000 b) (dv (bb + mu (8 * d) b) 2)
    (dv (mu (fr 4157 100 dd) b + fr 17321 10000 b3 + mu (b3 + 80 * mu dd d + mu (12 * d) bb) b) 2) (mu (fr 4619 1000 d) b)
theorem shortV_up {d b : ℚ} {n m : ℕ} (hd : Up d n) (hb : Up b m) (hU : mu (shortV n m).U (shortV n m).U < D) : SUp (sZ d b) (shortV n m) := by
  simp only [shortV, letN_eq] at hU ⊢
  have e : sZ d b = mkSB (slow (((866 : ℕ) : ℚ) / 1000) (1 / 2 + (8661 / 10000 * b + ((b ^ 2 + 8 * d * b) / 2 +
      (4157 / 100 * d ^ 2 * b + 17321 / 10000 * b ^ 3 + (b ^ 3 + 80 * d ^ 3 + 12 * d * b ^ 2) * b) / 2)))) (1 / 2) (8661 / 10000 * b)
      ((b ^ 2 + 8 * d * b) / 2) ((4157 / 100 * d ^ 2 * b + 17321 / 10000 * b ^ 3 + (b ^ 3 + 80 * d ^ 3 + 12 * d * b ^ 2) * b) / 2)
      (4619 / 1000 * d * b) := by
    simp only [sZ, shortZ, mkSB, Nat.cast_ofNat]
  rw [e]
  have t1 : Up (8661 / 10000 * b) _ := Up.frac 8661 10000 (by norm_num) (by norm_num) hb
  have t2 : Up (8 * d) _ := Up.lit (k := 8) hd
  have t3 : Up (4157 / 100 * d ^ 2) _ := Up.frac 4157 100 (by norm_num) (by norm_num) hd.p2
  have t4 : Up (17321 / 10000 * b ^ 3) _ := Up.frac 17321 10000 (by norm_num) (by norm_num) hb.p3
  have t5 : Up (80 * d ^ 3) _ := Up.lit (k := 80) hd.p3
  have t6 : Up (12 * d) _ := Up.lit (k := 12) hd
  have t7 : Up (4619 / 1000 * d) _ := Up.frac 4619 1000 (by norm_num) (by norm_num) hd
  have s2 := Up.dv 2 (by norm_num) (c := 2) (by norm_num) (hb.p2.add (t2.mul hb))
  have s3 := Up.dv 2 (by norm_num) (c := 2) (by norm_num) (((t3.mul hb).add t4).add (((hb.p3.add t5).add (t6.mul hb.p2)).mul hb))
  exact mkV_up (g := 866) (by norm_num) .half t1 s2 s3 (t7.mul hb) hU
def farV (d t l : ℕ) : SB ℕ :=
  letN (mu d d) fun dd => letN (mu dd d) fun d3 => letN (mu t t) fun tt => letN (mu tt t) fun t3 =>
  mkV 500 (fr 8661 10000 D) (dv l 2) (fr 8661 10000 (dd + mu (6 * d) t + tt))
    (fr 11 20 d3 + mu (fr 2265 100 dd) t + mu (fr 33 20 d) tt + dv t3 2 + (mu (40 * d3) t + mu (fr 13 5 dd) tt + mu (fr 39 5 d) t3 + fr 867 1000 (mu tt tt)))
    (mu (fr 13857 1000 d) t)
theorem farV_up {d t l : ℚ} {n m k : ℕ} (hd : Up d n) (ht : Up t m) (hl : Up l k) (hU : mu (farV n m k).U (farV n m k).U < D) : SUp (fZ d t l) (farV n m k) := by
  simp only [farV, letN_eq] at hU ⊢
  have e : fZ d t l = mkSB (slow (((500 : ℕ) : ℚ) / 1000) (8661 / 10000 * 1 + (l / 2 + (8661 / 10000 * (d ^ 2 + 6 * d * t + t ^ 2) +
      (11 / 20 * d ^ 3 + 2265 / 100 * d ^ 2 * t + 33 / 20 * d * t ^ 2 + t ^ 3 / 2 +
        (40 * d ^ 3 * t + 13 / 5 * d ^ 2 * t ^ 2 + 39 / 5 * d * t ^ 3 + 867 / 1000 * t ^ 4)))))) (8661 / 10000 * 1) (l / 2)
      (8661 / 10000 * (d ^ 2 + 6 * d * t + t ^ 2)) (11 / 20 * d ^ 3 + 2265 / 100 * d ^ 2 * t + 33 / 20 * d * t ^ 2 + t ^ 3 / 2 +
        (40 * d ^ 3 * t + 13 / 5 * d ^ 2 * t ^ 2 + 39 / 5 * d * t ^ 3 + 867 / 1000 * t ^ 4)) (13857 / 1000 * d * t) := by
    have h : ((500 : ℕ) : ℚ) / 1000 = 1 / 2 := by norm_num
    simp only [fZ, farZ, mkSB, h, mul_one]
  rw [e]
  have t0 : Up (8661 / 10000 * 1) _ := Up.frac 8661 10000 (by norm_num) (by norm_num) .one
  have t1 : Up (l / 2) _ := Up.dv 2 (by norm_num) (by norm_num) hl
  have t2 : Up (6 * d) _ := Up.lit (k := 6) hd
  have t3 : Up (8661 / 10000 * (d ^ 2 + 6 * d * t + t ^ 2)) _ := Up.frac 8661 10000 (by norm_num) (by norm_num) ((hd.p2.add (t2.mul ht)).add ht.p2)
  have a1 : Up (11 / 20 * d ^ 3) _ := Up.frac 11 20 (by norm_num) (by norm_num) hd.p3
  have a2 : Up (2265 / 100 * d ^ 2) _ := Up.frac 2265 100 (by norm_num) (by norm_num) hd.p2
  have a3 : Up (33 / 20 * d) _ := Up.frac 33 20 (by norm_num) (by norm_num) hd
  have a4 : Up (t ^ 3 / 2) _ := Up.dv 2 (by norm_num) (by norm_num) ht.p3
  have a5 : Up (40 * d ^ 3) _ := Up.lit (k := 40) hd.p3
  have a6 : Up (13 / 5 * d ^ 2) _ := Up.frac 13 5 (by norm_num) (by norm_num) hd.p2
  have a7 : Up (39 / 5 * d) _ := Up.frac 39 5 (by norm_num) (by norm_num) hd
  have a8 : Up (867 / 1000 * t ^ 4) _ := Up.frac 867 1000 (by norm_num) (by norm_num) ht.p4
  have a9 : Up (13857 / 1000 * d) _ := Up.frac 13857 1000 (by norm_num) (by norm_num) hd
  have s3 := (((a1.add (a2.mul ht)).add (a3.mul ht.p2)).add a4).add ((((a5.mul ht).add (a6.mul ht.p2)).add (a7.mul ht.p3)).add a8)
  exact mkV_up (g := 500) (by norm_num) t0 t1 t3 s3 (a9.mul ht) hU
theorem shortZ_lt {d b : ℚ} {n : SB ℕ} (h : SUp (sZ d b) n) (hU' : n.U + 1 ≤ D) : (shortZ 1 d b).U < 1 := by
  have hU : n.U < D := hU'
  have h1 : (shortZ 1 d b).U * (D : ℚ) ≤ (n.U : ℚ) := h.U.2
  have h2 : (n.U : ℚ) < 1 * (D : ℚ) := by rw [one_mul]; exact_mod_cast hU
  exact lt_of_mul_lt_mul_right (h1.trans_lt h2) D0.le
theorem farZ_lt {d t l : ℚ} {n : SB ℕ} (h : SUp (fZ d t l) n) (hU' : n.U + 1 ≤ D) : (farZ 1 d t l).U < 1 := by
  have hU : n.U < D := hU'
  have h1 : (farZ 1 d t l).U * (D : ℚ) ≤ (n.U : ℚ) := h.U.2
  have h2 : (n.U : ℚ) < 1 * (D : ℚ) := by rw [one_mul]; exact_mod_cast hU
  exact lt_of_mul_lt_mul_right (h1.trans_lt h2) D0.le
theorem max_up1 {x y : ℚ} {a b c d : ℕ} (h1 : x = (a : ℚ) - (b : ℚ)) (h2 : y = (c : ℚ) - (d : ℚ)) : Up (θq * max |x| |y|) (th (Nat.max (ds a b) (ds c d))) := by
  have e : max |x| |y| = ((Nat.max (ds a b) (ds c d) : ℕ) : ℚ) := by
    rw [show Nat.max (ds a b) (ds c d) = max (ds a b) (ds c d) from rfl, Nat.cast_max, ds_eq, ds_eq, ← h1, ← h2]
  rw [e]
  exact th_up _
def rayZN (K : K3 ℕ) (n1 n2 n3 : SB ℕ) (l x₀ x₁ y₀ y₁ z₀ z₁ : ℕ) : ℕ :=
  letN (th (x₁ + y₁ + z₁)) fun t =>
  rayN K n1 n2 n3 (th (x₁ + y₁)) (th (x₁ + z₁)) (th (2 * x₁ + y₁ + z₁)) l t (th (Nat.max (ds (x₀ + z₀) y₁) (ds (x₁ + z₁) y₀)))
    (th (Nat.max (ds (x₀ + y₀) z₁) (ds (x₁ + y₁) z₀))) t
def lossN (K : K3 ℕ) (w W x₀ x₁ y₀ y₁ z₀ z₁ : ℕ) (f : ℕ → Bool) : Bool :=
  andB (andB (Nat.ble (w + 1) W) (Nat.ble (20 * (3141593 * x₁)) 6291456000000)) <|
  andB (andB (Nat.ble (20 * (3141593 * y₁)) 6291456000000) (Nat.ble (20 * (3141593 * z₁)) 6291456000000)) <|
  letN (th x₁) fun d => letN (th (Nat.max (ds (y₀ + z₀) x₁) (ds (y₁ + z₁) x₀))) fun l =>
  letS (shortV d (th y₁)) fun n1 => letS (shortV d (th z₁)) fun n2 => letS (farV d (th (y₁ + z₁)) l) fun n3 =>
  andB (andB (andB (Nat.ble (mu n1.U n1.U + 1) D) (Nat.ble (mu n2.U n2.U + 1) D)) (Nat.ble (mu n3.U n3.U + 1) D)) <|
  andB (andB (andB (Nat.ble (n1.U + 1) D) (Nat.ble (n2.U + 1) D)) (Nat.ble (n3.U + 1) D)) <|
  letN (rayZN K n1 n2 n3 l x₀ x₁ y₀ y₁ z₀ z₁) fun R => letN ((W - w) * D / W + 1) fun s => letN (mu (dv (mu s s) 24) R) f
theorem small {x : ℕ} (h : 20 * (3141593 * x) ≤ 6291456000000) : θq * (x : ℚ) ≤ 1 / 20 := by
  have h4 : 20 * (3141593 * (x : ℚ)) ≤ 6291456000000 := by exact_mod_cast h
  rw [θq]
  linarith
theorem rayZN_up {K : K3 ℚ} {k : K3 ℕ} (hK : KUp K k) {x₀ x₁ y₀ y₁ z₀ z₁ l : ℕ} {n1 n2 n3 : SB ℕ} (h1 : SUp (sZ (θq * (x₁ : ℚ)) (θq * (y₁ : ℚ))) n1)
    (h2 : SUp (sZ (θq * (x₁ : ℚ)) (θq * (z₁ : ℚ))) n2)
    (h3 : SUp (fZ (θq * (x₁ : ℚ)) (θq * ((y₁ : ℚ) + (z₁ : ℚ))) (θq * max |(y₀ : ℚ) + (z₀ : ℚ) - (x₁ : ℚ)| |(y₁ : ℚ) + (z₁ : ℚ) - (x₀ : ℚ)|)) n3)
    (hl : Up (θq * max |(y₀ : ℚ) + (z₀ : ℚ) - (x₁ : ℚ)| |(y₁ : ℚ) + (z₁ : ℚ) - (x₀ : ℚ)|) l) :
    Up (rayP K (rnZ θq (x₀ : ℚ) (x₁ : ℚ) (y₀ : ℚ) (y₁ : ℚ) (z₀ : ℚ) (z₁ : ℚ))) (rayZN k n1 n2 n3 l x₀ x₁ y₀ y₁ z₀ z₁) := by
  rw [rayZN, letN_eq]
  have c1 : Up (θq * ((x₁ : ℚ) + (y₁ : ℚ))) (th (x₁ + y₁)) := by rw [← Nat.cast_add]; exact th_up _
  have c2 : Up (θq * ((x₁ : ℚ) + (z₁ : ℚ))) (th (x₁ + z₁)) := by rw [← Nat.cast_add]; exact th_up _
  have c3 : Up (θq * (2 * (x₁ : ℚ) + (y₁ : ℚ) + (z₁ : ℚ))) (th (2 * x₁ + y₁ + z₁)) := by
    have e : 2 * (x₁ : ℚ) + (y₁ : ℚ) + (z₁ : ℚ) = ((2 * x₁ + y₁ + z₁ : ℕ) : ℚ) := by push_cast; rfl
    rw [e]
    exact th_up _
  have c4 : Up (θq * ((x₁ : ℚ) + (y₁ : ℚ) + (z₁ : ℚ))) (th (x₁ + y₁ + z₁)) := by rw [← Nat.cast_add, ← Nat.cast_add]; exact th_up _
  have c5 : Up (θq * max |(x₀ : ℚ) + (z₀ : ℚ) - (y₁ : ℚ)| |(x₁ : ℚ) + (z₁ : ℚ) - (y₀ : ℚ)|) _ :=
    max_up1 (a := x₀ + z₀) (b := y₁) (c := x₁ + z₁) (d := y₀) (by rw [Nat.cast_add]) (by rw [Nat.cast_add])
  have c6 : Up (θq * max |(x₀ : ℚ) + (y₀ : ℚ) - (z₁ : ℚ)| |(x₁ : ℚ) + (y₁ : ℚ) - (z₀ : ℚ)|) _ :=
    max_up1 (a := x₀ + y₀) (b := z₁) (c := x₁ + y₁) (d := z₀) (by rw [Nat.cast_add]) (by rw [Nat.cast_add])
  exact rayN_up hK (x := rnZ θq (x₀ : ℚ) (x₁ : ℚ) (y₀ : ℚ) (y₁ : ℚ) (z₀ : ℚ) (z₁ : ℚ)) h1 h2 h3 c1 c2 c3 hl c4 c5 c6 c4
theorem lossN_ok {K : K3 ℚ} {k : K3 ℕ} (hK : KUp K k) {w W x₀ x₁ y₀ y₁ z₀ z₁ : ℕ} {f : ℕ → Bool} (h : lossN k w W x₀ x₁ y₀ y₁ z₀ z₁ f = true) :
    w < W ∧ halfZ x₀ x₁ y₀ y₁ z₀ z₁ = true ∧ ∃ n : ℕ, Up (lossZ K ((w : ℚ) / (W : ℚ)) x₀ x₁ y₀ y₁ z₀ z₁) n ∧ f n = true := by
  simp only [lossN, letN_eq, letS_eq, andB_iff, ble_iff] at h
  obtain ⟨⟨hw, hx⟩, ⟨hy, hz⟩, ⟨⟨m1, m2⟩, m3⟩, ⟨⟨l1, l2⟩, l3⟩, hf⟩ := h
  have hl : Up (θq * max |(y₀ : ℚ) + (z₀ : ℚ) - (x₁ : ℚ)| |(y₁ : ℚ) + (z₁ : ℚ) - (x₀ : ℚ)|) _ :=
    max_up1 (a := y₀ + z₀) (b := x₁) (c := y₁ + z₁) (d := x₀) (by rw [Nat.cast_add]) (by rw [Nat.cast_add])
  have ht : Up (θq * ((y₁ : ℚ) + (z₁ : ℚ))) (th (y₁ + z₁)) := by rw [← Nat.cast_add]; exact th_up _
  have n1 := shortV_up (th_up x₁) (th_up y₁) m1
  have n2 := shortV_up (th_up x₁) (th_up z₁) m2
  have n3 := farV_up (th_up x₁) ht hl m3
  have g1 := shortZ_lt n1 l1
  have g2 := shortZ_lt n2 l2
  have g3 := farZ_lt n3 l3
  have L := (Up.dv 24 (by norm_num) (c := 24) (by norm_num) (part_up hw).p2).mul (rayZN_up hK n1 n2 n3 hl)
  refine ⟨hw, ?_, _, L, hf⟩
  rw [halfZ, decide_eq_true (small hx), decide_eq_true (small hy), decide_eq_true (small hz), decide_eq_true g1, decide_eq_true g2, decide_eq_true g3]
  rfl
def coneN (K : K3 ℕ) (S : Cov_.RT) (t : Tiny) (W₀ W : ℕ) : ZT → ℕ → ℕ → ℕ → ℕ → Bool
  | .o, u₀, _, _, v₁ => Nat.ble (v₁ + 1) u₀
  | .t, u₀, u₁, v₀, v₁ => andB (andB (meetX t W u₁ v₁) (Nat.ble t.xa W₀)) (lossN K t.xa W W W u₀ u₁ v₀ v₁ fun n =>
      decide (((4 * n * t.xa : ℕ) : ℚ) / ((W * D : ℕ) : ℚ) ≤ fromX t W u₀ u₁ v₀ v₁))
  | .r k, u₀, u₁, v₀, v₁ => andB (andB (meetX t W u₁ v₁) (andB (Nat.ble t.xa W₀) (Nat.ble k 128))) (lossN K t.xa W W W u₀ u₁ v₀ v₁ fun n =>
      andB (decide (((k * k * n * t.xa : ℕ) : ℚ) / ((4096 * W * D : ℕ) : ℚ) ≤ fromX t W u₀ u₁ v₀ v₁))
        (Cov_.hasT S W u₀ u₁ v₀ v₁ ((128 - k) * (128 - k) * (n * 1152921504606846976) / (4096 * D) + 1)))
  | .q k w, u₀, u₁, v₀, v₁ => andB (andB (Nat.ble 1 w) (andB (Nat.ble w W₀) (Nat.ble k 128))) (lossN K w W W W u₀ u₁ v₀ v₁ fun n =>
      andB (Cov_.hasT S w (u₀ * w / W) (cdN (u₁ * w) W) (v₀ * w / W) (cdN (v₁ * w) W) (k * k * (n * 1152921504606846976) * w / (4096 * W * D) + 1))
        (Cov_.hasT S W u₀ u₁ v₀ v₁ ((128 - k) * (128 - k) * (n * 1152921504606846976) / (4096 * D) + 1)))
  | .u x a b, u₀, u₁, v₀, v₁ => andB (coneN K S t W₀ W a u₀ x v₀ v₁) (coneN K S t W₀ W b x u₁ v₀ v₁)
  | .v x a b, u₀, u₁, v₀, v₁ => andB (coneN K S t W₀ W a u₀ u₁ v₀ x) (coneN K S t W₀ W b u₀ u₁ x v₁)
def wallN (K : K3 ℕ) (t : Tiny) (V : ℕ) : ZT → ℕ → ℕ → ℕ → ℕ → Bool
  | .o, _, _, _, _ => false
  | .t, x₀, x₁, y₀, y₁ => andB (andB (Nat.ble y₁ V) (Nat.ble (x₁ * t.xv) (V * t.xa))) (lossN K t.xv V x₀ x₁ y₀ y₁ V V fun n =>
      decide (((4 * n * t.xv : ℕ) : ℚ) / ((V * D : ℕ) : ℚ) ≤ fromZ t V x₀ x₁ y₀ y₁))
  | .r _, _, _, _, _ => false
  | .q _ _, _, _, _, _ => false
  | .u x a b, x₀, x₁, y₀, y₁ => andB (wallN K t V a x₀ x y₀ y₁) (wallN K t V b x x₁ y₀ y₁)
  | .v x a b, x₀, x₁, y₀, y₁ => andB (wallN K t V a x₀ x₁ y₀ x) (wallN K t V b x₀ x₁ x y₁)
def zeroN (KL : LConst) (K : K3 ℕ) (S : Cov_.RT) (t : Tiny) (W V : ℕ) (T₁ T₂ : ZT) (l₁ l₂ : List Strip) : Bool :=
  andB (andB (andB (t.B KL S) (decide (t.xa < W) && decide (t.xv < V) && decide (W * t.xv = V * t.xa) && decide (W + V ≤ 2 ^ 20)))
    (andB (coneN K S t t.xa W T₁ 0 V 0 V) (wallN K t V T₂ 0 W 0 V))) (andB (faceA KL S W V 0 l₁) (faceV KL S W V 0 l₂))
theorem four_le {q : ℚ} {n a W : ℕ} (hW : 0 < W) (L : Up q n) {m : ℚ} (h : ((4 * n * a : ℕ) : ℚ) / ((W * D : ℕ) : ℚ) ≤ m) :
    4 * q * ((a : ℚ) / (W : ℚ)) ≤ m := by
  have hW' : (0 : ℚ) < (W : ℚ) := by exact_mod_cast hW
  refine le_trans ?_ h
  have L2 : q ≤ (n : ℚ) / (D : ℚ) := (le_div_iff₀ D0).2 L.2
  have e : ((4 * n * a : ℕ) : ℚ) / ((W * D : ℕ) : ℚ) = 4 * ((n : ℚ) / (D : ℚ)) * ((a : ℚ) / (W : ℚ)) := by
    have := D0.ne'
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    field_simp
    push_cast
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left L2 (by norm_num)) (by positivity)
theorem part_le {q : ℚ} {n a W k : ℕ} (hW : 0 < W) (L : Up q n) {m : ℚ} (h : ((k * k * n * a : ℕ) : ℚ) / ((4096 * W * D : ℕ) : ℚ) ≤ m) :
    ((k : ℚ) / 64) ^ 2 * q * ((a : ℚ) / (W : ℚ)) ≤ m := by
  have hW' : (0 : ℚ) < (W : ℚ) := by exact_mod_cast hW
  refine le_trans ?_ h
  have L2 : q ≤ (n : ℚ) / (D : ℚ) := (le_div_iff₀ D0).2 L.2
  have e : ((k * k * n * a : ℕ) : ℚ) / ((4096 * W * D : ℕ) : ℚ) = ((k : ℚ) / 64) ^ 2 * ((n : ℚ) / (D : ℚ)) * ((a : ℚ) / (W : ℚ)) := by
    have := D0.ne'
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    field_simp
    push_cast
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left L2 (sq_nonneg _)) (by positivity)
theorem coneT_of_N {K : K3 ℚ} {k' : K3 ℕ} (hK : KUp K k') {S : Cov_.RT} {t : Tiny} {W₀ W : ℕ} :
    ∀ (T : ZT) (u₀ u₁ v₀ v₁ : ℕ), coneN k' S t W₀ W T u₀ u₁ v₀ v₁ = true → coneT K S t W₀ W T u₀ u₁ v₀ v₁ = true
  | .o, u₀, u₁, v₀, v₁, h => by
    simp only [coneN, ble_iff] at h
    simp only [coneT, decide_eq_true_eq]
    exact h
  | .t, u₀, u₁, v₀, v₁, h => by
    simp only [coneN, andB_iff, ble_iff] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨hw, h4, n, L, h5⟩ := lossN_ok hK h3
    have h6 := four_le (Nat.zero_lt_of_lt hw) L (of_decide_eq_true h5)
    rw [coneT, h4, h1, decide_eq_true h2, decide_eq_true h6]
    rfl
  | .r k, u₀, u₁, v₀, v₁, h => by
    simp only [coneN, andB_iff, ble_iff] at h
    obtain ⟨⟨h1, h2, hk⟩, h3⟩ := h
    obtain ⟨hw, h4, n, L, h5⟩ := lossN_ok hK h3
    obtain ⟨h7, h8⟩ := andB_iff.1 h5
    have h6 := part_le (Nat.zero_lt_of_lt hw) L (of_decide_eq_true h7)
    have h9 := hasT_mono (mar1 hk L) h8
    rw [← mul_assoc] at h9
    rw [coneT, h4, h1, decide_eq_true h2, decide_eq_true h6, h9]
    rfl
  | .q k w, u₀, u₁, v₀, v₁, h => by
    simp only [coneN, andB_iff, ble_iff] at h
    obtain ⟨⟨h1, h2, hk⟩, h3⟩ := h
    obtain ⟨hw, h4, n, L, h5⟩ := lossN_ok hK h3
    obtain ⟨h7, h8⟩ := andB_iff.1 h5
    have h9 := hasT_mono (mar1 hk L) h8
    have h6 := hasT_mono (mar0 (Nat.zero_lt_of_lt hw) L) h7
    rw [← mul_assoc] at h9
    rw [← mul_assoc, mul_right_comm] at h6
    rw [coneT, h4, decide_eq_true (show 0 < w from h1), decide_eq_true hw, decide_eq_true h2, h6, h9]
    rfl
  | .u x a b, u₀, u₁, v₀, v₁, h => by
    simp only [coneN, andB_iff] at h
    simp only [coneT, Bool.and_eq_true]
    exact ⟨coneT_of_N hK a _ _ _ _ h.1, coneT_of_N hK b _ _ _ _ h.2⟩
  | .v x a b, u₀, u₁, v₀, v₁, h => by
    simp only [coneN, andB_iff] at h
    simp only [coneT, Bool.and_eq_true]
    exact ⟨coneT_of_N hK a _ _ _ _ h.1, coneT_of_N hK b _ _ _ _ h.2⟩
theorem wallT_of_N {K : K3 ℚ} {k' : K3 ℕ} (hK : KUp K k') {t : Tiny} {V : ℕ} :
    ∀ (T : ZT) (x₀ x₁ y₀ y₁ : ℕ), wallN k' t V T x₀ x₁ y₀ y₁ = true → wallT K t V T x₀ x₁ y₀ y₁ = true
  | .o, _, _, _, _, h => h
  | .t, x₀, x₁, y₀, y₁, h => by
    simp only [wallN, andB_iff, ble_iff] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨hw, h4, n, L, h5⟩ := lossN_ok hK h3
    have h6 := four_le (Nat.zero_lt_of_lt hw) L (of_decide_eq_true h5)
    rw [wallT, h4, decide_eq_true hw, decide_eq_true h1, decide_eq_true h2, decide_eq_true h6]
    rfl
  | .r _, _, _, _, _, h => h
  | .q _ _, _, _, _, _, h => h
  | .u x a b, x₀, x₁, y₀, y₁, h => by
    simp only [wallN, andB_iff] at h
    simp only [wallT, Bool.and_eq_true]
    exact ⟨wallT_of_N hK a _ _ _ _ h.1, wallT_of_N hK b _ _ _ _ h.2⟩
  | .v x a b, x₀, x₁, y₀, y₁, h => by
    simp only [wallN, andB_iff] at h
    simp only [wallT, Bool.and_eq_true]
    exact ⟨wallT_of_N hK a _ _ _ _ h.1, wallT_of_N hK b _ _ _ _ h.2⟩
theorem zeroB_of_N {KL : LConst} {K : K3 ℚ} {k' : K3 ℕ} (hK : KUp K k') {S : Cov_.RT} {t : Tiny} {W V : ℕ} {T₁ T₂ : ZT} {l₁ l₂ : List Strip}
    (h : zeroN KL k' S t W V T₁ T₂ l₁ l₂ = true) : zeroB KL K S t W V T₁ T₂ l₁ l₂ = true := by
  obtain ⟨h1, h2⟩ := andB_iff.1 h
  obtain ⟨h3, h4⟩ := andB_iff.1 h1
  obtain ⟨h5, h6⟩ := andB_iff.1 h3
  obtain ⟨h7, h8⟩ := andB_iff.1 h4
  obtain ⟨h9, h10⟩ := andB_iff.1 h2
  rw [zeroB, cornerB, h5, h6, coneT_of_N hK _ _ _ _ _ h7, wallT_of_N hK _ _ _ _ _ h8, h9, h10]
  rfl
end
end E99Hoop.Slim.W3.N
end

section -- E99Hoop.Poly.Polar
open scoped EuclideanGeometry
open scoped Classical
open Real Set
namespace E99Hoop
theorem eq_of_e_eq {a b : ℝ} (h : e a = e b) (hab : |a - b| < 2 * π) : a = b := by
  have h1 : Real.cos (a - b) = 1 := by rw [← inner_e_e, h, real_inner_self_eq_norm_sq, norm_e, one_pow]
  have h2 := abs_lt.1 hab
  have := (Real.cos_eq_one_iff_of_lt_of_lt h2.1 h2.2).1 h1
  linarith
theorem cross_e_right (w : R2d) (a : ℝ) : cross w (e a) = inner ℝ w (e (a - π / 2)) := by
  rw [inner_eq]
  simp only [cross, e_zero_coord, e_one_coord, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
  ring
theorem delta_le {D : ℝ} (hD : 400 ≤ D) : 33 / 10 / √√D ≤ 3 / 4 := by
  obtain ⟨h1, -⟩ := sqrt_facts hD
  have h2 : (4.4 : ℝ) ≤ √√D := Real.le_sqrt_of_sq_le (by linarith)
  rw [div_le_iff₀ (by linarith)]
  linarith
theorem step_number {s ρ ρ' p Δ : ℝ} (hs : 20 ≤ s) (h1 : s ^ 2 / 2 - 11 / 10 * s ≤ ρ) (h2 : ρ ≤ s ^ 2 / 2 + 11 / 10 * s)
    (h1' : s ^ 2 / 2 - 11 / 10 * s ≤ ρ') (h2' : ρ' ≤ s ^ 2 / 2 + 11 / 10 * s) (hp1 : s ^ 2 / 2 - 11 / 10 * s ≤ p)
    (hp2 : p ≤ s ^ 2 / 2 + 11 / 10 * s) (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 3 / 2) (hp : p = ρ * ρ' * Real.sin Δ) :
    |s ^ 2 / 2 * Δ - 1| ≤ 9 / s := by
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d4
  have hs0 : 0 < s := by linarith
  have hS0 : 0 < Real.sin Δ := Real.sin_pos_of_pos_of_lt_pi hΔ0 (by linarith)
  have hS1 : Real.sin Δ ≤ Δ := (Real.sin_lt hΔ0).le
  have hS2 := Real.sin_ge_sub_cube hΔ0.le
  have hS3 := Real.mul_le_sin hΔ0.le (by linarith)
  set S := Real.sin Δ
  have hr0 : 0 < s ^ 2 / 2 - 11 / 10 * s := by nlinarith
  have m1 : (s ^ 2 / 2 - 11 / 10 * s) * (s ^ 2 / 2 - 11 / 10 * s) ≤ ρ * ρ' := mul_le_mul h1 h1' hr0.le (hr0.le.trans h1)
  have m2 : ρ * ρ' ≤ (s ^ 2 / 2 + 11 / 10 * s) * (s ^ 2 / 2 + 11 / 10 * s) := mul_le_mul h2 h2' (hr0.le.trans h1') (by positivity)
  have m3 := mul_le_mul_of_nonneg_right m1 hS0.le
  have m4 := mul_le_mul_of_nonneg_right m2 hS0.le
  obtain ⟨T, hT⟩ : ∃ T, T = s ^ 2 / 2 * S := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hT]; positivity
  have t1 : (s * T) * (s - 11 / 5) ^ 2 ≤ s ^ 2 * (s + 11 / 5) := by
    have e1 : s / 2 * ((s * T) * (s - 11 / 5) ^ 2) = s ^ 2 * ((s ^ 2 / 2 - 11 / 10 * s) * (s ^ 2 / 2 - 11 / 10 * s) * S) := by
      rw [hT]; ring
    have e2 : s / 2 * (s ^ 2 * (s + 11 / 5)) = s ^ 2 * (s ^ 2 / 2 + 11 / 10 * s) := by ring
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < s / 2)
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have t2 : s ^ 2 * (s - 11 / 5) ≤ (s * T) * (s + 11 / 5) ^ 2 := by
    have e1 : s / 2 * ((s * T) * (s + 11 / 5) ^ 2) = s ^ 2 * ((s ^ 2 / 2 + 11 / 10 * s) * (s ^ 2 / 2 + 11 / 10 * s) * S) := by
      rw [hT]; ring
    have e2 : s / 2 * (s ^ 2 * (s - 11 / 5)) = s ^ 2 * (s ^ 2 / 2 - 11 / 10 * s) := by ring
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < s / 2)
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have t3 : s * T ≤ s + 41 / 5 := by
    have e3 : s ^ 2 * (s + 11 / 5) ≤ (s + 41 / 5) * (s - 11 / 5) ^ 2 := by nlinarith
    have e4 : 0 < (s - 11 / 5) ^ 2 := by
      have : 0 < s - 11 / 5 := by linarith
      positivity
    exact le_of_mul_le_mul_right (t1.trans e3) e4
  have t4 : s - 33 / 5 ≤ s * T := by
    have e3 : (s - 33 / 5) * (s + 11 / 5) ^ 2 ≤ s ^ 2 * (s - 11 / 5) := by nlinarith
    exact le_of_mul_le_mul_right (e3.trans t2) (by positivity)
  obtain ⟨U, hU⟩ : ∃ U, U = s ^ 2 / 2 * Δ := ⟨_, rfl⟩
  have hU0 : 0 < U := by rw [hU]; positivity
  have u1 : T ≤ U := by rw [hT, hU]; exact mul_le_mul_of_nonneg_left hS1 (by positivity)
  have hT2 : T ≤ 3 / 2 := by
    by_contra hc
    have := mul_lt_mul_of_pos_left (not_le.1 hc) hs0
    linarith
  have u2 : U ≤ 8 / 5 * T := by
    have e5 : Δ ≤ 8 / 5 * S := by
      have e6 : 5 / 8 * Δ ≤ 2 / π * Δ := by
        apply mul_le_mul_of_nonneg_right _ hΔ0.le
        rw [le_div_iff₀ Real.pi_pos]
        linarith
      linarith
    rw [hT, hU]
    linarith [mul_le_mul_of_nonneg_left e5 (by positivity : 0 ≤ s ^ 2 / 2)]
  have u3 : U ≤ 12 / 5 := by linarith
  have u4 : U ≤ T + U * Δ ^ 2 / 6 := by
    have e7 := mul_le_mul_of_nonneg_left hS2 (by positivity : 0 ≤ s ^ 2 / 2)
    have e8 : s ^ 2 / 2 * (Δ - Δ ^ 3 / 6) = U - U * Δ ^ 2 / 6 := by rw [hU]; ring
    rw [e8, ← hT] at e7
    linarith
  have u5 : s * Δ ≤ 6 / 25 := by
    have e9 : s * (s * Δ) ≤ 24 / 5 := by
      have : s * (s * Δ) = 2 * U := by rw [hU]; ring
      linarith
    have e10 := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ s * Δ)
    linarith
  have u6 : Δ ≤ 3 / 250 := by linarith [mul_le_mul_of_nonneg_right hs hΔ0.le]
  have u7 : s * (U * Δ ^ 2 / 6) ≤ 4 / 5 := by
    have e11 : s * (U * Δ ^ 2 / 6) = U * ((s * Δ) * Δ) / 6 := by ring
    rw [e11]
    have e12 : (s * Δ) * Δ ≤ 6 / 25 * (3 / 250) := mul_le_mul u5 u6 hΔ0.le (by norm_num)
    have e13 : U * ((s * Δ) * Δ) ≤ 12 / 5 * (6 / 25 * (3 / 250)) := mul_le_mul u3 e12 (by positivity) (by norm_num)
    linarith
  have u8 : s * U ≤ s + 9 := by
    have := mul_le_mul_of_nonneg_left u4 hs0.le
    rw [mul_add] at this
    linarith
  have u9 : s - 9 ≤ s * U := by
    have := mul_le_mul_of_nonneg_left u1 hs0.le
    linarith
  rw [← hU, abs_le]
  constructor
  · have : 0 ≤ (s * U - s + 9) / s := div_nonneg (by linarith) hs0.le
    have e14 : (s * U - s + 9) / s = U - 1 + 9 / s := by field_simp
    linarith
  · have : 0 ≤ (s + 9 - s * U) / s := div_nonneg (by linarith) hs0.le
    have e14 : (s + 9 - s * U) / s = 1 + 9 / s - U := by field_simp
    linarith
structure IsPolar (A : Finset R2d) {k : ℕ} (v : ZMod k → R2d) (α : ℤ → ℝ) (o : R2d) (φ : ℤ → ℝ) : Prop where
  polar : ∀ i : ℤ, v (i : ZMod k) - o = ‖v (i : ZMod k) - o‖ • e (φ i)
  near : ∀ i, |φ i - (α i - π / 2)| ≤ 33 / 10 / √√(Metric.diam (A : Set R2d))
  near_next : ∀ i, |φ (i + 1) - (α i - π / 2)| ≤ 33 / 10 / √√(Metric.diam (A : Set R2d))
  period : ∀ i, φ (i + k) = φ i + 2 * π
  step : ∀ i, |Metric.diam (A : Set R2d) / 2 * (φ (i + 1) - φ i) - 1| ≤ 9 / √(Metric.diam (A : Set R2d))
variable {A : Finset R2d} {k : ℕ} {v : ZMod k → R2d} {α φ : ℤ → ℝ} {o : R2d}
theorem Hoop.normal_side_int (h : Hoop A k v) (hα : IsAngles k v α) (i : ℤ) {x : R2d}
    (hx : x ∈ segment ℝ (v (i : ZMod k)) (v ((i + 1 : ℤ) : ZMod k))) :
    ∀ y ∈ convexHull ℝ (A : Set R2d), inner ℝ (y - x) (e (α i - π / 2)) ≤ 0 := by
  have h2 := hα.dir i
  rw [Int.cast_add, Int.cast_one] at hx h2
  have h1 := h.normal_side hx
  rwa [h2, neg_J_e] at h1
theorem RoundAt.exists_polar (ho : RoundAt A o) (h : Hoop A k v) (hα : IsAngles k v α) (hD : 400 ≤ Metric.diam (A : Set R2d)) :
    ∃ φ, IsPolar A v α o φ := by
  obtain ⟨hs1, hs2⟩ := sqrt_facts hD
  have hδ := delta_le hD
  have hpi := Real.pi_gt_three
  have hmem : ∀ i, v i ∈ convexHull ℝ (A : Set R2d) := fun i => subset_convexHull ℝ _ (Finset.mem_coe.2 (h.mem i))
  have hlow : ∀ i, Metric.diam (A : Set R2d) / 2 - 11 / 10 * √(Metric.diam (A : Set R2d)) ≤ ‖v i - o‖ := fun i => by
    rw [← dist_eq_norm]
    exact ho.le_dist_frontier (h.segment_subset_frontier i (left_mem_segment ℝ _ _))
  have hup : ∀ i, ‖v i - o‖ ≤ Metric.diam (A : Set R2d) / 2 + 11 / 10 * √(Metric.diam (A : Set R2d)) := fun i => by
    rw [← dist_eq_norm]
    exact ho.outer _ (hmem i)
  have hpos : ∀ i, 0 < ‖v i - o‖ := fun i => lt_of_lt_of_le (by nlinarith) (hlow i)
  choose φ hφ1 hφ2 using fun i : ℤ => ho.normal_near hD (hmem (i : ZMod k)) (h.normal_side_int hα i (left_mem_segment ℝ _ _))
  choose ψ hψ1 hψ2 using fun i : ℤ =>
    ho.normal_near hD (hmem ((i + 1 : ℤ) : ZMod k)) (h.normal_side_int hα i (right_mem_segment ℝ _ _))
  have hinj : ∀ (i : ZMod k) (a b : ℝ), v i - o = ‖v i - o‖ • e a → v i - o = ‖v i - o‖ • e b → e a = e b := by
    intro i a b ha hb
    rw [ha] at hb
    rw [← ha] at hb
    exact smul_right_injective _ (hpos i).ne' (ha.symm.trans hb)
  have hψφ : ∀ i, φ (i + 1) = ψ i := by
    intro i
    apply eq_of_e_eq (hinj _ _ _ (hφ2 (i + 1)) (hψ2 i))
    have h1 := abs_le.1 ((hφ1 (i + 1)).trans hδ)
    have h2 := abs_le.1 ((hψ1 i).trans hδ)
    have h3 := hα.lo i
    have h4 := hα.hi i
    rw [abs_lt]
    constructor <;> linarith
  have hnext : ∀ i, |φ (i + 1) - (α i - π / 2)| ≤ 33 / 10 / √√(Metric.diam (A : Set R2d)) := fun i => by
    rw [hψφ]
    exact hψ1 i
  refine ⟨φ, hφ2, hφ1, hnext, ?_, ?_⟩
  · intro i
    have h1 := hφ2 (i + k)
    rw [show ((i + k : ℤ) : ZMod k) = (i : ZMod k) by push_cast; simp] at h1
    apply eq_of_e_eq
    · rw [e_add_two_pi]
      exact hinj _ _ _ h1 (hφ2 i)
    · have h2 := abs_le.1 ((hφ1 (i + k)).trans hδ)
      have h3 := abs_le.1 ((hφ1 i).trans hδ)
      rw [hα.period] at h2
      rw [abs_lt]
      constructor <;> linarith
  · intro i
    set D := Metric.diam (A : Set R2d)
    have h1 := abs_le.1 ((hφ1 i).trans hδ)
    have h2 := abs_le.1 ((hnext i).trans hδ)
    obtain ⟨p, hp⟩ : ∃ p, p = inner ℝ (v (i : ZMod k) - o) (e (α i - π / 2)) := ⟨_, rfl⟩
    have hp1 : D / 2 - 11 / 10 * √D ≤ p := by
      rw [hp]
      exact ho.le_inner_normal hD (norm_e _) (h.normal_side_int hα i (left_mem_segment ℝ _ _))
    have hp2 : p ≤ D / 2 + 11 / 10 * √D := by
      have h3 := real_inner_le_norm (v (i : ZMod k) - o) (e (α i - π / 2))
      rw [norm_e, mul_one, ← hp] at h3
      exact h3.trans (hup _)
    have hp3 : p = ‖v (i : ZMod k) - o‖ * ‖v ((i + 1 : ℤ) : ZMod k) - o‖ * Real.sin (φ (i + 1) - φ i) := by
      have h3 : cross (v (i : ZMod k) - o) (v ((i + 1 : ℤ) : ZMod k) - o) = p := by
        rw [show v ((i + 1 : ℤ) : ZMod k) - o = (v ((i + 1 : ℤ) : ZMod k) - v (i : ZMod k)) + (v (i : ZMod k) - o) by abel, hα.dir,
          cross_add_right, cross_self, add_zero, cross_e_right, hp]
      rw [← h3]
      conv_lhs => rw [hφ2 i, hφ2 (i + 1), cross_smul_left, cross_smul_right, cross_e_e]
      ring
    have hp0 : 0 < p := lt_of_lt_of_le (by nlinarith) hp1
    have hΔ0 : 0 < φ (i + 1) - φ i := by
      by_contra hneg
      have h4 := Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 hneg) (by linarith)
      have h5 := mul_nonpos_of_nonneg_of_nonpos (mul_pos (hpos (i : ZMod k)) (hpos ((i + 1 : ℤ) : ZMod k))).le h4
      linarith
    have h6 := hlow (i : ZMod k)
    have h7 := hup (i : ZMod k)
    have h8 := hlow ((i + 1 : ℤ) : ZMod k)
    have h9 := hup ((i + 1 : ℤ) : ZMod k)
    rw [← hs2] at hp1 hp2 h6 h7 h8 h9 ⊢
    simp only [Real.sqrt_sq (by linarith : 0 ≤ √D)] at hp1 hp2 h6 h7 h8 h9 ⊢
    exact step_number hs1 h6 h7 h8 h9 hp1 hp2 hΔ0 (by linarith) hp3
section Shift
variable {f : ℤ → ℝ}
theorem shift_int (hp : ∀ i, f (i + k) = f i + 2 * π) (i q : ℤ) : f (i + k * q) = f i + 2 * π * q := by
  induction q using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show i + (k : ℤ) * (n + 1) = i + k * n + k by ring, hp, ih]
    push_cast
    ring
  | pred n ih =>
    have h1 := hp (i + k * (-n - 1))
    rw [show i + (k : ℤ) * (-n - 1) + k = i + k * -n by ring, ih] at h1
    push_cast at h1 ⊢
    linarith
theorem exists_first (hf : StrictMono f) (hp : ∀ i, f (i + k) = f i + 2 * π) (a : ℝ) : ∃ m, f (m - 1) < a ∧ a ≤ f m := by
  have hpi : 0 < 2 * π := by positivity
  obtain ⟨q, hq⟩ := exists_int_gt ((a - f 0) / (2 * π))
  obtain ⟨q', hq'⟩ := exists_int_lt ((a - f 0) / (2 * π))
  rw [div_lt_iff₀ hpi] at hq
  rw [lt_div_iff₀ hpi] at hq'
  obtain ⟨m, hm1, hm2⟩ := Int.exists_least_of_bdd (P := fun m => a ≤ f m)
    ⟨0 + k * q', fun z hz => by
      by_contra hlt
      have h1 := hf (not_le.1 hlt)
      rw [shift_int hp] at h1
      linarith⟩
    ⟨0 + k * q, by rw [shift_int hp]; linarith⟩
  refine ⟨m, ?_, hm1⟩
  by_contra hge
  have := hm2 (m - 1) (not_lt.1 hge)
  omega
theorem exists_run (hf : StrictMono f) (hp : ∀ i, f (i + k) = f i + 2 * π) {a b : ℝ} (hab : a ≤ b) (hb : b ≤ a + 2 * π) :
    ∃ m n : ℤ, m ≤ n ∧ n ≤ m + k ∧ (∀ i, (a ≤ f i ∧ f i < b) ↔ (m ≤ i ∧ i < n)) ∧
      f (m - 1) < a ∧ a ≤ f m ∧ f (n - 1) < b ∧ b ≤ f n := by
  obtain ⟨m, hm1, hm2⟩ := exists_first hf hp a
  obtain ⟨n, hn1, hn2⟩ := exists_first hf hp b
  refine ⟨m, n, ?_, ?_, ?_, hm1, hm2, hn1, hn2⟩
  · have := hf.lt_iff_lt.1 (hm1.trans_le (hab.trans hn2))
    omega
  · have h1 : f (n - 1) < f (m + k) := by
      rw [hp]
      linarith
    have := hf.lt_iff_lt.1 h1
    omega
  · intro i
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := hf.lt_iff_lt.1 (hm1.trans_le h1)
      have h4 := hf.lt_iff_lt.1 (h2.trans_le hn2)
      omega
    · rintro ⟨h1, h2⟩
      exact ⟨hm2.trans (hf.monotone h1), (hf.monotone (by omega : i ≤ n - 1)).trans_lt hn1⟩
end Shift
namespace IsPolar
theorem strictMono (hφ : IsPolar A v α o φ) (hD : 400 ≤ Metric.diam (A : Set R2d)) : StrictMono φ := by
  obtain ⟨hs1, -⟩ := sqrt_facts hD
  refine strictMono_int_of_lt_succ fun i => ?_
  have h1 := (abs_le.1 (hφ.step i)).1
  have h2 : 9 / √(Metric.diam (A : Set R2d)) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have h3 : 0 < Metric.diam (A : Set R2d) / 2 * (φ (i + 1) - φ i) := by linarith
  have := pos_of_mul_pos_right h3 (by linarith)
  linarith
theorem abs_sum_sub_le (hφ : IsPolar A v α o φ) (i : ℤ) (n : ℕ) :
    |Metric.diam (A : Set R2d) / 2 * (φ (i + n) - φ i) - n| ≤ n * (9 / √(Metric.diam (A : Set R2d))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := hφ.step (i + n)
    rw [show (i + (n + 1 : ℕ) : ℤ) = i + n + 1 by push_cast; ring]
    rw [abs_le] at *
    push_cast
    constructor <;> linarith
theorem abs_sum_sub_le' (hφ : IsPolar A v α o φ) {i j : ℤ} (hij : i ≤ j) :
    |Metric.diam (A : Set R2d) / 2 * (φ j - φ i) - ((j : ℝ) - i)| ≤ ((j : ℝ) - i) * (9 / √(Metric.diam (A : Set R2d))) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = i + n := ⟨(j - i).toNat, by omega⟩
  have h1 := hφ.abs_sum_sub_le i n
  push_cast
  rwa [add_sub_cancel_left]
theorem le_card (hφ : IsPolar A v α o φ) (h : Hoop A k v) (hD : 400 ≤ Metric.diam (A : Set R2d)) :
    π * Metric.diam (A : Set R2d) - 9 * π * √(Metric.diam (A : Set R2d)) ≤ k := by
  obtain ⟨hs1, hs2⟩ := sqrt_facts hD
  have h1 := (abs_le.1 (hφ.abs_sum_sub_le 0 k)).2
  have h2 := h.card_le_pi_mul_diam
  rw [hφ.period, add_sub_cancel_left] at h1
  have hs0 : 0 < √(Metric.diam (A : Set R2d)) := by linarith
  have h3 : (k : ℝ) * (9 / √(Metric.diam (A : Set R2d))) ≤ 9 * π * √(Metric.diam (A : Set R2d)) := by
    rw [← mul_div_assoc, div_le_iff₀ hs0]
    have : 9 * π * √(Metric.diam (A : Set R2d)) * √(Metric.diam (A : Set R2d)) = 9 * (π * Metric.diam (A : Set R2d)) := by
      rw [mul_assoc, ← sq, hs2]
      ring
    linarith
  linarith
theorem err_le (h : Hoop A k v) (hD : 400 ≤ Metric.diam (A : Set R2d)) {x : ℝ} (hx : x ≤ k + 1) :
    x * (9 / √(Metric.diam (A : Set R2d))) ≤ 28.3 * √(Metric.diam (A : Set R2d)) + 1 / 2 := by
  obtain ⟨hs1, hs2⟩ := sqrt_facts hD
  have h2 := h.card_le_pi_mul_diam
  have hpi := Real.pi_lt_d4
  set s := √(Metric.diam (A : Set R2d))
  have hs0 : 0 < s := by linarith
  rw [← hs2] at h2
  rw [← mul_div_assoc, div_le_iff₀ hs0]
  nlinarith
theorem count_polar (hφ : IsPolar A v α o φ) (h : Hoop A k v) (hD : 400 ≤ Metric.diam (A : Set R2d)) {a b : ℝ} (hab : a ≤ b)
    (hb : b ≤ a + 2 * π) : ∃ m n : ℤ, m ≤ n ∧ n ≤ m + k ∧ (∀ i, (a ≤ φ i ∧ φ i < b) ↔ (m ≤ i ∧ i < n)) ∧
      |((n : ℝ) - m) - Metric.diam (A : Set R2d) / 2 * (b - a)| ≤ 30 * √(Metric.diam (A : Set R2d)) := by
  obtain ⟨hs1, hs2⟩ := sqrt_facts hD
  obtain ⟨m, n, h1, h2, h3, h4, h5, h6, h7⟩ := exists_run (hφ.strictMono hD) hφ.period hab hb
  refine ⟨m, n, h1, h2, h3, ?_⟩
  have h2' : (n : ℝ) ≤ m + k := by exact_mod_cast h2
  have hR : 0 ≤ Metric.diam (A : Set R2d) / 2 := by linarith
  have low := (abs_le.1 (hφ.abs_sum_sub_le' (by omega : m - 1 ≤ n))).2
  have low2 := err_le h hD (x := (n : ℝ) - ((m - 1 : ℤ) : ℝ)) (by push_cast; linarith)
  have low3 := mul_le_mul_of_nonneg_left (by linarith : b - a ≤ φ n - φ (m - 1)) hR
  push_cast at low low2
  rw [abs_le]
  refine ⟨by linarith, ?_⟩
  rcases h1.eq_or_lt with rfl | hlt
  · have := mul_nonneg hR (sub_nonneg.2 hab)
    linarith
  · have up := (abs_le.1 (hφ.abs_sum_sub_le' (by omega : m ≤ n - 1))).1
    have up2 := err_le h hD (x := ((n - 1 : ℤ) : ℝ) - m) (by push_cast; linarith)
    have up3 := mul_le_mul_of_nonneg_left (by linarith : φ (n - 1) - φ m ≤ b - a) hR
    push_cast at up up2
    linarith
theorem count_directions (hφ : IsPolar A v α o φ) (h : Hoop A k v) (hα : IsAngles k v α) (hD : 400 ≤ Metric.diam (A : Set R2d)) {a b : ℝ}
    (hab : a ≤ b) (hb : b ≤ a + 2 * π) : ∃ m n : ℤ, m ≤ n ∧ n ≤ m + k ∧ (∀ i, (a ≤ α i ∧ α i < b) ↔ (m ≤ i ∧ i < n)) ∧
      |((n : ℝ) - m) - Metric.diam (A : Set R2d) / 2 * (b - a)| ≤
        10 * (Metric.diam (A : Set R2d) / √√(Metric.diam (A : Set R2d))) := by
  obtain ⟨hs1, hs2⟩ := sqrt_facts hD
  obtain ⟨m, n, h1, h2, h3, h4, h5, h6, h7⟩ := exists_run hα.strictMono hα.period hab hb
  refine ⟨m, n, h1, h2, h3, ?_⟩
  have h2' : (n : ℝ) ≤ m + k := by exact_mod_cast h2
  have near := fun i => abs_le.1 (hφ.near i)
  have low := (abs_le.1 (hφ.abs_sum_sub_le' (by omega : m - 1 ≤ n))).2
  have low2 := err_le h hD (x := (n : ℝ) - ((m - 1 : ℤ) : ℝ)) (by push_cast; linarith)
  set D := Metric.diam (A : Set R2d)
  have hR : 0 ≤ D / 2 := by linarith
  have ht : (4.47 : ℝ) ≤ √√D := Real.le_sqrt_of_sq_le (by linarith)
  have ht2 : √√D ^ 2 = √D := Real.sq_sqrt (by linarith)
  set t := √√D
  have ht0 : 0 < t := by linarith
  have hDt : D / t = t ^ 3 := by
    rw [div_eq_iff ht0.ne', ← hs2, ← ht2]
    ring
  have hδ : D / 2 * (2 * (33 / 10 / t)) = 33 / 10 * t ^ 3 := by
    rw [← hDt]
    ring
  have hnum : 28.3 * √D + 2 ≤ 67 / 10 * t ^ 3 := by
    rw [← ht2]
    nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg t)]
  rw [hDt]
  have low3 := mul_le_mul_of_nonneg_left
    (by linarith [(near n).1, (near (m - 1)).2] : b - a - 2 * (33 / 10 / t) ≤ φ n - φ (m - 1)) hR
  rw [mul_sub, hδ] at low3
  push_cast at low low2
  have ht3 : 0 < t ^ 3 := by positivity
  rw [abs_le]
  refine ⟨by linarith, ?_⟩
  rcases h1.eq_or_lt with rfl | hlt
  · have := mul_nonneg hR (sub_nonneg.2 hab)
    linarith
  · have up := (abs_le.1 (hφ.abs_sum_sub_le' (by omega : m ≤ n - 1))).1
    have up2 := err_le h hD (x := ((n - 1 : ℤ) : ℝ) - m) (by push_cast; linarith)
    have up3 := mul_le_mul_of_nonneg_left
      (by linarith [(near (n - 1)).2, (near m).1] : φ (n - 1) - φ m ≤ b - a + 2 * (33 / 10 / t)) hR
    rw [mul_add, hδ] at up3
    push_cast at up up2
    linarith
end IsPolar
theorem card_directions [NeZero k] (hα : IsAngles k v α) {a b : ℝ} {m n : ℤ} (hn : n ≤ m + k)
    (hmn : ∀ i, (a ≤ α i ∧ α i < b) ↔ (m ≤ i ∧ i < n)) :
    (Finset.univ.filter fun i : ZMod k => ∃ β, a ≤ β ∧ β < b ∧ v (i + 1) - v i = e β).card = (n - m).toNat := by
  rw [← Int.card_Ico, ← Finset.card_image_of_injOn (s := Finset.Ico m n) (f := fun i : ℤ => (i : ZMod k))]
  · congr 1
    ext i
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨-, β, h1, h2, h3⟩
      obtain ⟨j, rfl⟩ := ZMod.intCast_surjective i
      have h4 := hα.dir j
      rw [Int.cast_add, Int.cast_one, h3] at h4
      have h5 : Real.cos (α j - β) = 1 := by rw [← inner_e_e, h4, real_inner_self_eq_norm_sq, norm_e, one_pow]
      obtain ⟨q, hq⟩ := (Real.cos_eq_one_iff _).1 h5
      have h6 := shift_int hα.period j (-q)
      have h7 : α (j + k * -q) = β := by
        rw [h6]
        push_cast
        linarith
      refine ⟨j + k * -q, Finset.mem_Ico.2 ((hmn _).1 (by rw [h7]; exact ⟨h1, h2⟩)), ?_⟩
      push_cast
      simp
    · rintro ⟨j, hj, rfl⟩
      have h1 := (hmn j).2 (Finset.mem_Ico.1 hj)
      refine ⟨Finset.mem_univ _, α j, h1.1, h1.2, ?_⟩
      rw [← hα.dir, Int.cast_add, Int.cast_one]
  · intro i hi j hj hij
    have h1 := Finset.mem_Ico.1 (Finset.mem_coe.1 hi)
    have h2 := Finset.mem_Ico.1 (Finset.mem_coe.1 hj)
    have h3 := (ZMod.intCast_eq_intCast_iff_dvd_sub i j k).1 hij
    have h4 := Int.eq_zero_of_abs_lt_dvd h3 (by rw [abs_lt]; constructor <;> omega)
    omega
end E99Hoop
end

section -- Erdos99Lean.K5Outer
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
noncomputable def capRattlers (A : Finset R2d) : Finset R2d :=
  (rattlers A).filter (fun x => x ∉ interior (convexHull ℝ (diamPoints A : Set R2d)))
noncomputable def longEdgesT (A : Finset R2d) : Finset (R2d × R2d) :=
  (edgesT A).filter (fun p => 1 < dist p.1 p.2)
noncomputable def pocketRattlers (A : Finset R2d) (v w : R2d) : Finset R2d :=
  (rattlers A).filter (fun x => Erdos99.toC x ∈ pocket A v w)
def C5aCaps : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ θ : ℝ, 0 < θ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset R2d,
    IsLexMinimalOptimum n A →
    (∀ v w : R2d, IsEdgeT A v w → dist v w ≤ ε * Metric.diam (A : Set R2d)) →
    ((capRattlers A).card : ℝ) ≤ (ε * Real.tan (Real.arcsin ε) + θ) * (n : ℝ)
def B42Pockets : Prop :=
  ∀ η : ℝ, 0 < η → ∀ θ : ℝ, 0 < θ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset R2d,
    IsLexMinimalOptimum n A →
    ((((longEdgesT A).filter (fun p => dist p.1 p.2 ≤ η * Metric.diam (A : Set R2d))).biUnion
      (fun p => pocketRattlers A p.1 p.2)).card : ℝ) ≤ (883 / 100 * η + θ) * (n : ℝ)
theorem toC_mem_interior_hull_iff {A : Finset R2d} (hA : IsNormalForm A) (hTC : diamPoints A ⊆ core A)
    (x : R2d) :
    Erdos99.toC x ∈ interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)) ↔
      x ∈ interior (convexHull ℝ (diamPoints A : Set R2d)) := by
  have key : ∀ y : R2d, (Erdos99.toC.toHomeomorph : R2d → ℂ) y = Erdos99.toC y := fun y => rfl
  have hpre : (Erdos99.toC.toHomeomorph : R2d → ℂ) ⁻¹' convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ) =
      convexHull ℝ (core A : Set R2d) := by
    ext y
    rw [Set.mem_preimage, key]
    exact toC_mem_convexHull_iff (core A) y
  have h := Erdos99.toC.toHomeomorph.preimage_interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ))
  rw [hpre, hA.convexHull_core_eq hTC] at h
  constructor
  · intro hx
    have hx' : x ∈ (Erdos99.toC.toHomeomorph : R2d → ℂ) ⁻¹'
        interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)) := by
      rw [Set.mem_preimage, key]
      exact hx
    rw [h] at hx'
    exact hx'
  · intro hx
    rw [← h, Set.mem_preimage, key] at hx
    exact hx
theorem not_mem_openSegment_of_interior {A : Finset R2d} {v w : R2d}
    (hs : Erdos99.IsCcwHullSide (core A) v w) {z : ℂ}
    (hz : z ∈ interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ))) :
    z ∉ openSegment ℝ (Erdos99.toC v) (Erdos99.toC w) := by
  intro hzs
  have hab : Erdos99.toC v ≠ Erdos99.toC w := Erdos99.toC.injective.ne hs.2.2.1
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
  obtain ⟨y, hyb, hyim⟩ := exists_right_point hab hzs hρ
  have h1 := im_wc_nonneg_of_mem_convexHull hs (interior_subset (hball hyb))
  linarith
theorem IsLexMinimalOptimum.exists_pocket_of_outer {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hFb : ¬ Bornology.IsBounded F) {x : R2d}
    (hxF : Erdos99.toC x ∈ F) (hxI : x ∈ interior (convexHull ℝ (diamPoints A : Set R2d))) :
    ∃ p ∈ longEdgesT A, Erdos99.toC x ∈ pocket A p.1 p.2 := by
  have hA := h.isNormalForm
  have hsep := h.1.isOptimal.sep
  have hTC := diamPoints_subset_core n A h
  have hP := hA.primeEdges_isPlaneGraph hsep
  have hF' : F ∈ EstablishedExternalResults.faces (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) := hF
  have hxK : Erdos99.toC x ∈ interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)) :=
    (toC_mem_interior_hull_iff hA hTC x).2 hxI
  have hxG : Erdos99.toC x ∉
      EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) :=
    face_subset_compl' hF' hxF
  have hvS : ∀ {v w : R2d}, Erdos99.IsCcwHullSide (core A) v w →
      Erdos99.toC v ∈ Erdos99.cVerts (core A) ∧ Erdos99.toC w ∈ Erdos99.cVerts (core A) := by
    intro v w hs
    constructor
    · rw [Erdos99.mem_cVerts, LinearIsometryEquiv.symm_apply_apply]
      exact Erdos99.mem_of_mem_hullVertices hs.1
    · rw [Erdos99.mem_cVerts, LinearIsometryEquiv.symm_apply_apply]
      exact Erdos99.mem_of_mem_hullVertices hs.2.1
  have hxD : Erdos99.toC x ∉ EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (primeEdges A) := by
    intro hD
    unfold EstablishedExternalResults.drawing at hD hxG
    rcases (Set.mem_union _ _ _).1 hD with hD | hD
    · exact hxG (Set.mem_union_left _ hD)
    · rw [Set.mem_iUnion₂] at hD
      obtain ⟨e, he, hze⟩ := hD
      rcases (mem_primeEdges A e).1 he with ⟨a, ha, b, hb, hab, rfl⟩ | ⟨v, w, hs, rfl⟩
      · exact hxG (Set.mem_union_right _
          (Set.mem_iUnion₂.2 ⟨_, (mk_mem_cUnitEdges (core A) a b).2 ⟨ha, hb, hab⟩, hze⟩))
      · rw [EstablishedExternalResults.edgeSeg_mk, ← insert_endpoints_openSegment] at hze
        rcases Set.mem_insert_iff.1 hze with h1 | h1
        · rw [h1] at hxG
          exact hxG (Set.mem_union_left _ (Finset.mem_coe.2 (hvS hs).1))
        · rcases Set.mem_insert_iff.1 h1 with h2 | h2
          · rw [h2] at hxG
            exact hxG (Set.mem_union_left _ (Finset.mem_coe.2 (hvS hs).2))
          · exact not_mem_openSegment_of_interior hs hxK h2
  have hint : (interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ))).Nonempty := ⟨_, hxK⟩
  have hKc : IsCompact (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)) :=
    (Erdos99.cVerts (core A)).finite_toSet.isCompact_convexHull ℝ
  obtain ⟨f, hfdef⟩ : ∃ f : Set ℂ, f = connectedComponentIn
      (EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (primeEdges A))ᶜ (Erdos99.toC x) :=
    ⟨_, rfl⟩
  have hf : f ∈ EstablishedExternalResults.faces (Erdos99.cVerts (core A)) (primeEdges A) :=
    EstablishedExternalResults.mem_faces_iff.2 ⟨_, hxD, hfdef⟩
  have hxf : Erdos99.toC x ∈ f := by
    rw [hfdef]
    exact mem_connectedComponentIn hxD
  have hfI : f ⊆ interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)) := by
    have hfD := face_subset_compl' hf
    have hsplit : f ⊆ interior (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)) ∪
        (convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ))ᶜ := by
      intro q hq
      by_cases hqK : q ∈ convexHull ℝ (Erdos99.cVerts (core A) : Set ℂ)
      · left
        by_contra hqi
        exact hfD hq (hA.mem_primeDrawing_of_frontier hint hqK hqi)
      · exact Or.inr hqK
    have hfpre : IsPreconnected f := by
      rw [hfdef]
      exact isPreconnected_connectedComponentIn
    exact hfpre.subset_left_of_subset_union isOpen_interior hKc.isClosed.isOpen_compl
      (Set.disjoint_left.2 (fun y hy hyc => hyc (interior_subset hy))) hsplit ⟨_, hxf, hxK⟩
  have hfb : Bornology.IsBounded f := hKc.isBounded.subset (hfI.trans interior_subset)
  have hf2 := EstablishedExternalResults.mem_faces_bdryEdges hP hf
  by_cases hall : ∀ e ∈ EstablishedExternalResults.bdryEdges (primeEdges A) f, e ∈ Erdos99.cUnitEdges (core A)
  ·
    exfalso
    apply hFb
    have hsub : EstablishedExternalResults.drawing (Erdos99.cVerts (core A))
        (EstablishedExternalResults.bdryEdges (primeEdges A) f) ⊆
        EstablishedExternalResults.drawing (Erdos99.cVerts (core A)) (Erdos99.cUnitEdges (core A)) :=
      EstablishedExternalResults.drawing_mono (fun e he => hall e he)
    have hxB : Erdos99.toC x ∉ EstablishedExternalResults.drawing (Erdos99.cVerts (core A))
        (EstablishedExternalResults.bdryEdges (primeEdges A) f) := fun hB => hxG (hsub hB)
    have hg : connectedComponentIn (EstablishedExternalResults.drawing (Erdos99.cVerts (core A))
        (EstablishedExternalResults.bdryEdges (primeEdges A) f))ᶜ (Erdos99.toC x) ∈
        EstablishedExternalResults.faces (Erdos99.cVerts (core A))
          (EstablishedExternalResults.bdryEdges (primeEdges A) f) :=
      EstablishedExternalResults.mem_faces_iff.2 ⟨_, hxB, rfl⟩
    have hfg := face_eq_of_mem hf2 hg hxf (mem_connectedComponentIn hxB)
    have hFpre : IsPreconnected F := by
      obtain ⟨y, -, rfl⟩ := EstablishedExternalResults.mem_faces_iff.1 hF'
      exact isPreconnected_connectedComponentIn
    have hFsub : F ⊆ f := by
      rw [hfg]
      exact hFpre.subset_connectedComponentIn hxF
        (fun y hy => Set.mem_compl (fun hyB => face_subset_compl' hF' hy (hsub hyB)))
    exact hfb.subset hFsub
  ·
    push Not at hall
    obtain ⟨e, heB, heU⟩ := hall
    have heP : e ∈ primeEdges A := (Finset.mem_filter.1 heB).1
    rcases (mem_primeEdges A e).1 heP with ⟨a, ha, b, hb, hab, rfl⟩ | ⟨v, w, hs, rfl⟩
    · exact absurd ((mk_mem_cUnitEdges (core A) a b).2 ⟨ha, hb, hab⟩) heU
    · have hvC := Erdos99.mem_of_mem_hullVertices hs.1
      have hwC := Erdos99.mem_of_mem_hullVertices hs.2.1
      have hne : dist v w ≠ 1 := fun h1 => heU ((mk_mem_cUnitEdges (core A) v w).2 ⟨hvC, hwC, h1⟩)
      have hT : IsEdgeT A v w := (hA.isCcwHullSide_core_iff_edgeT hTC v w).1 hs
      have hlong : 1 < dist v w := lt_of_le_of_ne (one_le_dist_of_edgeT hsep hT) (Ne.symm hne)
      refine ⟨(v, w), Finset.mem_filter.2 ⟨mem_edgesT.2 hT, hlong⟩, ?_⟩
      rcases (mem_bdryEdges_iff hP heP hf).1 heB with h1 | h1
      · show Erdos99.toC x ∈ pocket A v w
        unfold pocket
        rw [h1]
        exact hxf
      · exfalso
        have hab : Erdos99.toC v ≠ Erdos99.toC w := Erdos99.toC.injective.ne hs.2.2.1
        obtain ⟨z, hz⟩ := EstablishedExternalResults.exists_mem_openSegment hab
        obtain ⟨ρ, hρ, hright⟩ := leftFace_local_swap hP heP hz
        obtain ⟨y, hyb, hyim⟩ := exists_right_point hab hz hρ
        have hyL := hright y hyb hyim
        rw [h1] at hyL
        have h2 := im_wc_nonneg_of_mem_convexHull hs (interior_subset (hfI hyL))
        linarith
theorem IsLexMinimalOptimum.outer_subset {n : ℕ} {A : Finset R2d} (h : IsLexMinimalOptimum n A)
    {F : Set ℂ} (hF : F ∈ coreFaces A) (hFb : ¬ Bornology.IsBounded F) {L : ℝ}
    (hL : ∀ v w : R2d, IsEdgeT A v w → dist v w ≤ L) :
    (rattlers A).filter (fun x => Erdos99.toC x ∈ F) ⊆
      capRattlers A ∪ ((longEdgesT A).filter (fun p => dist p.1 p.2 ≤ L)).biUnion
        (fun p => pocketRattlers A p.1 p.2) := by
  intro x hx
  rw [Finset.mem_filter] at hx
  by_cases hxI : x ∈ interior (convexHull ℝ (diamPoints A : Set R2d))
  · apply Finset.mem_union_right
    obtain ⟨p, hp, hxp⟩ := h.exists_pocket_of_outer hF hFb hx.2 hxI
    rw [Finset.mem_biUnion]
    refine ⟨p, Finset.mem_filter.2 ⟨hp, hL _ _ (mem_edgesT.1 (Finset.mem_filter.1 hp).1)⟩, ?_⟩
    exact Finset.mem_filter.2 ⟨hx.1, hxp⟩
  · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx.1, hxI⟩)
theorem k5Bound_eq (x : ℝ) : k5Bound x = 883 / 100 * x + x * (x / Real.sqrt (1 - x ^ 2)) := by
  unfold k5Bound
  rw [Real.tan_arcsin]
theorem continuousAt_k5Bound {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) : ContinuousAt k5Bound x := by
  have hfun : k5Bound = fun y : ℝ => 883 / 100 * y + y * (y / Real.sqrt (1 - y ^ 2)) := by
    funext y
    exact k5Bound_eq y
  rw [hfun]
  have hs : Real.sqrt (1 - x ^ 2) ≠ 0 := by
    apply ne_of_gt
    apply Real.sqrt_pos.2
    nlinarith
  have h1 : ContinuousAt (fun y : ℝ => Real.sqrt (1 - y ^ 2)) x :=
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).continuousAt
  have h2 : ContinuousAt (fun y : ℝ => y / Real.sqrt (1 - y ^ 2)) x := continuousAt_id.div h1 hs
  have h3 : ContinuousAt (fun y : ℝ => y * (y / Real.sqrt (1 - y ^ 2))) x := continuousAt_id.mul h2
  have h4 : ContinuousAt (fun y : ℝ => 883 / 100 * y) x := continuousAt_const.mul continuousAt_id
  exact h4.add h3
theorem k5Outer_of_b42 (hBon : Bonnesen) (hC5 : C5aCaps) (hB42 : B42Pockets) : K5Outer := by
  intro δ hδ hδ1 θ hθ
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (155 * δ) ^ ((1 : ℝ) / 3) := ⟨_, rfl⟩
  rw [← hε]
  have h155 : 0 ≤ 155 * δ := by positivity
  have hε0 : 0 < ε := by
    rw [hε]
    exact Real.rpow_pos_of_pos (by positivity) _
  have hε1 : ε < 1 := by
    rw [hε]
    exact Real.rpow_lt_one h155 hδ1 (by norm_num)
  have hε3 : ε ^ 3 = 155 * δ := by
    rw [hε, ← Real.rpow_natCast, ← Real.rpow_mul h155]
    norm_num
  obtain ⟨d, hd, hdc⟩ := Metric.continuousAt_iff.1 (continuousAt_k5Bound hε0.le hε1) (θ / 2) (by positivity)
  obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = ε + min d (1 - ε) / 2 := ⟨_, rfl⟩
  have hm0 : 0 < min d (1 - ε) := lt_min hd (by linarith)
  have hm1 : min d (1 - ε) ≤ 1 - ε := min_le_right _ _
  have hm2 : min d (1 - ε) ≤ d := min_le_left _ _
  have hεε' : ε < ε' := by rw [hε']; linarith
  have hε'1 : ε' < 1 := by rw [hε']; linarith
  have hε'0 : 0 < ε' := by linarith
  have hk : k5Bound ε' < k5Bound ε + θ / 2 := by
    have hdist : dist ε' ε < d := by
      rw [Real.dist_eq, hε', add_sub_cancel_left, abs_of_pos (by linarith)]
      linarith
    have h := hdc hdist
    rw [Real.dist_eq] at h
    linarith [le_abs_self (k5Bound ε' - k5Bound ε)]
  have hε'3 : 0 < ε' ^ 3 := by positivity
  have hlt3 : ε ^ 3 < ε' ^ 3 := pow_lt_pow_left₀ hεε' hε0.le (by norm_num)
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (1 - ε ^ 3 / ε' ^ 3) / 2 := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    have : ε ^ 3 / ε' ^ 3 < 1 := (div_lt_one hε'3).2 hlt3
    linarith
  obtain ⟨N1, hN1⟩ := theoremK_asymptotic hBon hε'0 hη0
  obtain ⟨N2, hN2⟩ := hC5 ε' hε'0 hε'1 (θ / 4) (by positivity)
  obtain ⟨N3, hN3⟩ := hB42 ε' hε'0 (θ / 4) (by positivity)
  refine ⟨max (max N1 N2) (max N3 1), fun n hn A h hC F hF hFb => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : N3 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn4 : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn4
  have hL : ∀ v w : R2d, IsEdgeT A v w → dist v w ≤ ε' * Metric.diam (A : Set R2d) := by
    intro v w hT
    by_contra hcon
    push Not at hcon
    have hK := hN1 n hn1 A h v w hT hcon.le
    have hdiv : ε' ^ 3 * (ε ^ 3 / ε' ^ 3) = ε ^ 3 := mul_div_cancel₀ _ hε'3.ne'
    have key : ε' ^ 3 / 155 * (n : ℝ) * (1 - η) = (ε' ^ 3 + ε ^ 3) / 2 / 155 * n := by
      rw [hη]
      have e1 : ε' ^ 3 / 155 * (n : ℝ) * (1 - (1 - ε ^ 3 / ε' ^ 3) / 2) =
          (ε' ^ 3 + ε' ^ 3 * (ε ^ 3 / ε' ^ 3)) / 2 / 155 * n := by ring
      rw [e1, hdiv]
    have hδe : δ = ε ^ 3 / 155 := by rw [hε3]; ring
    have hgap : 0 < ((ε' ^ 3 + ε ^ 3) / 2 / 155 - δ) * (n : ℝ) := by
      refine mul_pos ?_ hnpos
      rw [hδe]
      linarith
    linarith
  have hsub := h.outer_subset hF hFb hL
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcardR : (((rattlers A).filter (fun x => Erdos99.toC x ∈ F)).card : ℝ) ≤
      ((capRattlers A).card : ℝ) +
        ((((longEdgesT A).filter (fun p => dist p.1 p.2 ≤ ε' * Metric.diam (A : Set R2d))).biUnion
          (fun p => pocketRattlers A p.1 p.2)).card : ℝ) := by
    exact_mod_cast hcard
  have hc := hN2 n hn2 A h hL
  have hp := hN3 n hn3 A h
  have hkb : k5Bound ε' = 883 / 100 * ε' + ε' * Real.tan (Real.arcsin ε') := rfl
  have hfin : (k5Bound ε' + θ / 2) * (n : ℝ) ≤ (k5Bound ε + θ) * n := by
    refine mul_le_mul_of_nonneg_right ?_ hnpos.le
    linarith
  rw [hkb] at hfin
  linarith
theorem isCaseH_of_lexMin_seq_LC15 (hR7 : RattlerFaceSeven) (hBon : Bonnesen) (hC5 : C5aCaps)
    (hB42 : B42Pockets) (hRF : RattlersPerFace) (hIso : Isoperimetric)
    {ν : ℕ → ℕ} {A : ℕ → Finset R2d} (hν : Filter.Tendsto ν Filter.atTop Filter.atTop)
    (hA : ∀ k, IsLexMinimalOptimum (ν k) (A k))
    (hδ : Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
      Filter.atTop (nhds 0)) :
    IsCaseH A :=
  isCaseH_of_lexMin_seq_LC12 hR7 (k5Outer_of_b42 hBon hC5 hB42) hRF hIso hν hA hδ
theorem caseH_of_not_G3oLex_LC15 (hR7 : RattlerFaceSeven) (hBon : Bonnesen) (hC5 : C5aCaps)
    (hB42 : B42Pockets) (hRF : RattlersPerFace) (hIso : Isoperimetric) (hG : ¬ G3oLex) :
    ∃ (ν : ℕ → ℕ) (A : ℕ → Finset R2d), Filter.Tendsto ν Filter.atTop Filter.atTop ∧
      (∀ k, IsLexMinimalOptimum (ν k) (A k)) ∧
      Filter.Tendsto (fun k : ℕ => ((core (A k)).card : ℝ) / ((ν k : ℕ) : ℝ))
        Filter.atTop (nhds 0) ∧
      IsCaseH A :=
  caseH_of_not_G3oLex_LC12 hR7 (k5Outer_of_b42 hBon hC5 hB42) hRF hIso hG
end Erdos99Lean
end

section -- E99Hoop.Slim.W4.PosES
namespace E99Hoop.Slim.W4.E
open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 (lenL slot0 part kwOf)
open E99Hoop.Slim.S02.Lev
open E99Hoop.Slim.W4.H
set_option maxRecDepth 100000 in
theorem p545_andB_iff {a b : Bool} : andB a b = true ↔ a = true ∧ b = true := LPack.and_iff
variable {n : ℕ}
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem rows_end {a θ : ℕ} {r0 r1 r2 r3 i1 i2 i3 : ℕ → ℕ → ℤ} {N0 N1 N2 N3 M1 M2 M3 : ℕ}
    (R0 : Ge n N0 ((64 : ℕ) : ℤ) (fun j l => (r0 j l + 2 ^ 16) / 2 ^ 17) (-8388608) 8388608) (R1 : Ge n N1 ((4 : ℕ) : ℤ) (fun j l => (r1 j l + 2 ^ 16) / 2 ^ 17) (-8388608) 8388608)
    (R2 : Ge n N2 ((16 : ℕ) : ℤ) (fun j l => (r2 j l + 2 ^ 16) / 2 ^ 17) (-8388608) 8388608) (R3 : Ge n N3 ((1 : ℕ) : ℤ) (fun j l => (r3 j l + 2 ^ 16) / 2 ^ 17) (-8388608) 8388608)
    (I1 : Ge n M1 ((4 : ℕ) : ℤ) (fun j l => (i1 j l + 2 ^ 16) / 2 ^ 17) (-8388608) 8388608) (I2 : Ge n M2 ((16 : ℕ) : ℤ) (fun j l => (i2 j l + 2 ^ 16) / 2 ^ 17) (-8388608) 8388608)
    (I3 : Ge n M3 ((1 : ℕ) : ℤ) (fun j l => (i3 j l + 2 ^ 16) / 2 ^ 17) (-8388608) 8388608) (hc1 : 1374389534720 ≤ c0D a θ) (hc2 : c0D a θ ≤ 3023656976384)
    (ok : xOKN (cmOf n) (Nat.add (Nat.mul 32312 N0) (Nat.mul (c0D a θ) (cmD n).on)) N1 N2 N3 M1 M2 M3 = true) {j l x : ℕ} (hj : j < n) (hl : l < 24) (hx : x < 24) :
    r0 j l * ctv 0 + (r1 j l * ctv x + i1 j l * -snv x) + (r2 j l * ctv (2 * x) + i2 j l * -snv (2 * x)) + (r3 j l * ctv (3 * x) + i3 j l * -snv (3 * x)) + 32312 * a ≤ θ := by
  have hK : (2 : ℤ) ^ 17 * (c0D a θ : ℕ) ≥ 288230386750259200 + 32312 * a - θ - 131071 := by
    have e : c0D a θ = (288230386750259200 + 32312 * a - θ) / 131072 := by
      show Nat.shiftRight (Nat.sub (Nat.add 288230386750259200 (Nat.mul 32312 a)) θ) 17 = _
      rw [Nat.shiftRight_eq, Nat.shiftRight_eq_div_pow]; rfl
    rw [e] at hc1 ⊢
    push_cast
    omega
  have hon : Ge n (Nat.mul (c0D a θ) (cmD n).on) 0 (fun _ _ => (c0D a θ : ℤ)) (c0D a θ) (c0D a θ) := by
    refine ⟨?_, fun _ _ _ _ => ⟨le_rfl, le_rfl⟩⟩
    have e : (cmD n).on = rep 42 24 * rep 1024 n := by
      show Nat.mul (repS 42 24) (repR n n) = _
      rw [repS_eq, repR_eq]; rfl
    rw [pn_const, Nat.mul_eq, Nat.cast_mul, e, Nat.cast_mul]; ring
  have hR := ((R0.mul 32312).add hon).mono (G' := 32312 * 64) (w' := fun j l => 32312 * ((r0 j l + 2 ^ 16) / 2 ^ 17) + (c0D a θ : ℤ))
    (lo' := -(32312 * 8388608) + 1374389534720) (hi' := 32312 * 8388608 + 3023656976384) (by norm_num)
    (by have : (1374389534720 : ℤ) ≤ (c0D a θ : ℕ) := by exact_mod_cast hc1
        norm_num; linarith)
    (by have : ((c0D a θ : ℕ) : ℤ) ≤ 3023656976384 := by exact_mod_cast hc2
        norm_num; linarith) (fun _ _ _ _ => by norm_num)
  have fin := xOKD_lt hR (R1.mono (by norm_num) le_rfl le_rfl fun _ _ _ _ => rfl) (R2.mono (by norm_num) le_rfl le_rfl fun _ _ _ _ => rfl)
    (R3.mono (by norm_num) le_rfl le_rfl fun _ _ _ _ => rfl) (I1.mono (by norm_num) le_rfl le_rfl fun _ _ _ _ => rfl)
    (I2.mono (by norm_num) le_rfl le_rfl fun _ _ _ _ => rfl) (I3.mono (by norm_num) le_rfl le_rfl fun _ _ _ _ => rfl) ok hj hl hx
  have c0' := cut_mulD (r0 j l) (ctv 0)
  have c1 := cut_mulD (r1 j l) (ctv x)
  have c2 := cut_mulD (i1 j l) (-snv x)
  have c3 := cut_mulD (r2 j l) (ctv (2 * x))
  have c4 := cut_mulD (i2 j l) (-snv (2 * x))
  have c5 := cut_mulD (r3 j l) (ctv (3 * x))
  have c6 := cut_mulD (i3 j l) (-snv (3 * x))
  have hs := scal_sum x hx
  rw [abs_neg] at c2 c4 c6
  have ct0 : ctv 0 = 32312 := by decide
  beta_reduce at fin
  rw [ct0] at c0' hs ⊢
  generalize (r0 j l + 2 ^ 16) / 2 ^ 17 = A0 at c0' fin
  generalize (r1 j l + 2 ^ 16) / 2 ^ 17 = A1 at c1 fin
  generalize (i1 j l + 2 ^ 16) / 2 ^ 17 = B1 at c2 fin
  generalize (r2 j l + 2 ^ 16) / 2 ^ 17 = A2 at c3 fin
  generalize (i2 j l + 2 ^ 16) / 2 ^ 17 = B2 at c4 fin
  generalize (r3 j l + 2 ^ 16) / 2 ^ 17 = A3 at c5 fin
  generalize (i3 j l + 2 ^ 16) / 2 ^ 17 = B3 at c6 fin
  have c0'' : (32312 : ℤ) = |32312| := by norm_num
  rw [← c0''] at hs
  norm_num at c0' c1 c2 c3 c4 c5 c6 fin hK ⊢
  linarith [hs, c0', c1, c2, c3, c4, c5, c6, fin, hK]
set_option maxRecDepth 100000 in
theorem clE_abs (w : PairCert.Wave) (l : ℕ) :
    |clE w l| ≤ ((Nat.add (cosF w.q (if l ≤ 12 then l else l - 12)).v (sinF false w.q (if l ≤ 12 then l else l - 12)).v : ℕ) : ℤ) := by
  have hc : ∀ y, |ctv (w.q * y)| = ((cosF w.q y).v : ℤ) := fun y => by rw [← cosF_z, SIabs]
  have hs : ∀ y, |snv (w.q * y)| = ((sinF false w.q y).v : ℤ) := fun y => by
    have h := SIabs (sinF false w.q y)
    rw [sinF_z] at h
    simpa using h
  have p1 : ∀ y, (0 : ℤ) ≤ (cosF w.q y).v := fun _ => Int.natCast_nonneg _
  have p2 : ∀ y, (0 : ℤ) ≤ (sinF false w.q y).v := fun _ => Int.natCast_nonneg _
  rw [Nat.add_eq, Nat.cast_add]
  unfold clE
  split_ifs
  · rw [hc]; linarith [p2 l]
  · rw [hs]; linarith [p1 (l - 12)]
  · rw [abs_neg, hs]; linarith [p1 (l - 12)]
variable {Z : ℕ} {u : ℕ → ℤ} {d : ℕ → ℕ → ℤ} {gs : List (List PairCert.Wave)}
set_option maxRecDepth 100000 in
theorem rowX_le (e j l : ℕ) : ∀ (g : List PairCert.Wave) (st : ℕ), (∀ i, st ≤ i → i < st + g.length → |d (2 * i + e) j| ≤ 2 ^ 22) →
    |rowX d e g st j l| ≤ 2 ^ 22 * ((sumL (mapL (fun w : PairCert.Wave => Nat.add (cosF w.q (if l ≤ 12 then l else l - 12)).v (sinF false w.q (if l ≤ 12 then l else l - 12)).v) g) : ℕ) : ℤ)
  | [], st, _ => by simp [rowX, gsum]
  | w :: g, st, h => by
    have h1 := rowX_le e j l g (st + 1) fun i h1 h2 => h i (by omega) (by simp only [List.length_cons]; omega)
    have h2 := h st le_rfl (by simp only [List.length_cons]; omega)
    have h3 := clE_abs w l
    have e1 : rowX d e (w :: g) st j l = d (2 * st + e) j * clE w l + rowX d e g (st + 1) j l := rfl
    have e2 : ∀ f : PairCert.Wave → ℕ, sumL (mapL f (w :: g)) = f w + sumL (mapL f g) := fun _ => rfl
    rw [e1, e2, Nat.cast_add, mul_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ h1)
    rw [abs_mul]
    exact mul_le_mul h2 h3 (abs_nonneg _) (by positivity)
set_option maxRecDepth 100000 in
theorem ylE_lt {l : ℕ} (h : l < 24) : ylE l < 24 := by unfold ylE; split_ifs <;> omega
set_option maxRecDepth 100000 in
theorem pair_Ge (hn : 0 < n) (hZ : IsPack 32 (32 * n) Z u) (hu0 : ∀ i < 32 * n, 0 ≤ u i) (hu1 : ∀ i < 32 * n, u i < 2 ^ 23)
    (hd : ∀ k < 30, ∀ j < n, u (32 * j + k) = d k j + 2 ^ 22) {p st g : ℕ} (hg : 1 ≤ g) (hl : (gs.getD p []).length ≤ 8) (hs : st + (gs.getD p []).length ≤ 15)
    (hq : ∀ w ∈ gs.getD p [], w.q < 4)
    (hy : ∀ y < 24, sumL (mapL (fun w : PairCert.Wave => Nat.add (cosF w.q y).v (sinF false w.q y).v) (gs.getD p [])) ≤ 262143) :
    Ge n (cutE (ceOf n) (cmD n) g (reE (ceOf n) (rowE (ceOf n) Z 0 (gs.getD p []) st) (rowE (ceOf n) Z 1 (gs.getD p []) st))) g
        (fun j l => (rvN d (tNG false (gs.getD p []) st) j (ylE l) + 2 ^ 16) / 2 ^ 17) (-8388608) 8388608 ∧
      Ge n (cutE (ceOf n) (cmD n) g (imE (ceOf n) (rowE (ceOf n) Z 0 (gs.getD p []) st) (rowE (ceOf n) Z 1 (gs.getD p []) st))) g
        (fun j l => (rvN d (tNG true (gs.getD p []) st) j (ylE l) + 2 ^ 16) / 2 ^ 17) (-8388608) 8388608 := by
  have hdb : ∀ k < 30, ∀ j < n, |d k j| ≤ 2 ^ 22 := fun k hk j hj => by
    have h1 := hu0 (32 * j + k) (by omega)
    have h2 := hu1 (32 * j + k) (by omega)
    rw [hd k hk j hj] at h1 h2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hU := rowE_val hn hZ hu0 hu1 hd (e := 0) (by norm_num) hl hs hq
  have hW := rowE_val hn hZ hu0 hu1 hd (e := 1) (by norm_num) hl hs hq
  have hx : ∀ e < 2, ∀ j < n, ∀ l < 24, |rowX d e (gs.getD p []) st j l| ≤ 2 ^ 40 := fun e he j hj l hl' => by
    have h1 := rowX_le (d := d) e j l (gs.getD p []) st fun i _ h2 => hdb _ (by omega) j hj
    have h2 := hy (if l ≤ 12 then l else l - 12) (by split_ifs <;> omega)
    have h3 : ((sumL (mapL (fun w : PairCert.Wave => Nat.add (cosF w.q (if l ≤ 12 then l else l - 12)).v (sinF false w.q (if l ≤ 12 then l else l - 12)).v) (gs.getD p [])) : ℕ) : ℤ) ≤ 262143 := by
      exact_mod_cast h2
    calc _ ≤ _ := h1
      _ ≤ 2 ^ 22 * 262143 := by linarith
      _ ≤ 2 ^ 40 := by norm_num
  have hr : ∀ im : Bool, ∀ j < n, ∀ l < 24, |rvN d (tNG im (gs.getD p []) st) j (ylE l)| ≤ 2 ^ 40 := fun im j hj l hl' => by
    have hm := tNG_mem im (gs.getD p []) st
    have h1 := list_abs (M := 2 ^ 22) (fun t : Tn => d t.k j) (fun t : Tn => (fN t (ylE l)).z) (tNG im (gs.getD p []) st)
      (fun t ht => hdb _ (by have := (hm t ht).1; omega) j hj) (by norm_num)
    rw [tNG_abs] at h1
    have h2 : ((sumL (mapL (fun w : PairCert.Wave => Nat.add (cosF w.q (ylE l)).v (sinF false w.q (ylE l)).v) (gs.getD p [])) : ℕ) : ℤ) ≤ 262143 := by exact_mod_cast hy _ (ylE_lt hl')
    calc _ ≤ _ := h1
      _ ≤ 2 ^ 22 * 262143 := by linarith
      _ ≤ 2 ^ 40 := by norm_num
  constructor
  · exact cutE_Ge hn hg (r := fun j l => rvN d (tNG false (gs.getD p []) st) j (ylE l)) (hr false)
      (reE_val (r := fun j l => rvN d (tNG false (gs.getD p []) st) j (ylE l)) hU hW (hx 0 (by norm_num)) (hx 1 (by norm_num)) (hr false) (fun j _ => (rel_re hq st j).1) (fun j _ => (rel_re hq st j).2))
  · exact cutE_Ge hn hg (r := fun j l => rvN d (tNG true (gs.getD p []) st) j (ylE l)) (hr true)
      (imE_val (r := fun j l => rvN d (tNG true (gs.getD p []) st) j (ylE l)) hU hW (hx 0 (by norm_num)) (hx 1 (by norm_num)) (hr true) (fun j _ => (rel_im hq st j).1) (fun j _ => (rel_im hq st j).2))
variable {a θ : ℕ} {z : ℕ → ℕ → ℕ → ℤ × ℤ}
set_option maxRecDepth 100000 in
theorem posE_sound (hn : 0 < n) (hg : rowsN gs = true) (hZ : IsPack 32 (32 * n) Z u) (hu0 : ∀ i < 32 * n, 0 ≤ u i) (hu1 : ∀ i < 32 * n, u i < 2 ^ 23)
    (hd : ∀ k < 30, ∀ j < n, u (32 * j + k) = d k j + 2 ^ 22)
    (hz : ∀ p < 5, ∀ i < waveNum gs p, ∀ j < n, d (2 * (slot0 gs p + i)) j = (z p i j).1 ∧ d (2 * (slot0 gs p + i) + 1) j = (z p i j).2)
    (h : posE n gs Z a θ = true) :
    ∀ x y j : ℕ, x < 24 → y < 24 → j < n → Vint gs (ctN 32312 24) (snN 32312 24) z 1 x y j + 32312 * a ≤ θ := by
  intro x y j hx hy hj
  obtain ⟨g0, g1, g2, g3, hgs, h15, hrow⟩ := rowsN_iff hg
  have s0 : slot0 gs 0 = 0 := by simp [slot0]
  have s1 : slot0 gs 1 = g0.length := by simp [slot0, hgs]
  have s2 : slot0 gs 2 = g0.length + g1.length := by simp [slot0, hgs]
  have s3 : slot0 gs 3 = g0.length + g1.length + g2.length := by simp [slot0, hgs, add_assoc]
  have d0 : gs.getD 0 [] = g0 := by rw [hgs]; rfl
  have d1 : gs.getD 1 [] = g1 := by rw [hgs]; rfl
  have d2 : gs.getD 2 [] = g2 := by rw [hgs]; rfl
  have d3 : gs.getD 3 [] = g3 := by rw [hgs]; rfl
  have d4 : waveNum gs 4 = 0 := by rw [hgs]; rfl
  have t1 : lenL (nthL List.nil gs 0) = g0.length := by rw [lenL_len, nthL_eq, d0]
  have t2 : Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1)) = g0.length + g1.length := by rw [t1, lenL_len, nthL_eq, d1]; rfl
  have t3 : Nat.add (Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1))) (lenL (nthL List.nil gs 2)) = g0.length + g1.length + g2.length := by
    rw [t2, lenL_len, nthL_eq, d2]; rfl
  have h' : andB (andB (Nat.ble 1374389534720 (c0D a θ)) (Nat.ble (c0D a θ) 3023656976384))
      (xOKN (cmD n) (Nat.add (Nat.mul 32312 (cutE (ceOf n) (cmD n) 64 (reE (ceOf n) (rowE (ceOf n) Z 0 (nthL List.nil gs 0) 0) (rowE (ceOf n) Z 1 (nthL List.nil gs 0) 0)))) (Nat.mul (c0D a θ) (cmD n).on))
        (cutE (ceOf n) (cmD n) 4 (reE (ceOf n) (rowE (ceOf n) Z 0 (nthL List.nil gs 1) g0.length) (rowE (ceOf n) Z 1 (nthL List.nil gs 1) g0.length)))
        (cutE (ceOf n) (cmD n) 16 (reE (ceOf n) (rowE (ceOf n) Z 0 (nthL List.nil gs 2) (g0.length + g1.length)) (rowE (ceOf n) Z 1 (nthL List.nil gs 2) (g0.length + g1.length))))
        (cutE (ceOf n) (cmD n) 1 (reE (ceOf n) (rowE (ceOf n) Z 0 (nthL List.nil gs 3) (g0.length + g1.length + g2.length)) (rowE (ceOf n) Z 1 (nthL List.nil gs 3) (g0.length + g1.length + g2.length))))
        (cutE (ceOf n) (cmD n) 4 (imE (ceOf n) (rowE (ceOf n) Z 0 (nthL List.nil gs 1) g0.length) (rowE (ceOf n) Z 1 (nthL List.nil gs 1) g0.length)))
        (cutE (ceOf n) (cmD n) 16 (imE (ceOf n) (rowE (ceOf n) Z 0 (nthL List.nil gs 2) (g0.length + g1.length)) (rowE (ceOf n) Z 1 (nthL List.nil gs 2) (g0.length + g1.length))))
        (cutE (ceOf n) (cmD n) 1 (imE (ceOf n) (rowE (ceOf n) Z 0 (nthL List.nil gs 3) (g0.length + g1.length + g2.length))
          (rowE (ceOf n) Z 1 (nthL List.nil gs 3) (g0.length + g1.length + g2.length))))) = true := by
    rw [← t3, ← t2, ← t1]; exact h
  rw [xOKN_eq] at h'
  obtain ⟨hc, hx'⟩ := p545_andB_iff.1 h'
  obtain ⟨hc1, hc2⟩ := p545_andB_iff.1 hc
  have hc1 := Nat.le_of_ble_eq_true hc1
  have hc2 := Nat.le_of_ble_eq_true hc2
  simp only [nthL_eq] at hx'
  obtain ⟨w0, q0, y0⟩ := hrow 0 (by norm_num)
  obtain ⟨w1, q1, y1⟩ := hrow 1 (by norm_num)
  obtain ⟨w2, q2, y2⟩ := hrow 2 (by norm_num)
  obtain ⟨w3, q3, y3⟩ := hrow 3 (by norm_num)
  have l0 : (gs.getD 0 []).length = g0.length := by rw [d0]
  have l1 : (gs.getD 1 []).length = g1.length := by rw [d1]
  have l2 : (gs.getD 2 []).length = g2.length := by rw [d2]
  have l3 : (gs.getD 3 []).length = g3.length := by rw [d3]
  have P0 := pair_Ge (gs := gs) (p := 0) (st := 0) (g := 64) hn hZ hu0 hu1 hd (by norm_num) w0 (by omega) q0 y0
  have P1 := pair_Ge (gs := gs) (p := 1) (st := g0.length) (g := 4) hn hZ hu0 hu1 hd (by norm_num) w1 (by omega) q1 y1
  have P2 := pair_Ge (gs := gs) (p := 2) (st := g0.length + g1.length) (g := 16) hn hZ hu0 hu1 hd (by norm_num) w2 (by omega) q2 y2
  have P3 := pair_Ge (gs := gs) (p := 3) (st := g0.length + g1.length + g2.length) (g := 1) hn hZ hu0 hu1 hd (by norm_num) w3 (by omega) q3 y3
  obtain ⟨l, hl, hyl⟩ : ∃ l < 24, ylE l = y := by
    by_cases h12 : y ≤ 12
    · exact ⟨y, hy, by unfold ylE; rw [if_pos h12]⟩
    · exact ⟨36 - y, by omega, by unfold ylE; rw [if_neg (by omega)]; omega⟩
  have fin := rows_end P0.1 P1.1 P2.1 P3.1 P1.2 P2.2 P3.2 hc1 hc2 hx' hj hl hx
  beta_reduce at fin
  rw [hyl] at fin
  have z0 := hz 0 (by norm_num)
  have z1 := hz 1 (by norm_num)
  have z2 := hz 2 (by norm_num)
  have z3 := hz 3 (by norm_num)
  rw [s0] at z0; rw [s1] at z1; rw [s2] at z2; rw [s3] at z3
  have V : Vint gs (ctN 32312 24) (snN 32312 24) z 1 x y j =
      rvN d (tNG false (gs.getD 0 []) 0) j y * ctv 0 +
      (rvN d (tNG false (gs.getD 1 []) g0.length) j y * ctv x + rvN d (tNG true (gs.getD 1 []) g0.length) j y * -snv x) +
      (rvN d (tNG false (gs.getD 2 []) (g0.length + g1.length)) j y * ctv (2 * x) + rvN d (tNG true (gs.getD 2 []) (g0.length + g1.length)) j y * -snv (2 * x)) +
      (rvN d (tNG false (gs.getD 3 []) (g0.length + g1.length + g2.length)) j y * ctv (3 * x) +
        rvN d (tNG true (gs.getD 3 []) (g0.length + g1.length + g2.length)) j y * -snv (3 * x)) := by
    rw [rvN_re z0 hj, rvN_re z1 hj, rvN_im z1 hj, rvN_re z2 hj, rvN_im z2 hj, rvN_re z3 hj, rvN_im z3 hj]
    have s00 : snv 0 = 0 := by decide
    have y4 : Yint gs (ctN 32312 24) (snN 32312 24) z 4 y j = (0, 0) := by simp only [Yint, d4, Finset.range_zero, Finset.sum_empty]
    rw [Vint, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, y4]
    simp only [ctN_eq, snN_eq, zero_mul, one_mul, s00]
    ring
  rw [V]
  exact fin
set_option maxRecDepth 100000 in
theorem posGE_sound (P : Par) (groups : List (List PairCert.Wave)) (l : LP) (Z a θ : ℕ) (z : ℕ → ℕ → ℕ → ℤ × ℤ) (hF : P.F = 64) (h16 : 16 ∣ P.n) (h0 : 0 < P.n)
    (hl : l.H = 12 ∧ l.tt = 32312 ∧ l.bw = 22) (hg : rowsN groups = true) (hk : kwOf groups = 15) (hZ : ZHolds P l groups Z z) (h : posGE P.n groups Z a θ = true) :
    ∀ x y j : ℕ, x < 2 * l.H → y < 2 * l.H → j < P.n → Vz l groups z x y j + l.tt * a ≤ θ := by
  obtain ⟨hH, htt, hbw⟩ := hl
  have e24 : 2 * l.H = 24 := by rw [hH]
  obtain ⟨g0, g1, g2, g3, hgs, -, -⟩ := rowsN_iff hg
  obtain ⟨u, z', hu, hub, hz, hon⟩ := conv_data hF h16 h0 hbw (by rw [hgs]; rfl) hk hZ
  intro x y j hx hy hj
  unfold Vz
  rw [e24] at hx hy ⊢
  rw [htt]
  obtain ⟨j', hj', e⟩ := hon j hj
  have h' : posE P.n groups (convG P.n Z) a θ = true := by rw [← convD_eq h0]; exact h
  have fin := posE_sound (d := fun k j => u (32 * j + k) - 2 ^ 22) (z := z') h0 hg hu (fun i _ => (hub i).1) (fun i _ => (hub i).2) (fun k _ j _ => by ring) hz h' x y j' hx hy hj'
  have e2 : Vint groups (ctN 32312 24) (snN 32312 24) z' 1 x y j' = Vint groups (ctN 32312 24) (snN 32312 24) z 1 x y j := by
    simp only [Vint, Yint, e]
  rw [e2] at fin
  exact fin
end E99Hoop.Slim.W4.E
end

section -- E99Hoop.Slim.W4.RowQ
namespace E99Hoop.Slim.W4.Q
open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 (lenL slot0)
open E99Hoop.Slim.S02.Lev
open E99Hoop.Slim.W4.H E99Hoop.Slim.W4.E
set_option maxRecDepth 100000 in
theorem p546_andB_iff {a b : Bool} : andB a b = true ↔ a = true ∧ b = true := LPack.and_iff
set_option maxRecDepth 100000 in
theorem p546_allL_mem {α : Type} (f : α → Bool) (l : List α) (h : allL f l = true) : ∀ x ∈ l, f x = true := by
  rw [allL_eq] at h; exact List.all_eq_true.1 h
set_option maxRecDepth 100000 in
def cq (k : ℕ) : ℤ := ([32421, 31798, 29953, 26957, 22925, 18012, 12407, 6325, 0, -6325, -12407, -18012, -22925, -26957, -29953, -31798, -32421, -31798, -29953, -26957, -22925, -18012,
  -12407, -6325, 0, 6325, 12407, 18012, 22925, 26957, 29953, 31798] : List ℤ).getD (k % 32) 0
set_option maxRecDepth 100000 in
def sq (k : ℕ) : ℤ := cq (k + 24)
set_option maxRecDepth 100000 in
theorem cq_mod (k : ℕ) : cq (k % 32) = cq k := by simp only [cq, Nat.mod_mod]
set_option maxRecDepth 100000 in
theorem sq_mod (k : ℕ) : sq (k % 32) = sq k := by
  rw [sq, sq, ← cq_mod (k % 32 + 24), ← cq_mod (k + 24)]; congr 1; omega
set_option maxRecDepth 100000 in
theorem cqN_eq (k : ℕ) : ctN 32421 32 k = cq k := by
  have h : ∀ r < 32, (csL 32421 32 r).1.z = cq r := by decide +kernel
  rw [← cq_mod]; exact h _ (Nat.mod_lt _ (by norm_num))
set_option maxRecDepth 100000 in
theorem sqN_eq (k : ℕ) : snN 32421 32 k = sq k := by
  have h : ∀ r < 32, (csL 32421 32 r).2.z = sq r := by decide +kernel
  rw [← sq_mod]; exact h _ (Nat.mod_lt _ (by norm_num))
set_option maxRecDepth 100000 in
def clQ (w : PairCert.Wave) (l : ℕ) : ℤ := if l ≤ 8 then cq (w.q * l) else if l ≤ 16 then (if w.up = true then sq (w.q * (l - 8)) else -sq (w.q * (l - 8))) else 0
set_option maxRecDepth 100000 in
theorem cQ_z {w : PairCert.Wave} (hq : w.q < 4) : (cQ w).z = pz 42 24 (clQ w) := by
  obtain ⟨q, up⟩ := w
  have h : ∀ q < 4, (cQ ⟨q, true⟩).z = pz 42 24 (clQ ⟨q, true⟩) ∧ (cQ ⟨q, false⟩).z = pz 42 24 (clQ ⟨q, false⟩) := by decide +kernel
  cases up
  · exact (h q hq).2
  · exact (h q hq).1
set_option maxRecDepth 100000 in
def wtQ (w : PairCert.Wave) (y : ℕ) : ℕ := nthL 0 [32421, 38123, 42360, 44969, 45850, 44969, 42360, 38123] (Nat.mod (Nat.mul w.q y) 8)
set_option maxRecDepth 100000 in
def lqQ (l : ℕ) : ℕ := if l ≤ 8 then l else l - 8
set_option maxRecDepth 100000 in
def cl0 (w : PairCert.Wave) (l : ℕ) : ℤ := if 16 < l then 0 else if l ≤ 8 then clQ w l else clQ w (l - 8)
set_option maxRecDepth 100000 in
def cl1 (w : PairCert.Wave) (l : ℕ) : ℤ := if 16 < l then 0 else if l = 0 then 0 else if l ≤ 8 then -clQ w (8 + l) else clQ w l
set_option maxRecDepth 100000 in
theorem clQ_le {w : PairCert.Wave} (hq : w.q < 4) {l : ℕ} (hl : l < 24) : |clQ w l| ≤ 2 ^ 15 ∧ |clQ w l| ≤ (wtQ w (lqQ l) : ℤ) ∧ |cl0 w l| + |cl1 w l| ≤ (wtQ w (lqQ l) : ℤ) := by
  obtain ⟨q, up⟩ := w
  have h : ∀ q < 4, ∀ up : Bool, ∀ l < 24, |clQ ⟨q, up⟩ l| ≤ 2 ^ 15 ∧ |clQ ⟨q, up⟩ l| ≤ (wtQ ⟨q, up⟩ (lqQ l) : ℤ) ∧ |cl0 ⟨q, up⟩ l| + |cl1 ⟨q, up⟩ l| ≤ (wtQ ⟨q, up⟩ (lqQ l) : ℤ) := by
    decide +kernel
  exact h q hq up l hl
set_option maxRecDepth 100000 in
theorem gsum_le {F : ℕ → PairCert.Wave → ℤ} {W : PairCert.Wave → ℕ} : ∀ (g : List PairCert.Wave) (s : ℕ), (∀ i w, w ∈ g → s ≤ i → i < s + g.length → |F i w| ≤ 2 ^ 22 * (W w : ℤ)) →
    |gsum F g s| ≤ 2 ^ 22 * ((sumL (mapL W g) : ℕ) : ℤ)
  | [], _, _ => by simp [gsum]
  | w :: g, s, h => by
    have h1 := gsum_le g (s + 1) fun i w' hw a b => h i w' (List.mem_cons_of_mem _ hw) (by omega) (by simp only [List.length_cons]; omega)
    have h2 := h s w List.mem_cons_self le_rfl (by simp only [List.length_cons]; omega)
    have e2 : sumL (mapL W (w :: g)) = W w + sumL (mapL W g) := rfl
    rw [gsum, e2, Nat.cast_add, mul_add]
    exact (abs_add_le _ _).trans (add_le_add h2 h1)
set_option maxRecDepth 100000 in
theorem txQ_cons (par : ℕ) (f : ℕ → ℕ) (h : PairCert.Wave → SI) (w : PairCert.Wave) (g : List PairCert.Wave) (s : ℕ) :
    txQ par f h (w :: g) s = if w.q % 2 = par then Tx.mk (f s) (h w) :: txQ par f h g (s + 1) else txQ par f h g (s + 1) := by
  have e : txQ par f h (w :: g) s = @Bool.rec (fun _ => List Tx) (txQ par f h g (s + 1)) (List.cons (Tx.mk (f s) (h w)) (txQ par f h g (s + 1))) (Nat.beq (w.q % 2) par) := rfl
  rw [e]
  by_cases hp : w.q % 2 = par
  · rw [if_pos hp, show Nat.beq (w.q % 2) par = true from (by rw [hp]; exact Nat.beq_refl par)]
  · rw [if_neg hp, show Nat.beq (w.q % 2) par = false from Bool.eq_false_iff.2 fun h => hp (Nat.eq_of_beq_eq_true h)]
set_option maxRecDepth 100000 in
theorem txQ_sum (par : ℕ) (f : ℕ → ℕ) (h : PairCert.Wave → SI) (φ : Tx → ℤ) : ∀ (g : List PairCert.Wave) (s : ℕ),
    ((txQ par f h g s).map φ).sum = gsum (fun i w => if w.q % 2 = par then φ ⟨f i, h w⟩ else 0) g s
  | [], _ => rfl
  | w :: g, s => by
    rw [txQ_cons, gsum, ← txQ_sum par f h φ g (s + 1)]
    split_ifs
    · rw [List.map_cons, List.sum_cons]
    · rw [zero_add]
set_option maxRecDepth 100000 in
theorem txQ_len (par : ℕ) (f : ℕ → ℕ) (h : PairCert.Wave → SI) : ∀ (g : List PairCert.Wave) (s : ℕ), (txQ par f h g s).length ≤ g.length
  | [], _ => le_rfl
  | w :: g, s => by
    have ih := txQ_len par f h g (s + 1)
    rw [txQ_cons]
    split_ifs
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons]; omega
set_option maxRecDepth 100000 in
theorem txQ_mem (par : ℕ) (f : ℕ → ℕ) (h : PairCert.Wave → SI) : ∀ (g : List PairCert.Wave) (s : ℕ), ∀ t ∈ txQ par f h g s, ∃ i, ∃ w ∈ g, i < s + g.length ∧ t = ⟨f i, h w⟩
  | [], _, t, ht => by simp [txQ] at ht
  | w :: g, s, t, ht => by
    have hr : t ∈ txQ par f h g (s + 1) → ∃ i, ∃ w' ∈ w :: g, i < s + (w :: g).length ∧ t = ⟨f i, h w'⟩ := fun h' => by
      obtain ⟨i, w', h1, h2, h3⟩ := txQ_mem par f h g (s + 1) t h'
      exact ⟨i, w', List.mem_cons_of_mem _ h1, by simp only [List.length_cons]; omega, h3⟩
    rw [txQ_cons] at ht
    split_ifs at ht
    · rcases List.mem_cons.1 ht with h' | h'
      · exact ⟨s, w, List.mem_cons_self, by simp only [List.length_cons]; omega, h'⟩
      · exact hr h'
    · exact hr ht
set_option maxRecDepth 100000 in
theorem gsum_shift (φ : PairCert.Wave → ℤ) (g : List PairCert.Wave) (s s' : ℕ) : gsum (fun _ w => φ w) g s = gsum (fun _ w => φ w) g s' := by rw [← map_gsum, ← map_gsum]
set_option maxRecDepth 100000 in
def rowP (d : ℕ → ℕ → ℤ) (par e : ℕ) (g : List PairCert.Wave) (st j l : ℕ) : ℤ := gsum (fun i w => if w.q % 2 = par then d (2 * i + e) j * clQ w l else 0) g st
set_option maxRecDepth 100000 in
theorem pn_ite (n : ℕ) (p : Prop) [Decidable p] (A : ℕ → ℕ → ℤ) : (if p then pn n A else 0) = pn n fun j l => if p then A j l else 0 := by
  split_ifs
  · rfl
  · simp [pn, pz]
variable {n Z : ℕ} {u : ℕ → ℤ} {d : ℕ → ℕ → ℤ}
set_option maxRecDepth 100000 in
theorem rowQ_val (hn : 0 < n) (hZ : IsPack 32 (32 * n) Z u) (hu0 : ∀ i < 32 * n, 0 ≤ u i) (hu1 : ∀ i < 32 * n, u i < 2 ^ 23)
    (hd : ∀ k < 30, ∀ j < n, u (32 * j + k) = d k j + 2 ^ 22) {par e st : ℕ} {g : List PairCert.Wave} (he : e < 2) (hl : g.length ≤ 8) (hs : st + g.length ≤ 15) (hq : ∀ w ∈ g, w.q < 4) :
    ((rowQ (ceOf n) Z par e g st : ℕ) : ℤ) = 64 * 2 ^ (1024 * n) + pn n (fun j l => 2 ^ 41 + rowP d par e g st j l) := by
  have hbz : (((ceOf n).bz : ℕ) : ℤ) = pz 1024 n (fun _ => 2 ^ 22) := by
    have h : (ceOf n).bz = 4194304 * rep 1024 n := by
      show Nat.mul 4194304 (repR n n) = _
      rw [repR_eq]; rfl
    rw [h, pz_const (by norm_num), Nat.cast_mul]; norm_num
  have hdig : ∀ k < 30, ((digE (ceOf n).m0 Z k : ℕ) : ℤ) = pz 1024 n (fun j => u (32 * j + k)) := fun k hk =>
    digE_val hn hZ hu0 (fun i hi => (hu1 i hi).trans (by norm_num)) (by omega)
  have hc15 : ∀ w ∈ g, ∀ l, |clQ w l| ≤ 2 ^ 15 := fun w hw l => by
    by_cases h24 : l < 24
    · exact (clQ_le (hq w hw) h24).1
    · unfold clQ; rw [if_neg (by omega), if_neg (by omega)]; norm_num
  have hng : ∀ w ∈ g, (negS (cQ w)).z = pz 42 24 (fun l => -clQ w l) := fun w hw => by rw [negS_z, cQ_z (hq w hw), pz_neg]
  have l1 : ∀ t ∈ txQ par (fun _ : ℕ => (ceOf n).bz) (fun w : PairCert.Wave => negS (cQ w)) g 0, t.x * t.c.v ≤ 2 ^ 1005 * rep 1024 n := fun t ht => by
    obtain ⟨i, w, hw, -, rfl⟩ := txQ_mem _ _ _ g 0 t ht
    exact dig_le hbz (fun _ _ => ⟨by norm_num, by norm_num⟩) (hng w hw) (fun l => by rw [abs_neg]; exact hc15 w hw l)
  have l2 : ∀ t ∈ txQ par (fun i : ℕ => digE (ceOf n).m0 Z (Nat.add (Nat.mul 2 i) e)) cQ g st, t.x * t.c.v ≤ 2 ^ 1005 * rep 1024 n := fun t ht => by
    obtain ⟨i, w, hw, hi, rfl⟩ := txQ_mem _ _ _ g st t ht
    exact dig_le (hdig (2 * i + e) (by omega)) (fun j hj => ⟨hu0 _ (by omega), hu1 _ (by omega)⟩) (cQ_z (hq w hw)) (hc15 w hw)
  have n1 := txQ_len par (fun _ : ℕ => (ceOf n).bz) (fun w : PairCert.Wave => negS (cQ w)) g 0
  have n2 := txQ_len par (fun i : ℕ => digE (ceOf n).m0 Z (Nat.add (Nat.mul 2 i) e)) cQ g st
  have ha := a0E_ge n
  have hsum : ((rowQ (ceOf n) Z par e g st : ℕ) : ℤ) = ((ceOf n).a0 : ℤ) +
      ((txQ par (fun _ : ℕ => (ceOf n).bz) (fun w : PairCert.Wave => negS (cQ w)) g 0).map fun t : Tx => (t.x : ℤ) * t.c.z).sum +
      ((txQ par (fun i : ℕ => digE (ceOf n).m0 Z (Nat.add (Nat.mul 2 i) e)) cQ g st).map fun t : Tx => (t.x : ℤ) * t.c.z).sum := by
    show ((accX (txQ par (fun i : ℕ => digE (ceOf n).m0 Z (Nat.add (Nat.mul 2 i) e)) cQ g st)
      (accX (txQ par (fun _ : ℕ => (ceOf n).bz) (fun w : PairCert.Wave => negS (cQ w)) g 0) (ceOf n).a0) : ℕ) : ℤ) = _
    generalize 2 ^ 1005 * rep 1024 n = B at l1 l2 ha
    generalize txQ par (fun _ : ℕ => (ceOf n).bz) (fun w : PairCert.Wave => negS (cQ w)) g 0 = L1 at l1 n1 ⊢
    generalize txQ par (fun i : ℕ => digE (ceOf n).m0 Z (Nat.add (Nat.mul 2 i) e)) cQ g st = L2 at l2 n2 ⊢
    generalize (ceOf n).a0 = a0 at ha ⊢
    have h8 : L1.length * B ≤ 8 * B := Nat.mul_le_mul_right _ (n1.trans hl)
    have h9 : L2.length * B ≤ 8 * B := Nat.mul_le_mul_right _ (n2.trans hl)
    have h1 := accX_int (B := B) L1 a0 l1 (by omega)
    have h1' := h1.2
    have h2 := accX_int (B := B) L2 (accX L1 a0) l2 (by
      generalize accX L1 a0 = acc1 at h1' ⊢
      generalize L1.length * B = TB at h1' h8
      generalize L2.length * B = TC at h9 ⊢
      omega)
    rw [h2.1, h1.1]
  have s1 : ((txQ par (fun _ : ℕ => (ceOf n).bz) (fun w : PairCert.Wave => negS (cQ w)) g 0).map fun t : Tx => (t.x : ℤ) * t.c.z).sum =
      pn n fun _ l => gsum (fun _ w => if w.q % 2 = par then 2 ^ 22 * -clQ w l else 0) g st := by
    rw [txQ_sum, gsum_shift (fun w => if w.q % 2 = par then (((ceOf n).bz : ℕ) : ℤ) * (negS (cQ w)).z else 0) g 0 st, ← pn_gsum]
    exact gsum_congr g st fun i w hw _ _ => by rw [dig_mul hbz (hng w hw), pn_ite]
  have s2 : ((txQ par (fun i : ℕ => digE (ceOf n).m0 Z (Nat.add (Nat.mul 2 i) e)) cQ g st).map fun t : Tx => (t.x : ℤ) * t.c.z).sum =
      pn n fun j l => gsum (fun i w => if w.q % 2 = par then u (32 * j + (2 * i + e)) * clQ w l else 0) g st := by
    rw [txQ_sum, ← pn_gsum]
    refine gsum_congr g st fun i w hw _ hi => ?_
    have h3 := dig_mul (hdig (2 * i + e) (by omega)) (cQ_z (hq w hw))
    rw [← pn_ite]
    exact congrArg (fun t : ℤ => if w.q % 2 = par then t else 0) h3
  have hc := pn_const n (2 ^ 41)
  rw [hsum, s1, s2, a0E_val, pn_add, hc, add_assoc, add_assoc, ← pn_add]
  refine congrArg (fun t : ℤ => 64 * 2 ^ (1024 * n) + (2 ^ 41 * ((rep 42 24 : ℕ) * (rep 1024 n : ℕ)) + t)) ?_
  refine pn_congr fun j hj l _ => ?_
  rw [← gsum_add]
  refine gsum_congr g st fun i w _ _ hi => ?_
  rw [hd _ (by omega) j hj]
  split_ifs <;> ring
end E99Hoop.Slim.W4.Q
end

section -- E99Hoop.Slim.S04.JoinRay
open E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S05 E99Hoop.Slim.S08.LevEnd
namespace E99Hoop.Slim.S04
noncomputable section
variable {T : List IntWave} {K : LConst} {C : StepConst}
theorem claims_recsJ {L : List (List (List PanE))} (h : ∀ c ∈ L, ClaimsOK T c) : ∀ r ∈ recsJ L, r.Claim (tablePhi (T.map IntWave.toCoef)) := by
  intro r hr
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
  obtain ⟨lev, hl, he⟩ := List.mem_flatten.1 he
  obtain ⟨d, hd, hl⟩ := List.mem_flatten.1 hl
  exact h d hd e (List.mem_flatten.2 ⟨lev, hl, he⟩)
structure CertY (T : List IntWave) (K : LConst) (L : List (List (List PanE))) (w aT : ℕ) (l : List (ℕ × ℕ)) (Tr : LvT) (R : List Rec) : Prop where
  chunks : ∀ c ∈ L, ClaimsOK T c
  recs : R = recsJ L
  pos : 0 < w
  top : aT = Nat.sub 1048576 w
  rays : raysB K R w l = true
  cov : covB K 0 R Tr 0 aT 0 1572864 0 1572864 = true
theorem CertY.sorted (hK : K.Is C) (hC : StepBounds (T.map IntWave.toCoef) C) (hG : Good C) (hd : ∀ w ∈ T.map IntWave.toCoef, w.p.natAbs ≤ 3 ∧ w.q.natAbs ≤ 3)
    {L : List (List (List PanE))} {w aT : ℕ} {l : List (ℕ × ℕ)} {Tr : LvT} {R : List Rec} (c : CertY T K L w aT l Tr R) : SortedCert (tablePhi (T.map IntWave.toCoef)) := by
  have hR : ∀ r ∈ R, r.Claim (tablePhi (T.map IntWave.toCoef)) := by
    rw [c.recs]
    exact claims_recsJ c.chunks
  have hcov := c.cov
  rw [c.top] at hcov
  exact sortedCert_of_rays hK hC hG (fun w hw => ⟨(hd w hw).1.trans (by norm_num), (hd w hw).2.trans (by norm_num)⟩) hR c.pos c.rays hcov
theorem CertY.sorted_R {L : List (List (List PanE))} {w aT : ℕ} {l : List (ℕ × ℕ)} {Tr : LvT} {R : List Rec} (c : CertY W15b198.tableR lR15 L w aT l Tr R) :
    SortedCert W15b198.phiR := c.sorted lR15_is stepBounds_R15 good_R15 grid24_R.deg
theorem CertY.sorted_A {L : List (List (List PanE))} {w aT : ℕ} {l : List (ℕ × ℕ)} {Tr : LvT} {R : List Rec} (c : CertY W15b198.tableA lA15 L w aT l Tr R) :
    SortedCert W15b198.phiA := c.sorted lA15_is stepBounds_A15 good_A15 grid24_A.deg
theorem existsWave_of_rays (hR : SortedCert W15b198.phiR) (hA : SortedCert W15b198.phiA) : ExistsWave 0.198 := W15b198.existsWave_of_sortedCert hR hA
end
end E99Hoop.Slim.S04
end

section -- E99Hoop.Slim.S04.JoinTip
open E99Hoop.PairCert E99Hoop.Sound E99Hoop.Slim.S08.LevEnd
namespace E99Hoop.Slim.S04
noncomputable section
def errsTB (cn : KConst) (K : Tip5.TipK) (l : List PanE) : Bool :=
  @List.rec PanE (fun _ => Bool) true (fun e _ ih => andB (Tip5.panErrTB cn K e.p e.n1 e.n3 e.m') ih) l
theorem errsTB_ok {cn : KConst} {K : Tip5.TipK} {l : List PanE} (h : errsTB cn K l = true) : ∀ e ∈ l, Tip5.panErrTB cn K e.p e.n1 e.n3 e.m' = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h' : andB (Tip5.panErrTB cn K a.p a.n1 a.n3 a.m') (errsTB cn K l) = true := h
    obtain ⟨h1, h2⟩ := andB_iff.1 h'
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact h1
    · exact ih h2 e he
structure ChunkT (s : List ℤ) (N : ℕ) (T : List IntWave) (cn : KConst) (K : Tip5.TipK) (c : List (List PanE)) : Prop where
  holds : ∀ lev ∈ c, HoldL s N T (lev.map PanE.p)
  errs : errsTB cn K c.flatten = true
theorem ChunkT.claims {T : List IntWave} {C₁ : StepConst} {cn : KConst} {s : List ℤ} {N : ℕ} (g : GridOK (T.map IntWave.toCoef) s N C₁ cn) {K : Tip5.TipK}
    (hK : K.Ok ((T.map IntWave.toCoef).map (chg s))) {c : List (List PanE)} (h : ChunkT s N T cn K c) : ClaimsOK T c := fun e he => by
  obtain ⟨lev, hl, hx⟩ := List.mem_flatten.1 he
  exact Tip5.panStmtT S18.sideFour_holds posStmt S18.rule_zero S18.rule_one S18.rule_two g.len g.pos g.deg g.norm g.four hK e.p e.m' ((h.holds lev hl).of_map e hx)
    (Tip5.panErrTB_ok g.is (errsTB_ok h.errs e he))
end
end E99Hoop.Slim.S04
end

section -- E99Hoop.Slim.S04.RecsB
open E99Hoop.PairCert
namespace E99Hoop.Slim.S04
def recEqB (r s : Rec) : Bool :=
  andB (andB (andB (Nat.beq r.a s.a) (Nat.beq r.u₀ s.u₀)) (andB (Nat.beq r.u₁ s.u₁) (Nat.beq r.v₀ s.v₀))) (andB (Nat.beq r.v₁ s.v₁) (Nat.beq r.m s.m))
theorem recEqB_ok {r s : Rec} (h : recEqB r s = true) : r = s := by
  obtain ⟨h1, h2⟩ := andB_iff.1 h
  obtain ⟨h3, h4⟩ := andB_iff.1 h1
  obtain ⟨a1, a2⟩ := andB_iff.1 h3
  obtain ⟨a3, a4⟩ := andB_iff.1 h4
  obtain ⟨a5, a6⟩ := andB_iff.1 h2
  cases r
  cases s
  have b1 := Nat.eq_of_beq_eq_true a1
  have b2 := Nat.eq_of_beq_eq_true a2
  have b3 := Nat.eq_of_beq_eq_true a3
  have b4 := Nat.eq_of_beq_eq_true a4
  have b5 := Nat.eq_of_beq_eq_true a5
  have b6 := Nat.eq_of_beq_eq_true a6
  simp only at b1 b2 b3 b4 b5 b6
  subst b1 b2 b3 b4 b5 b6
  rfl
def recsB (R : List Rec) : List PanE → Bool :=
  @List.rec Rec (fun _ => List PanE → Bool) (fun l => @List.rec PanE (fun _ => Bool) true (fun _ _ _ => false) l)
    (fun r _ ih l => @List.rec PanE (fun _ => Bool) false (fun e t _ => andB (recEqB r e.toRec) (ih t)) l) R
theorem recsB_ok : ∀ (R : List Rec) (l : List PanE), recsB R l = true → R = l.map PanE.toRec
  | [], [], _ => rfl
  | [], _ :: _, h => absurd (show false = true from h) Bool.false_ne_true
  | _ :: _, [], h => absurd (show false = true from h) Bool.false_ne_true
  | r :: R, e :: l, h => by
    have h' : andB (recEqB r e.toRec) (recsB R l) = true := h
    obtain ⟨h1, h2⟩ := andB_iff.1 h'
    rw [List.map_cons, ← recsB_ok R l h2, ← recEqB_ok h1]
theorem recsJ_of {R : List Rec} {L : List (List (List PanE))} (h : recsB R L.flatten.flatten = true) : R = recsJ L := recsB_ok R _ h
end E99Hoop.Slim.S04
end

section -- E99Hoop.Slim.W5.LevX
namespace E99Hoop.Slim.W5
open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 E99Hoop.Slim.S02.Lev E99Hoop.Slim E99Hoop.Slim.S08.LevEnd
theorem posGStmt : PosGStmt := W4.posGL_sound
def TestOK (f : Nat → List (List PairCert.Wave) → Nat → Nat → Nat → Bool) : Prop := ∀ (P : Par) (groups : List (List PairCert.Wave)) (l : LP) (Z a θ : ℕ) (z : ℕ → ℕ → ℕ → ℤ × ℤ),
  P.F = 64 → 16 ∣ P.n → 0 < P.n → (l.H = 12 ∧ l.tt = 32312 ∧ l.bw = 22) → W4.rowsN groups = true → kwOf groups = 15 → ZHolds P l groups Z z → f P.n groups Z a θ = true →
  ∀ x y j : ℕ, x < 2 * l.H → y < 2 * l.H → j < P.n → Vz l groups z x y j + l.tt * a ≤ θ
theorem posGL_test : TestOK W4.posGL := posGStmt
def panOKF (f : Nat → List (List PairCert.Wave) → Nat → Nat → Nat → Bool) (P : Par) (l : LP) (G : Glob) (T : Circ) (ps : List S04.Pan) : Bool :=
  panOKP (fun Z a : Nat => f (Nat.mul P.c P.nc) G.groups Z a (thMax P l 324)) P l G T ps
variable {P : Par} {l : LP} {G : Glob} {f : Nat → List (List PairCert.Wave) → Nat → Nat → Nat → Bool}
theorem testF_ok (hf : TestOK f) (h : layW P l G = true) : PosOK (fun Z a : Nat => f (Nat.mul P.c P.nc) G.groups Z a (thMax P l 324)) P l G.groups (thMax P l 324) := by
  obtain ⟨a, b⟩ := andB_iff.1 h
  obtain ⟨a1, a⟩ := andB_iff.1 a
  obtain ⟨a2, a3⟩ := andB_iff.1 a
  obtain ⟨b, c⟩ := andB_iff.1 b
  obtain ⟨b1, b⟩ := andB_iff.1 b
  obtain ⟨b2, b3⟩ := andB_iff.1 b
  obtain ⟨c1, c2⟩ := andB_iff.1 c
  have hk : kwOf G.groups = 15 := (slotStmt G.groups).2.2.symm.trans (Nat.eq_of_beq_eq_true c2)
  exact fun Z a z hz hp => hf P G.groups l Z a (thMax P l 324) z (Nat.eq_of_beq_eq_true a1) (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true a2)) (Nat.le_of_ble_eq_true a3)
    ⟨Nat.eq_of_beq_eq_true b1, Nat.eq_of_beq_eq_true b2, Nat.eq_of_beq_eq_true b3⟩ c1 hk hz hp
theorem panF (hf : TestOK f) {Ws : List (List WaveCoef)} {circ : Circ} {C : StepConst} {D1 gs : ℝ} {ps : List S04.Pan} (hT : TabL Ws P G circ gs) (hL : LevRoom Ws P C D1 gs l 324)
    (hl : layW P l G = true) (h : panOKF f P l G circ ps = true) : ∀ p ∈ ps, p.n = P.n → p.Holds Ws.flatten (2 * l.H) := panP hT hL (testF_ok hf hl) h
theorem chunkF (hf : TestOK f) {T : List IntWave} {s : List ℤ} (hp : GroupPerm T) {circ : Circ} {C : StepConst} {D1 gs : ℝ} (hT : TabL (S02.Kn.groupsC s T) P G circ gs)
    (hR : LevRoom (S02.Kn.groupsC s T) P C D1 gs l 324) (hl : layW P l G = true) {N : ℕ} (hN : 2 * l.H = N) {cn : KConst} {c : List (List S04.PanE)}
    (h : ∀ lev ∈ c, panOKF f P l G circ (lev.map S04.PanE.p) = true) (hn : ∀ lev ∈ c, ∀ e ∈ lev, e.p.n = P.n) (he : S04.errsB cn c.flatten = true) : ChunkG s N T cn c := by
  subst hN
  exact ⟨fun lev hm => holdL_of hp (panF hf hT hR hl (h lev hm)) fun p hq => by
    obtain ⟨e, h1, rfl⟩ := List.mem_map.1 hq
    exact hn lev hm e h1, he⟩
theorem panX {Ws : List (List WaveCoef)} {circ : Circ} {C : StepConst} {D1 gs : ℝ} {ps : List S04.Pan} (hT : TabL Ws P G circ gs) (hL : LevRoom Ws P C D1 gs l 324)
    (hl : layW P l G = true) (h : panOKW P l G circ ps = true) : ∀ p ∈ ps, p.n = P.n → p.Holds Ws.flatten (2 * l.H) := panW posGStmt hT hL hl h
theorem chunkX {T : List IntWave} {s : List ℤ} (hp : GroupPerm T) {circ : Circ} {C : StepConst} {D1 gs : ℝ} (hT : TabL (S02.Kn.groupsC s T) P G circ gs)
    (hR : LevRoom (S02.Kn.groupsC s T) P C D1 gs l 324) (hl : layW P l G = true) {N : ℕ} (hN : 2 * l.H = N) {cn : KConst} {c : List (List S04.PanE)}
    (h : ∀ lev ∈ c, panOKW P l G circ (lev.map S04.PanE.p) = true) (hn : ∀ lev ∈ c, ∀ e ∈ lev, e.p.n = P.n) (he : S04.errsB cn c.flatten = true) : ChunkG s N T cn c :=
  chunkW posGStmt hp hT hR hl hN h hn he
end E99Hoop.Slim.W5
end
