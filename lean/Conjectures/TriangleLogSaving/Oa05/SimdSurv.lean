import Conjectures.TriangleLogSaving.Oa05.Tables

namespace OA05Proof

open Finset

abbrev V4Z := ℤ × ℤ × ℤ × ℤ

def coordZ (v : V4Z) (m : Fin 4) : ℤ :=
  match m.val with
  | 0 => v.1
  | 1 => v.2.1
  | 2 => v.2.2.1
  | _ => v.2.2.2

def pZ1 (t i : ℕ) : V4Z :=
  let c0 := cz t 0 i; let c1 := cz t 1 i; let c2 := cz t 2 i; let c3 := cz t 3 i
  let c4 := cz t 4 i; let c5 := cz t 5 i; let c6 := cz t 6 i; let c7 := cz t 7 i
  (c0 + c2 + 2 * c3 + c4 + c7,
   c1 + 2 * c2 + c3 + c5 - c7,
   c0 + c1 - c3 + c6 + c7,
   2 * c0 - c1 + c2 + c4 - c5 + c6)

def pZ2 (t i : ℕ) : V4Z :=
  let c0 := cz t 0 i; let c1 := cz t 1 i; let c2 := cz t 2 i; let c3 := cz t 3 i
  let c4 := cz t 4 i; let c5 := cz t 5 i; let c6 := cz t 6 i; let c7 := cz t 7 i
  (c0 + 2 * c1 - c2 + c4 + c5,
   c1 - c2 + 2 * c3 + c5 + c6,
   2 * c0 + c2 - c3 + c6 + c7,
   -c0 + c1 + c2 + c3 + c4 - c6 + c7)

lemma pZ1_annihilate (i0 : Fin 2) (i1 : Fin 8) (i2 : Fin 4) (d : ℕ → ℝ) (m : Fin 4) :
    let t := i0.val * 32 + i1.val * 4 + i2.val
    let z := tableOf i0 i1 i2
    (∑ i ∈ I, (coordZ (pZ1 t i) m : ℝ) * linOf (tabOf z i) d) = 0 := by
  intro t z
  have hc := fun a => cz_annihilate i0 i1 i2 d a
  fin_cases m <;>
  · dsimp only [t, z]
    simp only [coordZ, pZ1, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
      right_distrib, sub_mul, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    simp only [hc, mul_zero, add_zero, sub_zero]

lemma pZ2_annihilate (i0 : Fin 2) (i1 : Fin 8) (i2 : Fin 4) (d : ℕ → ℝ) (m : Fin 4) :
    let t := i0.val * 32 + i1.val * 4 + i2.val
    let z := tableOf i0 i1 i2
    (∑ i ∈ I, (coordZ (pZ2 t i) m : ℝ) * linOf (tabOf z i) d) = 0 := by
  intro t z
  have hc := fun a => cz_annihilate i0 i1 i2 d a
  fin_cases m <;>
  · dsimp only [t, z]
    simp only [coordZ, pZ2, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_ofNat,
      right_distrib, sub_mul, neg_mul, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib, ← Finset.mul_sum]
    simp only [hc, mul_zero, add_zero, sub_zero, neg_zero]

def bilZ (a b : V4Z) : ℤ :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2.1 * b.2.2.1 + a.2.2.2 * b.2.2.2

def normalZ (u v w : V4Z) : V4Z :=
  let d123 := u.2.1 * (v.2.2.1 * w.2.2.2 - v.2.2.2 * w.2.2.1) -
              u.2.2.1 * (v.2.1 * w.2.2.2 - v.2.2.2 * w.2.1) +
              u.2.2.2 * (v.2.1 * w.2.2.1 - v.2.2.1 * w.2.1)
  let d023 := u.1 * (v.2.2.1 * w.2.2.2 - v.2.2.2 * w.2.2.1) -
              u.2.2.1 * (v.1 * w.2.2.2 - v.2.2.2 * w.1) +
              u.2.2.2 * (v.1 * w.2.2.1 - v.2.2.1 * w.1)
  let d013 := u.1 * (v.2.1 * w.2.2.2 - v.2.2.2 * w.2.1) -
              u.2.1 * (v.1 * w.2.2.2 - v.2.2.2 * w.1) +
              u.2.2.2 * (v.1 * w.2.1 - v.2.1 * w.1)
  let d012 := u.1 * (v.2.1 * w.2.2.1 - v.2.2.1 * w.2.1) -
              u.2.1 * (v.1 * w.2.2.1 - v.2.2.1 * w.1) +
              u.2.2.1 * (v.1 * w.2.1 - v.2.1 * w.1)
  (d123, -d023, d013, -d012)

def volZ (a b c d : V4Z) : ℤ := bilZ (normalZ a b c) d

set_option maxHeartbeats 1200000 in
lemma cyclicZ (a b c d : V4Z) : volZ b c d a = -volZ a b c d := by
  simp only [volZ, bilZ, normalZ]
  ring

set_option maxHeartbeats 1500000 in
lemma nullsZ (a b c : V4Z) : volZ a b c a = 0 ∧ volZ a b c b = 0 ∧ volZ a b c c = 0 := by
  simp only [volZ, bilZ, normalZ]
  exact ⟨by ring, by ring, by ring⟩

def equationZ (a b c d : V4Z) (x y z w : ℝ) : Prop :=
  ∀ m : Fin 4, (coordZ a m : ℝ) * x + coordZ b m * y + coordZ c m * z + coordZ d m * w = 0

lemma last_zeroZ {a b c d : V4Z} {x y z w : ℝ} (h : volZ a b c d ≠ 0)
    (he : equationZ a b c d x y z w) : w = 0 := by
  have h0 := he 0; have h1 := he 1; have h2 := he 2; have h3 := he 3
  dsimp only [coordZ] at h0 h1 h2 h3
  have ht : (volZ a b c a : ℝ) * x + volZ a b c b * y + volZ a b c c * z + volZ a b c d * w = 0 := by
    unfold volZ bilZ
    push_cast
    linear_combination ((normalZ a b c).1 : ℝ) * h0 + ((normalZ a b c).2.1 : ℝ) * h1 +
      ((normalZ a b c).2.2.1 : ℝ) * h2 + ((normalZ a b c).2.2.2 : ℝ) * h3
  obtain ⟨p, q, s⟩ := nullsZ a b c
  rw [p, q, s] at ht
  simp only [Int.cast_zero, zero_mul, zero_add] at ht
  exact (mul_eq_zero.mp ht).resolve_left (by exact_mod_cast h)

lemma spinZ {a b c d : V4Z} {x y z w : ℝ} (h : volZ a b c d ≠ 0)
    (he : equationZ a b c d x y z w) :
    volZ b c d a ≠ 0 ∧ equationZ b c d a y z w x := by
  refine ⟨by rwa [cyclicZ, neg_ne_zero], fun m => ?_⟩
  linarith only [he m]

lemma independentZ {a b c d : V4Z} {x y z w : ℝ} (h : volZ a b c d ≠ 0)
    (he : equationZ a b c d x y z w) : x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
  obtain ⟨h1, e1⟩ := spinZ h he
  obtain ⟨h2, e2⟩ := spinZ h1 e1
  obtain ⟨h3, e3⟩ := spinZ h2 e2
  exact ⟨last_zeroZ h1 e1, last_zeroZ h2 e2, last_zeroZ h3 e3, last_zeroZ h he⟩

-- Universal 128-bit SIMD lane engine across all 179 erasures
def stepsS : ℕ := (2 ^ (128 * 179) - 1) / (2 ^ 128 - 1)
def headsS : ℕ := stepsS * 2 ^ 127
def biasS : ℤ := ↑(headsS + stepsS)
def posS (r : ℕ) : ℕ := 128 * r + 127
def widthS (r : ℕ) : ℤ := 2 ^ (128 * r)
def highS (r : ℕ) : ℤ := 2 ^ (posS r)
def bitS (r : ℕ) : ℕ := 2 ^ (posS r)

def laneConstOK (r : ℕ) : Prop :=
  highS r + widthS r ≤ biasS % (2 * highS r) ∧
  biasS % (2 * highS r) ≤ highS r + 2 * widthS r

instance (r : ℕ) : Decidable (laneConstOK r) := by unfold laneConstOK; infer_instance

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma laneConst_valid : ∀ r : Fin 179, laneConstOK r.val := by decide +kernel

lemma biasS_big : (2 : ℤ) ^ (128 * 179) ≤ 2 * biasS := by decide +kernel

def boundV4B (v : V4Z) : Bool :=
  decide (|v.1| ≤ (2 : ℤ) ^ 30) && decide (|v.2.1| ≤ (2 : ℤ) ^ 30) &&
  decide (|v.2.2.1| ≤ (2 : ℤ) ^ 30) && decide (|v.2.2.2| ≤ (2 : ℤ) ^ 30)

def boundV4 (v : V4Z) : Prop :=
  |v.1| ≤ (2 : ℤ) ^ 30 ∧ |v.2.1| ≤ (2 : ℤ) ^ 30 ∧
  |v.2.2.1| ≤ (2 : ℤ) ^ 30 ∧ |v.2.2.2| ≤ (2 : ℤ) ^ 30

lemma boundV4_of_bool {v : V4Z} (h : boundV4B v = true) : boundV4 v := by
  simp only [boundV4B, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

lemma det3_bound {a0 a1 a2 b0 b1 b2 c0 c1 c2 : ℤ}
    (ha0 : |a0| ≤ (2 : ℤ) ^ 30) (ha1 : |a1| ≤ (2 : ℤ) ^ 30) (ha2 : |a2| ≤ (2 : ℤ) ^ 30)
    (hb0 : |b0| ≤ (2 : ℤ) ^ 30) (hb1 : |b1| ≤ (2 : ℤ) ^ 30) (hb2 : |b2| ≤ (2 : ℤ) ^ 30)
    (hc0 : |c0| ≤ (2 : ℤ) ^ 30) (hc1 : |c1| ≤ (2 : ℤ) ^ 30) (hc2 : |c2| ≤ (2 : ℤ) ^ 30) :
    |a0 * (b1 * c2 - b2 * c1) - a1 * (b0 * c2 - b2 * c0) + a2 * (b0 * c1 - b1 * c0)| ≤
      6 * (2 : ℤ) ^ 90 := by
  have hmul3 : ∀ x y z : ℤ, |x| ≤ (2 : ℤ) ^ 30 → |y| ≤ (2 : ℤ) ^ 30 → |z| ≤ (2 : ℤ) ^ 30 →
      |x * y * z| ≤ (2 : ℤ) ^ 90 := by
    intro x y z hx hy hz
    have hxy : |x * y| ≤ (2 : ℤ) ^ 60 := by
      rw [abs_mul]
      calc |x| * |y| ≤ (2 : ℤ) ^ 30 * (2 : ℤ) ^ 30 :=
            mul_le_mul hx hy (abs_nonneg _) (by positivity)
        _ = (2 : ℤ) ^ 60 := by norm_num
    rw [abs_mul]
    calc |x * y| * |z| ≤ (2 : ℤ) ^ 60 * (2 : ℤ) ^ 30 :=
          mul_le_mul hxy hz (abs_nonneg _) (by positivity)
      _ = (2 : ℤ) ^ 90 := by norm_num
  have heq : a0 * (b1 * c2 - b2 * c1) - a1 * (b0 * c2 - b2 * c0) + a2 * (b0 * c1 - b1 * c0) =
      ((a0 * b1 * c2 - a0 * b2 * c1) - (a1 * b0 * c2 - a1 * b2 * c0)) +
      (a2 * b0 * c1 - a2 * b1 * c0) := by ring
  rw [heq]
  have h1 := hmul3 a0 b1 c2 ha0 hb1 hc2
  have h2 := hmul3 a0 b2 c1 ha0 hb2 hc1
  have h3 := hmul3 a1 b0 c2 ha1 hb0 hc2
  have h4 := hmul3 a1 b2 c0 ha1 hb2 hc0
  have h5 := hmul3 a2 b0 c1 ha2 hb0 hc1
  have h6 := hmul3 a2 b1 c0 ha2 hb1 hc0
  have t1 : |a0 * b1 * c2 - a0 * b2 * c1| ≤ 2 * (2 : ℤ) ^ 90 :=
    (abs_sub _ _).trans (by linarith)
  have t2 : |a1 * b0 * c2 - a1 * b2 * c0| ≤ 2 * (2 : ℤ) ^ 90 :=
    (abs_sub _ _).trans (by linarith)
  have t3 : |a2 * b0 * c1 - a2 * b1 * c0| ≤ 2 * (2 : ℤ) ^ 90 :=
    (abs_sub _ _).trans (by linarith)
  have t12 : |(a0 * b1 * c2 - a0 * b2 * c1) - (a1 * b0 * c2 - a1 * b2 * c0)| ≤ 4 * (2 : ℤ) ^ 90 :=
    (abs_sub _ _).trans (by linarith)
  exact (abs_add_le _ _).trans (by linarith)

lemma normalZ_bound {u v w : V4Z} (hu : boundV4 u) (hv : boundV4 v) (hw : boundV4 w) :
    let n := normalZ u v w
    |n.1| ≤ 6 * (2 : ℤ) ^ 90 ∧ |n.2.1| ≤ 6 * (2 : ℤ) ^ 90 ∧
    |n.2.2.1| ≤ 6 * (2 : ℤ) ^ 90 ∧ |n.2.2.2| ≤ 6 * (2 : ℤ) ^ 90 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact det3_bound hu.2.1 hu.2.2.1 hu.2.2.2 hv.2.1 hv.2.2.1 hv.2.2.2 hw.2.1 hw.2.2.1 hw.2.2.2
  · rw [normalZ]; dsimp only; rw [abs_neg]
    exact det3_bound hu.1 hu.2.2.1 hu.2.2.2 hv.1 hv.2.2.1 hv.2.2.2 hw.1 hw.2.2.1 hw.2.2.2
  · exact det3_bound hu.1 hu.2.1 hu.2.2.2 hv.1 hv.2.1 hv.2.2.2 hw.1 hw.2.1 hw.2.2.2
  · rw [normalZ]; dsimp only; rw [abs_neg]
    exact det3_bound hu.1 hu.2.1 hu.2.2.1 hv.1 hv.2.1 hv.2.2.1 hw.1 hw.2.1 hw.2.2.1

def lanesOf (vs : List V4Z) : V4Z :=
  vs.foldr (fun v acc =>
    (v.1 + 2 ^ 128 * acc.1,
     v.2.1 + 2 ^ 128 * acc.2.1,
     v.2.2.1 + 2 ^ 128 * acc.2.2.1,
     v.2.2.2 + 2 ^ 128 * acc.2.2.2)) (0, 0, 0, 0)

def lane1 (f : ℕ → ℤ) (N : ℕ) : ℤ :=
  ∑ i ∈ Finset.range N, (2 : ℤ) ^ (128 * i) * f i

lemma foldr_range_eq_lane1 (f : ℕ → ℤ) :
    ∀ N : ℕ, (List.range N).foldr (fun i acc => f i + (2 : ℤ) ^ 128 * acc) 0 = lane1 f N
  | 0 => by simp [lane1]
  | N + 1 => by
      rw [List.range_succ, List.foldr_append]
      simp only [List.foldr_cons, List.foldr_nil, mul_zero, add_zero]
      have hshift : ∀ (l : List ℕ) (c : ℤ),
          l.foldr (fun i acc => f i + (2 : ℤ) ^ 128 * acc) c =
          l.foldr (fun i acc => f i + (2 : ℤ) ^ 128 * acc) 0 + (2 : ℤ) ^ (128 * l.length) * c := by
        intro l c
        induction l with
        | nil => simp
        | cons x xs ih =>
            simp only [List.foldr_cons, List.length_cons, ih]
            have hp : (2 : ℤ) ^ (128 * (xs.length + 1)) = (2 : ℤ) ^ 128 * (2 : ℤ) ^ (128 * xs.length) := by
              rw [mul_add, mul_one, pow_add, mul_comm]
            rw [hp]; ring
      rw [hshift, List.length_range, foldr_range_eq_lane1 f N]
      simp only [lane1, Finset.sum_range_succ]

lemma lanesOf_eq (g : ℕ → V4Z) :
    lanesOf ((List.range 179).map g) =
      (lane1 (fun i => (g i).1) 179,
       lane1 (fun i => (g i).2.1) 179,
       lane1 (fun i => (g i).2.2.1) 179,
       lane1 (fun i => (g i).2.2.2) 179) := by
  have hgen : ∀ l : List ℕ,
      lanesOf (l.map g) =
        (l.foldr (fun i acc => (g i).1 + 2 ^ 128 * acc) 0,
         l.foldr (fun i acc => (g i).2.1 + 2 ^ 128 * acc) 0,
         l.foldr (fun i acc => (g i).2.2.1 + 2 ^ 128 * acc) 0,
         l.foldr (fun i acc => (g i).2.2.2 + 2 ^ 128 * acc) 0) := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.map_cons, lanesOf, List.foldr_cons] at ih ⊢
        rw [ih]
  rw [hgen, foldr_range_eq_lane1, foldr_range_eq_lane1, foldr_range_eq_lane1, foldr_range_eq_lane1]

def tail1 (f : ℕ → ℤ) (r : ℕ) : ℤ := lane1 f r

def upper1 (f : ℕ → ℤ) (r : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (179 - (r + 1)), (2 : ℤ) ^ (128 * j) * f (r + 1 + j)

lemma lane1_split (f : ℕ → ℤ) {r : ℕ} (hr : r < 179) :
    lane1 f 179 = tail1 f r + widthS r * f r + 2 * highS r * upper1 f r := by
  have h179 : 179 = (r + 1) + (179 - (r + 1)) := by omega
  unfold tail1 lane1 upper1 widthS highS posS
  conv_lhs => rw [h179, Finset.sum_range_add, Finset.sum_range_succ]
  rw [Finset.mul_sum]
  have hterm : ∀ j, (2 : ℤ) ^ (128 * (r + 1 + j)) * f (r + 1 + j) =
      2 * (2 : ℤ) ^ (128 * r + 127) * ((2 : ℤ) ^ (128 * j) * f (r + 1 + j)) := by
    intro j
    have hp : (2 : ℤ) ^ (128 * (r + 1 + j)) = 2 * (2 : ℤ) ^ (128 * r + 127) * (2 : ℤ) ^ (128 * j) := by
      rw [show 128 * (r + 1 + j) = 1 + (128 * r + 127) + 128 * j by omega, pow_add, pow_add, pow_one]
    rw [hp]; ring
  simp_rw [hterm]

lemma lane1_bound (f : ℕ → ℤ) :
    ∀ r : ℕ, (∀ i < r, |f i| ≤ (2 : ℤ) ^ 30) → |lane1 f r| * (2 : ℤ) ^ 97 ≤ widthS r
  | 0, _ => by simp [lane1, widthS]
  | r + 1, hf => by
      have ih := lane1_bound f r (fun i hi => hf i (by omega))
      have hfr := hf r (by omega)
      rw [lane1, Finset.sum_range_succ]
      have htri := abs_add_le (lane1 f r) ((2 : ℤ) ^ (128 * r) * f r)
      have hterm : |(2 : ℤ) ^ (128 * r) * f r| * (2 : ℤ) ^ 97 ≤ (2 : ℤ) ^ 127 * widthS r := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ (128 * r))]
        have h1 : (2 : ℤ) ^ (128 * r) * |f r| * (2 : ℤ) ^ 97 ≤
            (2 : ℤ) ^ (128 * r) * (2 : ℤ) ^ 30 * (2 : ℤ) ^ 97 := by
          have : (2 : ℤ) ^ (128 * r) * |f r| ≤ (2 : ℤ) ^ (128 * r) * (2 : ℤ) ^ 30 :=
            mul_le_mul_of_nonneg_left hfr (by positivity)
          exact mul_le_mul_of_nonneg_right this (by positivity)
        have h2 : (2 : ℤ) ^ (128 * r) * (2 : ℤ) ^ 30 * (2 : ℤ) ^ 97 = (2 : ℤ) ^ 127 * widthS r := by
          unfold widthS; ring
        linarith
      have hstep : widthS (r + 1) = (2 : ℤ) ^ 128 * widthS r := by
        unfold widthS; rw [mul_add, mul_one, pow_add, mul_comm]
      have hpos : (0 : ℤ) ≤ widthS r := by unfold widthS; positivity
      have hmain : |lane1 f r + (2 : ℤ) ^ (128 * r) * f r| * (2 : ℤ) ^ 97 ≤
          (|lane1 f r| + |(2 : ℤ) ^ (128 * r) * f r|) * (2 : ℤ) ^ 97 :=
        mul_le_mul_of_nonneg_right htri (by positivity)
      have h128 : (1 : ℤ) + (2 : ℤ) ^ 127 ≤ (2 : ℤ) ^ 128 := by decide
      have hmul128 : ((1 : ℤ) + (2 : ℤ) ^ 127) * widthS r ≤ (2 : ℤ) ^ 128 * widthS r :=
        mul_le_mul_of_nonneg_right h128 hpos
      change |lane1 f r + (2 : ℤ) ^ (128 * r) * f r| * (2 : ℤ) ^ 97 ≤ widthS (r + 1)
      rw [hstep]
      linarith

lemma upper_bit_s {p : ℕ} {t h y : ℤ} (ht : 0 ≤ t)
    (he : t = y + 2 * (2 : ℤ) ^ p * h) (hl : 2 ^ p ≤ y) (hu : y < 2 * 2 ^ p) :
    t.toNat.testBit p = true := by
  have hmod : ((t.toNat % 2 ^ (p + 1) : ℕ) : ℤ) = y := by
    rw [Int.natCast_emod, Int.toNat_of_nonneg ht, Int.natCast_pow, show ((2 : ℕ) : ℤ) = 2 by rfl,
      pow_succ', he, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (le_trans (by positivity) hl) hu]
  have lo : 1 * 2 ^ p ≤ t.toNat % 2 ^ (p + 1) := by
    rw [one_mul]
    exact_mod_cast hl.trans_eq hmod.symm
  have hi : t.toNat % 2 ^ (p + 1) < (1 + 1) * 2 ^ p := by
    rw [show 1 + 1 = 2 by rfl, ← pow_succ']
    exact Nat.mod_lt _ (by positivity)
  have hb := Nat.testBit_mod_two_pow t.toNat (p + 1) p
  simpa [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt_le lo hi] using hb.symm

def forbMaskAux (skip : List ℕ) : List ℕ → ℕ
  | [] => 0
  | r :: rs => if skip.contains r then forbMaskAux skip rs else bitS r ||| forbMaskAux skip rs

def forbMask (skip : List ℕ) : ℕ := forbMaskAux skip (List.range 179)

lemma forbMaskAux_testBit (skip : List ℕ) :
    ∀ (l : List ℕ) (r : ℕ), r ∈ l → r ∉ skip → (forbMaskAux skip l).testBit (posS r) = true
  | [], _, h, _ => by simp at h
  | x :: xs, r, hmem, hns => by
      dsimp only [forbMaskAux]
      rcases List.mem_cons.mp hmem with rfl | htl
      · have hcf : skip.contains r = false := by simp [hns]
        rw [hcf]; simp [bitS, Nat.testBit_or]
      · split_ifs
        · exact forbMaskAux_testBit skip xs r htl hns
        · rw [Nat.testBit_or, forbMaskAux_testBit skip xs r htl hns, Bool.or_true]

lemma forbMask_testBit (skip : List ℕ) {r : ℕ} (hr : r < 179) (hns : r ∉ skip) :
    (forbMask skip).testBit (posS r) = true :=
  forbMaskAux_testBit skip (List.range 179) r (List.mem_range.mpr hr) hns

def bothF (l0 l1 l2 l3 : ℤ) (fmask : ℕ) (n : V4Z) : ℕ :=
  let d := n.1 * l0 + n.2.1 * l1 + n.2.2.1 * l2 + n.2.2.2 * l3
  let d2 := d + d
  (biasS + d2).toNat &&& (biasS - d2).toNat &&& fmask

lemma zero_bit_univ (g : ℕ → V4Z) (hg : ∀ i < 179, boundV4 (g i))
    {u v w : V4Z} (hu : boundV4 u) (hv : boundV4 v) (hw : boundV4 w)
    (skip : List ℕ) {r : ℕ} (hr : r < 179) (hns : r ∉ skip)
    (hz : volZ u v w (g r) = 0) :
    let L := lanesOf ((List.range 179).map g)
    (bothF L.1 L.2.1 L.2.2.1 L.2.2.2 (forbMask skip) (normalZ u v w)).testBit (posS r) = true := by
  intro L
  set n := normalZ u v w
  have hn := normalZ_bound hu hv hw
  have hL : L = (lane1 (fun i => (g i).1) 179, lane1 (fun i => (g i).2.1) 179,
                 lane1 (fun i => (g i).2.2.1) 179, lane1 (fun i => (g i).2.2.2) 179) :=
    lanesOf_eq g
  set T : V4Z := (tail1 (fun i => (g i).1) r, tail1 (fun i => (g i).2.1) r,
                  tail1 (fun i => (g i).2.2.1) r, tail1 (fun i => (g i).2.2.2) r)
  set U : V4Z := (upper1 (fun i => (g i).1) r, upper1 (fun i => (g i).2.1) r,
                  upper1 (fun i => (g i).2.2.1) r, upper1 (fun i => (g i).2.2.2) r)
  have hbil_L : n.1 * L.1 + n.2.1 * L.2.1 + n.2.2.1 * L.2.2.1 + n.2.2.2 * L.2.2.2 =
      bilZ n T + 2 * highS r * bilZ n U := by
    have s0 := lane1_split (fun i => (g i).1) hr
    have s1 := lane1_split (fun i => (g i).2.1) hr
    have s2 := lane1_split (fun i => (g i).2.2.1) hr
    have s3 := lane1_split (fun i => (g i).2.2.2) hr
    have hz' : n.1 * (g r).1 + n.2.1 * (g r).2.1 + n.2.2.1 * (g r).2.2.1 + n.2.2.2 * (g r).2.2.2 = 0 := hz
    rw [hL]
    dsimp only [bilZ, T, U]
    rw [s0, s1, s2, s3]
    linear_combination widthS r * hz'
  have hbound_prod : ∀ {A B W : ℤ}, |A| ≤ 6 * (2 : ℤ) ^ 90 → |B| * (2 : ℤ) ^ 97 ≤ W →
      |A * B| * (2 : ℤ) ^ 97 ≤ 6 * (2 : ℤ) ^ 90 * W := by
    intro A B W hA hB
    rw [abs_mul]
    calc |A| * |B| * (2 : ℤ) ^ 97 = |A| * (|B| * (2 : ℤ) ^ 97) := by ring
      _ ≤ (6 * (2 : ℤ) ^ 90) * W :=
          mul_le_mul hA hB (mul_nonneg (abs_nonneg _) (by positivity)) (by positivity)
  have hT_bd : |2 * bilZ n T| ≤ widthS r := by
    have b0 := hbound_prod hn.1 (lane1_bound (fun i => (g i).1) r (fun i hi => (hg i (by omega)).1))
    have b1 := hbound_prod hn.2.1 (lane1_bound (fun i => (g i).2.1) r (fun i hi => (hg i (by omega)).2.1))
    have b2 := hbound_prod hn.2.2.1 (lane1_bound (fun i => (g i).2.2.1) r (fun i hi => (hg i (by omega)).2.2.1))
    have b3 := hbound_prod hn.2.2.2 (lane1_bound (fun i => (g i).2.2.2) r (fun i hi => (hg i (by omega)).2.2.2))
    have hsum : |bilZ n T| * (2 : ℤ) ^ 97 ≤ 24 * (2 : ℤ) ^ 90 * widthS r := by
      dsimp only [bilZ, T, tail1]
      have htri : |n.1 * lane1 (fun i => (g i).1) r + n.2.1 * lane1 (fun i => (g i).2.1) r +
          n.2.2.1 * lane1 (fun i => (g i).2.2.1) r + n.2.2.2 * lane1 (fun i => (g i).2.2.2) r| ≤
          |n.1 * lane1 (fun i => (g i).1) r| + |n.2.1 * lane1 (fun i => (g i).2.1) r| +
          |n.2.2.1 * lane1 (fun i => (g i).2.2.1) r| + |n.2.2.2 * lane1 (fun i => (g i).2.2.2) r| := by
        have h1 := abs_add_le (n.1 * lane1 (fun i => (g i).1) r + n.2.1 * lane1 (fun i => (g i).2.1) r +
          n.2.2.1 * lane1 (fun i => (g i).2.2.1) r) (n.2.2.2 * lane1 (fun i => (g i).2.2.2) r)
        have h2 := abs_add_le (n.1 * lane1 (fun i => (g i).1) r + n.2.1 * lane1 (fun i => (g i).2.1) r)
          (n.2.2.1 * lane1 (fun i => (g i).2.2.1) r)
        have h3 := abs_add_le (n.1 * lane1 (fun i => (g i).1) r) (n.2.1 * lane1 (fun i => (g i).2.1) r)
        linarith
      have hmul := mul_le_mul_of_nonneg_right htri (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ 97)
      linarith
    have hwpos : (0 : ℤ) ≤ widthS r := by unfold widthS; positivity
    have hpos90 : (0 : ℤ) < (2 : ℤ) ^ 90 := by positivity
    have h97 : (2 : ℤ) ^ 97 = 128 * (2 : ℤ) ^ 90 := by norm_num
    rw [h97] at hsum
    rw [abs_mul, abs_of_nonneg (by decide : (0 : ℤ) ≤ 2)]
    have h1 : (2 * |bilZ n T|) * (2 : ℤ) ^ 90 ≤ widthS r * (2 : ℤ) ^ 90 := by
      have hnn : (0 : ℤ) ≤ (2 : ℤ) ^ 90 * widthS r := mul_nonneg (le_of_lt hpos90) hwpos
      linarith
    exact le_of_mul_le_mul_right h1 hpos90
  have hL_bd : |2 * (n.1 * L.1 + n.2.1 * L.2.1 + n.2.2.1 * L.2.2.1 + n.2.2.2 * L.2.2.2)| ≤ biasS := by
    have b0 := hbound_prod hn.1 (lane1_bound (fun i => (g i).1) 179 (fun i hi => (hg i hi).1))
    have b1 := hbound_prod hn.2.1 (lane1_bound (fun i => (g i).2.1) 179 (fun i hi => (hg i hi).2.1))
    have b2 := hbound_prod hn.2.2.1 (lane1_bound (fun i => (g i).2.2.1) 179 (fun i hi => (hg i hi).2.2.1))
    have b3 := hbound_prod hn.2.2.2 (lane1_bound (fun i => (g i).2.2.2) 179 (fun i hi => (hg i hi).2.2.2))
    have hsum : |n.1 * L.1 + n.2.1 * L.2.1 + n.2.2.1 * L.2.2.1 + n.2.2.2 * L.2.2.2| * (2 : ℤ) ^ 97 ≤
        24 * (2 : ℤ) ^ 90 * widthS 179 := by
      rw [hL]; dsimp only
      have htri : |n.1 * lane1 (fun i => (g i).1) 179 + n.2.1 * lane1 (fun i => (g i).2.1) 179 +
          n.2.2.1 * lane1 (fun i => (g i).2.2.1) 179 + n.2.2.2 * lane1 (fun i => (g i).2.2.2) 179| ≤
          |n.1 * lane1 (fun i => (g i).1) 179| + |n.2.1 * lane1 (fun i => (g i).2.1) 179| +
          |n.2.2.1 * lane1 (fun i => (g i).2.2.1) 179| + |n.2.2.2 * lane1 (fun i => (g i).2.2.2) 179| := by
        have h1 := abs_add_le (n.1 * lane1 (fun i => (g i).1) 179 + n.2.1 * lane1 (fun i => (g i).2.1) 179 +
          n.2.2.1 * lane1 (fun i => (g i).2.2.1) 179) (n.2.2.2 * lane1 (fun i => (g i).2.2.2) 179)
        have h2 := abs_add_le (n.1 * lane1 (fun i => (g i).1) 179 + n.2.1 * lane1 (fun i => (g i).2.1) 179)
          (n.2.2.1 * lane1 (fun i => (g i).2.2.1) 179)
        have h3 := abs_add_le (n.1 * lane1 (fun i => (g i).1) 179) (n.2.1 * lane1 (fun i => (g i).2.1) 179)
        linarith
      have hmul := mul_le_mul_of_nonneg_right htri (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ 97)
      linarith
    have hbb : widthS 179 ≤ 2 * biasS := biasS_big
    have hpos90 : (0 : ℤ) < (2 : ℤ) ^ 90 := by positivity
    have h97 : (2 : ℤ) ^ 97 = 128 * (2 : ℤ) ^ 90 := by norm_num
    rw [h97] at hsum
    rw [abs_mul, abs_of_nonneg (by decide : (0 : ℤ) ≤ 2)]
    have h1 : (2 * |n.1 * L.1 + n.2.1 * L.2.1 + n.2.2.1 * L.2.2.1 + n.2.2.2 * L.2.2.2|) * (2 : ℤ) ^ 90 ≤
        biasS * (2 : ℤ) ^ 90 := by
      have h2 : widthS 179 * (2 : ℤ) ^ 90 ≤ (2 * biasS) * (2 : ℤ) ^ 90 :=
        mul_le_mul_of_nonneg_right hbb (le_of_lt hpos90)
      have h3 : (0 : ℤ) ≤ (2 : ℤ) ^ 90 * widthS 179 :=
        mul_nonneg (le_of_lt hpos90) (by unfold widthS; positivity)
      linarith
    exact le_of_mul_le_mul_right h1 hpos90
  have hlc := laneConst_valid ⟨r, hr⟩
  have hq := Int.emod_add_mul_ediv biasS (2 * highS r)
  have hd := abs_le.mp hT_bd
  have hLd := abs_le.mp hL_bd
  have hh : 3 * widthS r < highS r := by
    have heq : highS r = (2 : ℤ) ^ 127 * widthS r := by
      unfold highS posS widthS; rw [pow_add, mul_comm]
    rw [heq]
    exact mul_lt_mul_of_pos_right (by decide) (by unfold widthS; positivity)
  have hp : highS r = (2 : ℤ) ^ (posS r) := rfl
  set d := n.1 * L.1 + n.2.1 * L.2.1 + n.2.2.1 * L.2.2.1 + n.2.2.2 * L.2.2.2
  have hd2 : d + d = 2 * d := by ring
  have hpos1 : 0 ≤ biasS + (d + d) := by linarith
  have hpos2 : 0 ≤ biasS - (d + d) := by linarith
  have hBit1 : (biasS + (d + d)).toNat.testBit (posS r) = true := by
    apply upper_bit_s (y := biasS % (2 * highS r) + 2 * bilZ n T)
      (h := biasS / (2 * highS r) + 2 * bilZ n U) hpos1
    · rw [← hp, hd2, hbil_L]; linear_combination -hq
    · rw [← hp]; linarith [hlc.1]
    · rw [← hp]; linarith [hlc.2]
  have hBit2 : (biasS - (d + d)).toNat.testBit (posS r) = true := by
    apply upper_bit_s (y := biasS % (2 * highS r) - 2 * bilZ n T)
      (h := biasS / (2 * highS r) - 2 * bilZ n U) hpos2
    · rw [← hp, hd2, hbil_L]; linear_combination -hq
    · rw [← hp]; linarith [hlc.1]
    · rw [← hp]; linarith [hlc.2]
  have hBit3 : (forbMask skip).testBit (posS r) = true := forbMask_testBit skip hr hns
  dsimp only [bothF]
  rw [Nat.testBit_and, Nat.testBit_and, hBit1, hBit2, hBit3]
  rfl

-- Fast SIMD 1-erasure survival checker
abbrev RowZ := ℕ × ℕ × ℕ × V4Z × V4Z × ℕ

def mkRowZ (t i : ℕ) : RowZ :=
  (i, tabMask t i, owner i, pZ1 t i, pZ2 t i, bitS i)

def checkTripleZ (l10 l11 l12 l13 l20 l21 l22 l23 : ℤ) (fmask : ℕ) (ra rb rc : RowZ) : Bool :=
  let allow := ra.2.2.2.2.2 ||| rb.2.2.2.2.2 ||| rc.2.2.2.2.2
  let m1 := bothF l10 l11 l12 l13 fmask (normalZ ra.2.2.2.1 rb.2.2.2.1 rc.2.2.2.1)
  if (m1 &&& allow) == m1 then true
  else
    let m2 := bothF l20 l21 l22 l23 fmask (normalZ ra.2.2.2.2.1 rb.2.2.2.2.1 rc.2.2.2.2.1)
    (m2 &&& allow) == m2

def checkAdjC (l10 l11 l12 l13 l20 l21 l22 l23 : ℤ) (fmask : ℕ) (ra rb : RowZ) : List RowZ → Bool
  | [] => true
  | rc :: rest =>
    (if rc.2.2.1 == rb.2.2.1 || ((rb.2.1 &&& rc.2.1) == 0) then true
     else checkTripleZ l10 l11 l12 l13 l20 l21 l22 l23 fmask ra rb rc) &&
    checkAdjC l10 l11 l12 l13 l20 l21 l22 l23 fmask ra rb rest

def checkAdjB (l10 l11 l12 l13 l20 l21 l22 l23 : ℤ) (fmask : ℕ) (ra : RowZ) : List RowZ → Bool
  | [] => true
  | rb :: rest =>
    checkAdjC l10 l11 l12 l13 l20 l21 l22 l23 fmask ra rb rest &&
    checkAdjB l10 l11 l12 l13 l20 l21 l22 l23 fmask ra rest

def checkAllA (l10 l11 l12 l13 l20 l21 l22 l23 : ℤ) (fmask : ℕ) : List RowZ → Bool
  | [] => true
  | ra :: rest =>
    let adj := rest.filter fun rb => rb.2.2.1 != ra.2.2.1 && ((ra.2.1 &&& rb.2.1) != 0)
    checkAdjB l10 l11 l12 l13 l20 l21 l22 l23 fmask ra adj &&
    checkAllA l10 l11 l12 l13 l20 l21 l22 l23 fmask rest

def checkSimdFast (t : ℕ) (skip : List ℕ) : Bool :=
  let allR : List RowZ := (List.range 179).map (mkRowZ t)
  allR.all (fun r => boundV4B r.2.2.2.1 && boundV4B r.2.2.2.2.1) &&
  match lanesOf (allR.map fun r => r.2.2.2.1), lanesOf (allR.map fun r => r.2.2.2.2.1) with
  | (l10, l11, l12, l13), (l20, l21, l22, l23) =>
    checkAllA l10 l11 l12 l13 l20 l21 l22 l23 (forbMask skip) allR

lemma checkAdjC_spec {l10 l11 l12 l13 l20 l21 l22 l23 : ℤ} {fmask : ℕ} {ra rb : RowZ} :
    ∀ {l : List RowZ}, checkAdjC l10 l11 l12 l13 l20 l21 l22 l23 fmask ra rb l = true →
      ∀ rc ∈ l, rc.2.2.1 ≠ rb.2.2.1 → (rb.2.1 &&& rc.2.1) ≠ 0 →
        checkTripleZ l10 l11 l12 l13 l20 l21 l22 l23 fmask ra rb rc = true
  | [], _, _, h, _, _ => by simp at h
  | x :: xs, hok, rc, hmem, hpo, hbm => by
      simp only [checkAdjC, Bool.and_eq_true] at hok
      rcases List.mem_cons.mp hmem with rfl | htl
      · have hcond : (rc.2.2.1 == rb.2.2.1 || ((rb.2.1 &&& rc.2.1) == 0)) = false := by
          simp [hpo, hbm]
        rw [hcond] at hok; exact hok.1
      · exact checkAdjC_spec hok.2 rc htl hpo hbm

lemma checkAdjB_spec {l10 l11 l12 l13 l20 l21 l22 l23 : ℤ} {fmask : ℕ} {ra : RowZ} :
    ∀ {l : List RowZ}, l.Pairwise (fun x y => x.1 < y.1) →
      checkAdjB l10 l11 l12 l13 l20 l21 l22 l23 fmask ra l = true →
      ∀ rb ∈ l, ∀ rc ∈ l, rb.1 < rc.1 → rc.2.2.1 ≠ rb.2.2.1 → (rb.2.1 &&& rc.2.1) ≠ 0 →
        checkTripleZ l10 l11 l12 l13 l20 l21 l22 l23 fmask ra rb rc = true
  | [], _, _, _, h, _, _, _, _, _ => by simp at h
  | x :: xs, hpw, hok, rb, hrb, rc, hrc, hlt, hpo, hbm => by
      simp only [checkAdjB, Bool.and_eq_true] at hok
      rw [List.pairwise_cons] at hpw
      rcases List.mem_cons.mp hrb with rfl | hrb_tl
      · rcases List.mem_cons.mp hrc with rfl | hrc_tl
        · omega
        · exact checkAdjC_spec hok.1 rc hrc_tl hpo hbm
      · rcases List.mem_cons.mp hrc with rfl | hrc_tl
        · have := hpw.1 rb hrb_tl; omega
        · exact checkAdjB_spec hpw.2 hok.2 rb hrb_tl rc hrc_tl hlt hpo hbm

lemma checkAllA_spec {l10 l11 l12 l13 l20 l21 l22 l23 : ℤ} {fmask : ℕ} :
    ∀ {l : List RowZ}, l.Pairwise (fun x y => x.1 < y.1) →
      checkAllA l10 l11 l12 l13 l20 l21 l22 l23 fmask l = true →
      ∀ ra ∈ l, ∀ rb ∈ l, ∀ rc ∈ l, ra.1 < rb.1 → rb.1 < rc.1 →
        rb.2.2.1 ≠ ra.2.2.1 → (ra.2.1 &&& rb.2.1) ≠ 0 →
        rc.2.2.1 ≠ ra.2.2.1 → (ra.2.1 &&& rc.2.1) ≠ 0 →
        rc.2.2.1 ≠ rb.2.2.1 → (rb.2.1 &&& rc.2.1) ≠ 0 →
        checkTripleZ l10 l11 l12 l13 l20 l21 l22 l23 fmask ra rb rc = true
  | [], _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _ => by simp at h
  | x :: xs, hpw, hok, ra, hra, rb, hrb, rc, hrc, hab, hbc, hpab, hmab, hpac, hmac, hpbc, hmbc => by
      simp only [checkAllA, Bool.and_eq_true] at hok
      rw [List.pairwise_cons] at hpw
      rcases List.mem_cons.mp hra with rfl | hra_tl
      · rcases List.mem_cons.mp hrb with rfl | hrb_tl
        · omega
        · rcases List.mem_cons.mp hrc with rfl | hrc_tl
          · omega
          · have hrb_adj : rb ∈ xs.filter (fun r => r.2.2.1 != ra.2.2.1 && ((ra.2.1 &&& r.2.1) != 0)) := by
              rw [List.mem_filter]; exact ⟨hrb_tl, by simp [hpab, hmab]⟩
            have hrc_adj : rc ∈ xs.filter (fun r => r.2.2.1 != ra.2.2.1 && ((ra.2.1 &&& r.2.1) != 0)) := by
              rw [List.mem_filter]; exact ⟨hrc_tl, by simp [hpac, hmac]⟩
            exact checkAdjB_spec (hpw.2.filter _) hok.1 rb hrb_adj rc hrc_adj hbc hpbc hmbc
      · rcases List.mem_cons.mp hrb with rfl | hrb_tl
        · have := hpw.1 ra hra_tl; omega
        · rcases List.mem_cons.mp hrc with rfl | hrc_tl
          · have := hpw.1 ra hra_tl; omega
          · exact checkAllA_spec hpw.2 hok.2 ra hra_tl rb hrb_tl rc hrc_tl hab hbc hpab hmab hpac hmac hpbc hmbc

-- Geometry helpers for completing size-1 and size-2 families to pairwise-touching triples
lemma every_pt_three_parents_bool :
    ((List.range 171).all fun x => 3 ≤ (List.range 28).countP (fun p => (om p).testBit x)) = true := by
  decide +kernel

lemma parent_owner_ok :
    ∀ p : Fin 28, owner p.val = p.val ∧ isVarRow p.val = false := by
  decide +kernel

lemma masks_nonempty_ok :
    (((List.range 179).all fun i => isVarRow i || (om i != 0)) &&
     ((List.range 28).all fun u => varBmsL.getD u 0 != 0)) = true := by
  decide +kernel

lemma tabMask_ne_zero (t : Fin 64) {i : ℕ} (hi : i < 179) : tabMask t.val i ≠ 0 := by
  have hne := Bool.and_eq_true_iff.mp masks_nonempty_ok
  rcases tabMask_var_cases t hi with ⟨hnv, htm⟩ | ⟨k, _, htm, _⟩
  · have h1 := List.all_eq_true.mp hne.1 i (List.mem_range.mpr hi)
    simp only [hnv, Bool.false_or, bne_iff_ne, ne_eq] at h1
    rw [htm]; exact h1
  · have h2 := List.all_eq_true.mp hne.2 (varIdxOf t.val k.val) (List.mem_range.mpr (varIdx_lt28 t k))
    simp only [bne_iff_ne, ne_eq] at h2
    rw [htm]; exact h2

lemma exists_bit_of_ne_zero {m : ℕ} (hlt : m < 2 ^ 171) (hne : m ≠ 0) :
    ∃ x < 171, m.testBit x = true := by
  by_contra hall
  push Not at hall
  apply hne
  apply Nat.eq_of_testBit_eq
  intro x
  rw [Nat.zero_testBit]
  by_cases hx : x < 171
  · exact Bool.eq_false_iff.mpr (hall x hx)
  · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))

lemma three_parents_of_pt {x : ℕ} (hx : x < 171) :
    ∃ p1 p2 p3 : ℕ, p1 < 28 ∧ p2 < 28 ∧ p3 < 28 ∧
      p1 ≠ p2 ∧ p1 ≠ p3 ∧ p2 ≠ p3 ∧
      (om p1).testBit x = true ∧ (om p2).testBit x = true ∧ (om p3).testBit x = true := by
  set L := (List.range 28).filter fun p => (om p).testBit x
  have hlen : 3 ≤ L.length := by
    have h := List.all_eq_true.mp every_pt_three_parents_bool x (List.mem_range.mpr hx)
    simp only [decide_eq_true_eq, List.countP_eq_length_filter] at h
    exact h
  have hnd : L.Nodup := List.nodup_range.filter _
  have hmem : ∀ p ∈ L, p < 28 ∧ (om p).testBit x = true := by
    intro p hp
    have := List.mem_filter.mp hp
    exact ⟨List.mem_range.mp this.1, this.2⟩
  clear_value L
  rcases L with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, rest⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    have hp1 := hmem p1 (by simp)
    have hp2 := hmem p2 (by simp)
    have hp3 := hmem p3 (by simp)
    exact ⟨p1, p2, p3, hp1.1, hp2.1, hp3.1, hnd.1.1, hnd.1.2.1, hnd.2.1.1, hp1.2, hp2.2, hp3.2⟩

lemma parent_tabMask (t : Fin 64) {p : ℕ} (hp : p < 28) :
    owner p = p ∧ tabMask t.val p = om p := by
  have hpo := (parent_owner_ok ⟨p, hp⟩).1
  refine ⟨hpo, ?_⟩
  have h1 : p ≠ 94 := by omega
  have h2 : p ≠ 95 := by omega
  have h3 : p ≠ 138 := by omega
  have h4 : p ≠ 140 := by omega
  have h5 : p ≠ 175 := by omega
  have h6 : p ≠ 176 := by omega
  simp [tabMask, h1, h2, h3, h4, h5, h6]

lemma band_ne_zero_of_bit {a b x : ℕ} (ha : a.testBit x = true) (hb : b.testBit x = true) :
    (a &&& b) ≠ 0 := by
  intro h0
  have hbit : (a &&& b).testBit x = true := by rw [Nat.testBit_and, ha, hb]; rfl
  rw [h0, Nat.zero_testBit] at hbit
  cases hbit

set_option maxHeartbeats 1600000 in
lemma survives_of_checkSimd (t : Fin 64) (skip : List ℕ) (hlen : skip.length ≤ 100)
    (hchk : checkSimdFast t.val skip = true) :
    ∀ e ∈ I, e ∉ skip → survivesP (tableOfIdx t) e := by
  classical
  intro e heI he_ns w v hw hv hsq
  let i0 : Fin 2 := ⟨t.val / 32, by omega⟩
  let i1 : Fin 8 := ⟨(t.val / 4) % 8, by omega⟩
  let i2 : Fin 4 := ⟨t.val % 4, by omega⟩
  have ht_eq : i0.val * 32 + i1.val * 4 + i2.val = t.val := by dsimp only [i0, i1, i2]; omega
  have htab_eq : tableOfIdx t = tableOf i0 i1 i2 := rfl
  rw [htab_eq] at hsq
  have heI' : e < 179 := Finset.mem_range.mp heI
  let m : ℕ → ℝ := fun x => w x + v x
  let d : ℕ → ℝ := fun x => w x - v x
  let F : Finset ℕ := (I.erase e).filter fun i => linOf (tabOf (tableOf i0 i1 i2) i) d ≠ 0
  have hm_pos : ∀ x ∈ D, 0 < m x := fun x hx => add_pos (hw x hx) (hv x hx)
  have hlin_sub : ∀ i, linOf (tabOf (tableOf i0 i1 i2) i) d =
      linOf (tabOf (tableOf i0 i1 i2) i) w - linOf (tabOf (tableOf i0 i1 i2) i) v := by
    intro i; simp only [linOf, d, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> ring
  have hlin_add : ∀ i, linOf (tabOf (tableOf i0 i1 i2) i) m =
      linOf (tabOf (tableOf i0 i1 i2) i) w + linOf (tabOf (tableOf i0 i1 i2) i) v := by
    intro i; simp only [linOf, m, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> ring
  have hHalf : ∀ i ∈ F, 2 * ∑ x ∈ tabOf (tableOf i0 i1 i2) i, m x = ∑ x ∈ D, m x := by
    intro i hi
    obtain ⟨hi_er, hdnz⟩ := Finset.mem_filter.mp hi
    have hsqi := sq_eq_sq_iff_eq_or_eq_neg.mp (hsq i hi_er)
    have hadd0 : linOf (tabOf (tableOf i0 i1 i2) i) m = 0 := by
      rw [hlin_add]
      rcases hsqi with h1 | h1
      · exfalso; exact hdnz (by rw [hlin_sub, h1, sub_self])
      · linarith
    have he' (x : ℕ) : (if x ∈ tabOf (tableOf i0 i1 i2) i then -m x else m x) =
        m x - 2 * (if x ∈ tabOf (tableOf i0 i1 i2) i then m x else 0) := by split_ifs <;> ring
    rw [linOf] at hadd0
    simp_rw [he'] at hadd0
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_mem,
        Finset.inter_eq_right.mpr (tabOf_sub_D i0 i1 i2)] at hadd0
    linarith
  have hgeom := tabGeom_props t
  have htab_m : ∀ {i x : ℕ}, i < 179 → x < 171 →
      ((tabMask t.val i).testBit x = true ↔ x ∈ tabOf (tableOf i0 i1 i2) i) := by
    intro i x hi hx; have := tabMask_iff i0 i1 i2 hi hx; rwa [ht_eq] at this
  have hF_touch : ∀ a ∈ F, ∀ b ∈ F, a ≠ b →
      owner a ≠ owner b ∧ (tabMask t.val a &&& tabMask t.val b) ≠ 0 := by
    intro a ha b hb hab
    have haI : a < 179 := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).2
    have hbI : b < 179 := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hb).1).2
    have hRa := tabOf_sub_D i0 i1 i2 (i := a)
    have hRb := tabOf_sub_D i0 i1 i2 (i := b)
    have hHa := hHalf a ha
    have hHb := hHalf b hb
    have hcard_le26 : ∀ r, r < 179 → (tabOf (tableOf i0 i1 i2) r).card ≤ 26 := by
      intro r hrI
      have hcard_eq : (tabOf (tableOf i0 i1 i2) r).card =
          (List.range 171).countP fun x => (tabMask t.val r).testBit x := by
        have h1 : tabOf (tableOf i0 i1 i2) r =
            ((List.range 171).filter fun x => (tabMask t.val r).testBit x).toFinset := by
          ext x; simp only [List.mem_toFinset, List.mem_filter, List.mem_range]
          constructor
          · intro hx; have hx' := Finset.mem_range.mp (tabOf_sub_D i0 i1 i2 hx); exact ⟨hx', (htab_m hrI hx').mpr hx⟩
          · rintro ⟨hx', hb'⟩; exact (htab_m hrI hx').mp hb'
        rw [h1, List.toFinset_card_of_nodup (List.nodup_range.filter _), List.countP_eq_length_filter]
      rw [hcard_eq]; exact (hgeom.1 ⟨r, hrI⟩).2.1
    have hnot_disj : ¬ Disjoint (tabOf (tableOf i0 i1 i2) a) (tabOf (tableOf i0 i1 i2) b) := by
      intro hd
      have hunion_lt : (tabOf (tableOf i0 i1 i2) a ∪ tabOf (tableOf i0 i1 i2) b).card < D.card := by
        have := Finset.card_union_le (tabOf (tableOf i0 i1 i2) a) (tabOf (tableOf i0 i1 i2) b)
        have := hcard_le26 a haI; have := hcard_le26 b hbI; rw [D, Finset.card_range]; omega
      have hne_sdiff : (D \ (tabOf (tableOf i0 i1 i2) a ∪ tabOf (tableOf i0 i1 i2) b)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hemp
        have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
      obtain ⟨z0, hz0⟩ := hne_sdiff
      have hs0 : ∑ x ∈ D \ (tabOf (tableOf i0 i1 i2) a ∪ tabOf (tableOf i0 i1 i2) b), m x = 0 := by
        have hsum_u := Finset.sum_sdiff (Finset.union_subset hRa hRb) (f := m)
        rw [Finset.sum_union hd] at hsum_u; linarith
      have hpos_sum := Finset.sum_pos (fun x hx => hm_pos x (Finset.mem_sdiff.mp hx).1) ⟨z0, hz0⟩
      linarith
    have hbit_nz : (tabMask t.val a &&& tabMask t.val b) ≠ 0 := by
      obtain ⟨x, hxa, hxb⟩ := Finset.not_disjoint_iff.mp hnot_disj
      have hx' : x < 171 := Finset.mem_range.mp (hRa hxa)
      exact band_ne_zero_of_bit ((htab_m haI hx').mpr hxa) ((htab_m hbI hx').mpr hxb)
    have hnot_sub : ∀ {u v : ℕ}, u ∈ F → v ∈ F → u ≠ v →
        ¬ (tabOf (tableOf i0 i1 i2) u ⊆ tabOf (tableOf i0 i1 i2) v) := by
      intro u v hu hv huv hsub
      have hHu := hHalf u hu; have hHv := hHalf v hv
      have hRv := tabOf_sub_D i0 i1 i2 (i := v)
      have hs0 : ∑ x ∈ tabOf (tableOf i0 i1 i2) v \ tabOf (tableOf i0 i1 i2) u, m x = 0 := by
        have := Finset.sum_sdiff hsub (f := m); linarith
      have hemp : tabOf (tableOf i0 i1 i2) v \ tabOf (tableOf i0 i1 i2) u = ∅ := by
        by_contra hne'
        obtain ⟨z0, hz0⟩ := Finset.nonempty_iff_ne_empty.mpr hne'
        have := Finset.sum_pos (fun x hx => hm_pos x (hRv (Finset.mem_sdiff.mp hx).1)) ⟨z0, hz0⟩; linarith
      have heq_set := Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      have huI : u < 179 := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hu).1).2
      have hvI : v < 179 := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).2
      have hmask_eq : tabMask t.val u = tabMask t.val v := by
        apply Nat.eq_of_testBit_eq; intro x
        by_cases hx : x < 171
        · rw [Bool.eq_iff_iff, htab_m huI hx, htab_m hvI hx, heq_set]
        · have hle : 2 ^ 171 ≤ 2 ^ x := Nat.pow_le_pow_right (by omega) (by omega)
          rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (tabMask_lt t ⟨u, huI⟩) hle),
              Nat.testBit_lt_two_pow (lt_of_lt_of_le (tabMask_lt t ⟨v, hvI⟩) hle)]
      exact tabMask_nodup t ⟨u, huI⟩ ⟨v, hvI⟩ (fun h => huv (congrArg Fin.val h)) hmask_eq
    refine ⟨?_, hbit_nz⟩
    intro hpar_eq
    rcases hgeom.2.2 ⟨a, haI⟩ ⟨b, hbI⟩ hpar_eq with h0 | hsub_a | hsub_b
    · exact hbit_nz h0
    · apply hnot_sub ha hb hab; intro x hxa
      have hx' := Finset.mem_range.mp (hRa hxa)
      have hband : (tabMask t.val a &&& tabMask t.val b).testBit x = true := by rw [hsub_a]; exact (htab_m haI hx').mpr hxa
      rw [Nat.testBit_and, Bool.and_eq_true] at hband; exact (htab_m hbI hx').mp hband.2
    · apply hnot_sub hb ha hab.symm; intro x hxb
      have hx' := Finset.mem_range.mp (hRb hxb)
      have hband : (tabMask t.val a &&& tabMask t.val b).testBit x = true := by rw [hsub_b]; exact (htab_m hbI hx').mpr hxb
      rw [Nat.testBit_and, Bool.and_eq_true] at hband; exact (htab_m haI hx').mp hband.1
  have hpar_touch : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → parTouch (owner a) (owner b) = true := by
    intro a ha b hb hab
    obtain ⟨hne_p, hnz⟩ := hF_touch a ha b hb hab
    have haI : a < 179 := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).2
    have hbI : b < 179 := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hb).1).2
    have hga := (hgeom.1 ⟨a, haI⟩).1
    have hgb := (hgeom.1 ⟨b, hbI⟩).1
    have hpar_nz : (om (owner a) &&& om (owner b)) ≠ 0 := by
      intro h0; apply hnz; apply Nat.eq_of_testBit_eq; intro x; rw [Nat.zero_testBit]
      by_contra h1
      have htrue := Bool.eq_true_of_not_eq_false h1
      rw [Nat.testBit_and, Bool.and_eq_true] at htrue
      have hp1 : (om (owner a)).testBit x = true := by
        have := congrArg (fun n : ℕ => n.testBit x) hga; rw [Nat.testBit_and, htrue.1, Bool.true_and] at this; exact this
      have hp2 : (om (owner b)).testBit x = true := by
        have := congrArg (fun n : ℕ => n.testBit x) hgb; rw [Nat.testBit_and, htrue.2, Bool.true_and] at this; exact this
      have := congrArg (fun n : ℕ => n.testBit x) h0; rw [Nat.testBit_and, hp1, hp2] at this; simp at this
    simp [parTouch, hne_p, hpar_nz]
  have hF_le3 : F.card ≤ 3 := by
    by_contra hbig; push Not at hbig
    obtain ⟨a, b, c, r, ha, hb, hc, hr, ab, ac, ar, bc, br, cr⟩ := Finset.three_lt_card_iff.mp hbig
    have haI : a < 179 := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).2
    have hbI : b < 179 := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hb).1).2
    have hcI : c < 179 := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hc).1).2
    have hrI : r < 179 := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hr).1).2
    exact noFour_par ⟨owner a, owner_lt ⟨a, haI⟩⟩ ⟨owner b, owner_lt ⟨b, hbI⟩⟩
      ⟨owner c, owner_lt ⟨c, hcI⟩⟩ ⟨owner r, owner_lt ⟨r, hrI⟩⟩
      (hpar_touch a ha b hb ab) (hpar_touch a ha c hc ac) (hpar_touch a ha r hr ar)
      (hpar_touch b hb c hc bc) (hpar_touch b hb r hr br) (hpar_touch c hc r hr cr)
  -- Show F = ∅ via SIMD 128-bit lanes
  have hF_empty : F = ∅ := by
    by_contra hneF
    have hF_ne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hneF
    have hcard_cases : F.card = 1 ∨ F.card = 2 ∨ F.card = 3 := by
      have := Finset.card_pos.mpr hF_ne; omega
    -- Complete F to a pairwise-touching triple W ⊆ I with distinct owners
    have hW_ex : ∃ W : Finset ℕ, W.card = 3 ∧ F ⊆ W ∧ (∀ x ∈ W, x < 179) ∧
        (∀ x ∈ W, ∀ y ∈ W, x ≠ y → owner x ≠ owner y ∧ (tabMask t.val x &&& tabMask t.val y) ≠ 0) := by
      rcases hcard_cases with h1 | h2 | h3
      · obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp h1
        have haF : a ∈ F := by rw [ha_eq]; simp
        have haI : a < 179 := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_filter.mp haF).1).2
        obtain ⟨x, hx171, hxa⟩ := exists_bit_of_ne_zero (tabMask_lt t ⟨a, haI⟩) (tabMask_ne_zero t haI)
        obtain ⟨p1, p2, p3, hp1, hp2, hp3, h12, h13, h23, hx1, hx2, hx3⟩ := three_parents_of_pt hx171
        obtain ⟨b, c, hb28, hc28, hbc, hba, hca, hxb, hxc⟩ :
            ∃ b c : ℕ, b < 28 ∧ c < 28 ∧ b ≠ c ∧ b ≠ owner a ∧ c ≠ owner a ∧
              (om b).testBit x = true ∧ (om c).testBit x = true := by
          by_cases h1a : p1 = owner a
          · exact ⟨p2, p3, hp2, hp3, h23, by omega, by omega, hx2, hx3⟩
          · by_cases h2a : p2 = owner a
            · exact ⟨p1, p3, hp1, hp3, h13, h1a, by omega, hx1, hx3⟩
            · exact ⟨p1, p2, hp1, hp2, h12, h1a, h2a, hx1, hx2⟩
        obtain ⟨hob, hmb⟩ := parent_tabMask t hb28
        obtain ⟨hoc, hmc⟩ := parent_tabMask t hc28
        have hab : a ≠ b := fun h => hba (by rw [← hob, ← h])
        have hac : a ≠ c := fun h => hca (by rw [← hoc, ← h])
        refine ⟨{a, b, c}, Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩,
          by rw [ha_eq]; simp, ?_, ?_⟩
        · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> omega
        · intro u hu v hv huv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
          · exact absurd rfl huv
          · exact ⟨by rw [hob]; exact hba.symm, band_ne_zero_of_bit hxa (by rw [hmb]; exact hxb)⟩
          · exact ⟨by rw [hoc]; exact hca.symm, band_ne_zero_of_bit hxa (by rw [hmc]; exact hxc)⟩
          · exact ⟨by rw [hob]; exact hba, band_ne_zero_of_bit (by rw [hmb]; exact hxb) hxa⟩
          · exact absurd rfl huv
          · exact ⟨by rw [hob, hoc]; exact hbc, band_ne_zero_of_bit (by rw [hmb]; exact hxb) (by rw [hmc]; exact hxc)⟩
          · exact ⟨by rw [hoc]; exact hca, band_ne_zero_of_bit (by rw [hmc]; exact hxc) hxa⟩
          · exact ⟨by rw [hob, hoc]; exact hbc.symm, band_ne_zero_of_bit (by rw [hmc]; exact hxc) (by rw [hmb]; exact hxb)⟩
          · exact absurd rfl huv
      · obtain ⟨a, b, hab, hFeq⟩ := Finset.card_eq_two.mp h2
        have haF : a ∈ F := by rw [hFeq]; simp
        have hbF : b ∈ F := by rw [hFeq]; simp
        have haI : a < 179 := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_filter.mp haF).1).2
        have hbI : b < 179 := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hbF).1).2
        obtain ⟨hp_ab, hm_ab⟩ := hF_touch a haF b hbF hab
        have hband_lt : (tabMask t.val a &&& tabMask t.val b) < 2 ^ 171 :=
          lt_of_le_of_lt Nat.and_le_left (tabMask_lt t ⟨a, haI⟩)
        obtain ⟨x, hx171, hxab⟩ := exists_bit_of_ne_zero hband_lt hm_ab
        rw [Nat.testBit_and, Bool.and_eq_true] at hxab
        obtain ⟨p1, p2, p3, hp1, hp2, hp3, h12, h13, h23, hx1, hx2, hx3⟩ := three_parents_of_pt hx171
        obtain ⟨c, hc28, hca, hcb, hxc⟩ :
            ∃ c : ℕ, c < 28 ∧ c ≠ owner a ∧ c ≠ owner b ∧ (om c).testBit x = true := by
          by_cases h1 : p1 ≠ owner a ∧ p1 ≠ owner b
          · exact ⟨p1, hp1, h1.1, h1.2, hx1⟩
          · by_cases h2' : p2 ≠ owner a ∧ p2 ≠ owner b
            · exact ⟨p2, hp2, h2'.1, h2'.2, hx2⟩
            · exact ⟨p3, hp3, by omega, by omega, hx3⟩
        obtain ⟨hoc, hmc⟩ := parent_tabMask t hc28
        have hac : a ≠ c := fun h => hca (by rw [← hoc, ← h])
        have hbc : b ≠ c := fun h => hcb (by rw [← hoc, ← h])
        refine ⟨{a, b, c}, Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩,
          by rw [hFeq]; simp [Finset.insert_subset_iff], ?_, ?_⟩
        · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> omega
        · intro u hu v hv huv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
          · exact absurd rfl huv
          · exact ⟨hp_ab, hm_ab⟩
          · exact ⟨by rw [hoc]; exact hca.symm, band_ne_zero_of_bit hxab.1 (by rw [hmc]; exact hxc)⟩
          · exact ⟨hp_ab.symm, by rw [Nat.and_comm]; exact hm_ab⟩
          · exact absurd rfl huv
          · exact ⟨by rw [hoc]; exact hcb.symm, band_ne_zero_of_bit hxab.2 (by rw [hmc]; exact hxc)⟩
          · exact ⟨by rw [hoc]; exact hca, band_ne_zero_of_bit (by rw [hmc]; exact hxc) hxab.1⟩
          · exact ⟨by rw [hoc]; exact hcb, band_ne_zero_of_bit (by rw [hmc]; exact hxc) hxab.2⟩
          · exact absurd rfl huv
      · refine ⟨F, h3, Finset.Subset.refl _, ?_, hF_touch⟩
        intro z hz; exact Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hz).1).2
    obtain ⟨W, hW3, hFW, hW179, hWtouch⟩ := hW_ex
    let fW := W.orderEmbOfFin hW3
    let u0 := fW ⟨0, by omega⟩; let u1 := fW ⟨1, by omega⟩; let u2 := fW ⟨2, by omega⟩
    have h01 : u0 < u1 := fW.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have h12 : u1 < u2 := fW.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hu0W : u0 ∈ W := W.orderEmbOfFin_mem hW3 ⟨0, by omega⟩
    have hu1W : u1 ∈ W := W.orderEmbOfFin_mem hW3 ⟨1, by omega⟩
    have hu2W : u2 ∈ W := W.orderEmbOfFin_mem hW3 ⟨2, by omega⟩
    have hWeq : W = {u0, u1, u2} := by
      refine Eq.symm (Finset.eq_of_subset_of_card_le ?_ ?_)
      · simp [Finset.insert_subset_iff, hu0W, hu1W, hu2W]
      · rw [hW3, Finset.card_eq_three.mpr ⟨u0, u1, u2, by omega, by omega, by omega, rfl⟩]
    -- Pick r ∈ I \ (W ∪ skip) such that insert e F ⊆ insert r W
    obtain ⟨r, hrI, hr_ns, hr_nW, hFe_sub⟩ :
        ∃ r : ℕ, r < 179 ∧ r ∉ skip ∧ r ∉ W ∧ insert e F ⊆ insert r W := by
      by_cases heW : e ∈ W
      · have hcard_union : (W ∪ skip.toFinset).card < I.card := by
          have h1 := Finset.card_union_le W skip.toFinset
          have h2 := List.toFinset_card_le skip
          rw [I, Finset.card_range]; omega
        have hne_sd : (I \ (W ∪ skip.toFinset)).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]; intro hemp
          have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
        obtain ⟨r, hr⟩ := hne_sd
        obtain ⟨hrI', hrnu⟩ := Finset.mem_sdiff.mp hr
        rw [Finset.mem_union, not_or, List.mem_toFinset] at hrnu
        refine ⟨r, Finset.mem_range.mp hrI', hrnu.2, hrnu.1, ?_⟩
        exact Finset.insert_subset (Finset.mem_insert_of_mem heW)
          (hFW.trans (Finset.subset_insert r W))
      · refine ⟨e, heI', he_ns, heW, Finset.insert_subset_insert e hFW⟩
    have hru0 : r ≠ u0 := fun h => hr_nW (h ▸ hu0W)
    have hru1 : r ≠ u1 := fun h => hr_nW (h ▸ hu1W)
    have hru2 : r ≠ u2 := fun h => hr_nW (h ▸ hu2W)
    -- Unpack checkSimdFast
    dsimp only [checkSimdFast] at hchk
    obtain ⟨hbnd_all, hallA⟩ := Bool.and_eq_true_iff.mp hchk
    set allR : List RowZ := (List.range 179).map (mkRowZ t.val)
    have hbnd1 : ∀ i < 179, boundV4 (pZ1 t.val i) := fun i hi => by
      have h := List.all_eq_true.mp hbnd_all (mkRowZ t.val i)
        (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
      exact boundV4_of_bool (Bool.and_eq_true_iff.mp h).1
    have hbnd2 : ∀ i < 179, boundV4 (pZ2 t.val i) := fun i hi => by
      have h := List.all_eq_true.mp hbnd_all (mkRowZ t.val i)
        (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
      exact boundV4_of_bool (Bool.and_eq_true_iff.mp h).2
    have hpw_allR : allR.Pairwise (fun x y => x.1 < y.1) := by
      dsimp only [allR]
      rw [List.pairwise_map]
      exact List.pairwise_lt_range
    have hmem_allR : ∀ k, k < 179 → mkRowZ t.val k ∈ allR := fun k hk =>
      List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
    obtain ⟨hp01, hm01⟩ := hWtouch u0 hu0W u1 hu1W (by omega)
    obtain ⟨hp02, hm02⟩ := hWtouch u0 hu0W u2 hu2W (by omega)
    obtain ⟨hp12, hm12⟩ := hWtouch u1 hu1W u2 hu2W (by omega)
    set L1 := lanesOf (allR.map fun row => row.2.2.2.1)
    set L2 := lanesOf (allR.map fun row => row.2.2.2.2.1)
    have hL1_eq : L1 = lanesOf ((List.range 179).map (pZ1 t.val)) := by
      dsimp only [L1, allR]; rw [List.map_map]; rfl
    have hL2_eq : L2 = lanesOf ((List.range 179).map (pZ2 t.val)) := by
      dsimp only [L2, allR]; rw [List.map_map]; rfl
    have htrip : checkTripleZ L1.1 L1.2.1 L1.2.2.1 L1.2.2.2 L2.1 L2.2.1 L2.2.2.1 L2.2.2.2
        (forbMask skip) (mkRowZ t.val u0) (mkRowZ t.val u1) (mkRowZ t.val u2) = true :=
      checkAllA_spec hpw_allR hallA (mkRowZ t.val u0) (hmem_allR u0 (hW179 u0 hu0W))
        (mkRowZ t.val u1) (hmem_allR u1 (hW179 u1 hu1W))
        (mkRowZ t.val u2) (hmem_allR u2 (hW179 u2 hu2W))
        h01 h12 hp01.symm hm01 hp02.symm hm02 hp12.symm hm12
    have hallow_false : ((bitS u0 ||| bitS u1 ||| bitS u2).testBit (posS r)) = false := by
      have inj : Function.Injective posS := fun x y h => by unfold posS at h; omega
      simp only [bitS, Nat.testBit_or, Nat.testBit_two_pow, inj.eq_iff,
        Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨⟨hru0.symm, hru1.symm⟩, hru2.symm⟩
    have hvol_nz : volZ (pZ1 t.val u0) (pZ1 t.val u1) (pZ1 t.val u2) (pZ1 t.val r) ≠ 0 ∨
        volZ (pZ2 t.val u0) (pZ2 t.val u1) (pZ2 t.val u2) (pZ2 t.val r) ≠ 0 := by
      dsimp only [checkTripleZ, mkRowZ] at htrip
      split_ifs at htrip with h1
      · left; intro hz
        have hbit := zero_bit_univ (pZ1 t.val) hbnd1 (hbnd1 u0 (hW179 u0 hu0W))
          (hbnd1 u1 (hW179 u1 hu1W)) (hbnd1 u2 (hW179 u2 hu2W)) skip hrI hr_ns hz
        rw [← hL1_eq] at hbit
        have heq := beq_iff_eq.mp h1
        have hc := congrArg (fun n : ℕ => n.testBit (posS r)) heq
        rw [Nat.testBit_and, hbit, hallow_false] at hc
        cases hc
      · right; intro hz
        have hbit := zero_bit_univ (pZ2 t.val) hbnd2 (hbnd2 u0 (hW179 u0 hu0W))
          (hbnd2 u1 (hW179 u1 hu1W)) (hbnd2 u2 (hW179 u2 hu2W)) skip hrI hr_ns hz
        rw [← hL2_eq] at hbit
        have heq := beq_iff_eq.mp htrip
        have hc := congrArg (fun n : ℕ => n.testBit (posS r)) heq
        rw [Nat.testBit_and, hbit, hallow_false] at hc
        cases hc
    -- Build the 4-term linear equation for pZ1 and pZ2
    have hmk_eq : ∀ (g : ℕ → V4Z),
        (∀ m : Fin 4, (∑ i ∈ I, (coordZ (g i) m : ℝ) * linOf (tabOf (tableOf i0 i1 i2) i) d) = 0) →
        equationZ (g u0) (g u1) (g u2) (g r)
          (linOf (tabOf (tableOf i0 i1 i2) u0) d)
          (linOf (tabOf (tableOf i0 i1 i2) u1) d)
          (linOf (tabOf (tableOf i0 i1 i2) u2) d)
          (linOf (tabOf (tableOf i0 i1 i2) r) d) := by
      intro g hgan m
      have hsubI : insert r W ⊆ I :=
        Finset.insert_subset (Finset.mem_range.mpr hrI) (fun z hz => Finset.mem_range.mpr (hW179 z hz))
      have hsum := hgan m
      rw [← Finset.sum_subset hsubI] at hsum
      · rw [hWeq, Finset.sum_insert (by simp [hru0, hru1, hru2]),
            Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)] at hsum
        linarith
      · intro i hi hni
        have hne_e : i ≠ e := fun h => hni (hFe_sub (by rw [h]; exact Finset.mem_insert_self e F))
        have h0 : linOf (tabOf (tableOf i0 i1 i2) i) d = 0 := by
          by_contra hnz'
          exact hni (hFe_sub (Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne_e, hi⟩, hnz'⟩)))
        rw [h0, mul_zero]
    have hall_u_zero : linOf (tabOf (tableOf i0 i1 i2) u0) d = 0 ∧
        linOf (tabOf (tableOf i0 i1 i2) u1) d = 0 ∧
        linOf (tabOf (tableOf i0 i1 i2) u2) d = 0 := by
      rcases hvol_nz with hv1 | hv2
      · have h := independentZ hv1 (hmk_eq (pZ1 t.val) (fun m => by
          have := pZ1_annihilate i0 i1 i2 d m; rwa [ht_eq] at this))
        exact ⟨h.1, h.2.1, h.2.2.1⟩
      · have h := independentZ hv2 (hmk_eq (pZ2 t.val) (fun m => by
          have := pZ2_annihilate i0 i1 i2 d m; rwa [ht_eq] at this))
        exact ⟨h.1, h.2.1, h.2.2.1⟩
    obtain ⟨a0, ha0F⟩ := hF_ne
    have ha0W : a0 ∈ ({u0, u1, u2} : Finset ℕ) := hWeq ▸ hFW ha0F
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha0W
    have hnz0 := (Finset.mem_filter.mp ha0F).2
    rcases ha0W with rfl | rfl | rfl
    · exact hnz0 hall_u_zero.1
    · exact hnz0 hall_u_zero.2.1
    · exact hnz0 hall_u_zero.2.2
  -- Since F = ∅, linOf (tab i) d = 0 for all i ∈ I.erase e, so rankOK forces d = 0
  have hall0 : ∀ i ∈ I.erase e, linOf (tabOf (tableOf i0 i1 i2) i) d = 0 := by
    intro i hi
    by_contra hnz
    have hmem : i ∈ F := Finset.mem_filter.mpr ⟨hi, hnz⟩
    rw [hF_empty] at hmem; exact Finset.notMem_empty i hmem
  have hd0 := rankOK_of_tq i0 i1 i2 e heI d hall0
  exact fun x hx => sub_eq_zero.mp (hd0 x hx)

end OA05Proof
