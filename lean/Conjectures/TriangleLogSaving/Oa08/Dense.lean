import Conjectures.TriangleLogSaving.Oa08.Inverse

namespace OA08Frame
open Finset

-- Base 2^76 lane encoding across all 181 possible erasures.
def lanes (l : Fin 4) : ℤ :=
  (List.range 181).foldr (fun r t => vec r l + 2 ^ 76 * t) 0

def steps : ℕ := (2 ^ (76 * 181) - 1) / (2 ^ 76 - 1)
def heads : ℕ := steps * 2 ^ 75
def bias : ℤ := ↑(heads + steps)
def pos (r : ℕ) : ℕ := 76 * r + 75
def width (r : ℕ) : ℤ := 2 ^ (76 * r)
def high (r : ℕ) : ℤ := 2 ^ (pos r)
def upper (r : ℕ) (l : Fin 4) : ℤ := (lanes l + high r) / (2 * high r)
def tailD (r : ℕ) (l : Fin 4) : ℤ :=
  lanes l - 2 * high r * upper r l - width r * vec r l

def digitOK (r : ℕ) : Prop :=
  heads.testBit (pos r) = true ∧
  high r + width r ≤ bias % (2 * high r) ∧
  bias % (2 * high r) ≤ high r + 2 * width r ∧
  ∀ l : Fin 4, |tailD r l| * 2 ^ 55 ≤ width r

instance (r : ℕ) : Decidable (digitOK r) := by unfold digitOK; infer_instance

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma digit_valid : ∀ r : Fin 181, digitOK r := by decide +kernel

def bil (a b : V) : ℤ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3
def small (a : V) : Prop := ∀ i, |a i| ≤ 2 ^ 52
instance (a : V) : Decidable (small a) := by unfold small; infer_instance

def both (a : V) : ℕ :=
  (bias + 2 * bil a lanes).toNat &&& (bias - 2 * bil a lanes).toNat &&& heads

def signedOK (a : V) : Prop :=
  small a ∧ 0 ≤ bias + 2 * bil a lanes ∧ 0 ≤ bias - 2 * bil a lanes
instance (a : V) : Decidable (signedOK a) := by unfold signedOK; infer_instance

lemma upper_bit {p : ℕ} {t h y : ℤ} (ht : 0 ≤ t)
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

lemma high_eq (r : ℕ) : high r = 2 ^ 75 * width r := by
  rw [high, pos, pow_add, mul_comm, width]

lemma no_carry {r : ℕ} (h : digitOK r) {a : V} (ha : small a) :
    |2 * bil a (tailD r)| ≤ width r := by
  have he (i) : |a i * tailD r i| * 8 ≤ width r := by
    rw [abs_mul]
    have hh := mul_le_mul_of_nonneg_right (ha i) (abs_nonneg (tailD r i))
    linarith [h.2.2.2 i, abs_nonneg (tailD r i)]
  have hb (i) := abs_le.mp (show |a i * tailD r i| ≤ width r / 8 from
    (Int.le_ediv_iff_mul_le (by decide : (0 : ℤ) < 8)).mpr (he i))
  unfold bil
  rw [abs_le]
  constructor <;> linarith [hb 0, hb 1, hb 2, hb 3,
    Int.emod_nonneg (width r) (by decide : (8 : ℤ) ≠ 0),
    Int.emod_add_mul_ediv (width r) 8]

lemma zero_bit {r : ℕ} (hr : r ∈ I) {a : V} (ha : signedOK a)
    (hz : bil a (vec r) = 0) : (both a).testBit (pos r) = true := by
  have h : digitOK r := digit_valid ⟨_, mem_range.mp hr⟩
  have eq : bil a lanes = bil a (tailD r) + 2 * high r * bil a (upper r) := by
    calc
      _ = bil a (tailD r) + 2 * high r * bil a (upper r) + width r * bil a (vec r) := by
        unfold bil tailD; ring
      _ = _ := by rw [hz, mul_zero, add_zero]
  have hq := Int.emod_add_mul_ediv bias (2 * high r)
  have hd := abs_le.mp (no_carry h ha.1)
  have hh : 3 * width r < high r := by
    rw [high_eq]
    exact mul_lt_mul_of_pos_right (by decide) (by unfold width; positivity)
  have hp : high r = 2 ^ (pos r) := rfl
  have L : (bias + 2 * bil a lanes).toNat.testBit (pos r) = true := by
    apply upper_bit (y := bias % (2 * high r) + 2 * bil a (tailD r))
      (h := bias / (2 * high r) + 2 * bil a (upper r)) ha.2.1
    · rw [← hp, eq]; linear_combination -hq
    · rw [← hp]; linarith [h.2.1]
    · rw [← hp]; linarith [h.2.2.1]
  have M : (bias - 2 * bil a lanes).toNat.testBit (pos r) = true := by
    apply upper_bit (y := bias % (2 * high r) - 2 * bil a (tailD r))
      (h := bias / (2 * high r) - 2 * bil a (upper r)) ha.2.2
    · rw [← hp, eq]; linear_combination -hq
    · rw [← hp]; linarith [h.2.1]
    · rw [← hp]; linarith [h.2.2.1]
  rw [both, Nat.testBit_and, Nat.testBit_and, L, M, h.1]
  rfl

def minor (a b c : V) (i j k : Fin 4) : ℤ :=
  a i * (b j * c k - b k * c j) - a j * (b i * c k - b k * c i) + a k * (b i * c j - b j * c i)

def normal (a b c : V) : V :=
  ![minor a b c 1 2 3, -minor a b c 0 2 3, minor a b c 0 1 3, -minor a b c 0 1 2]

def vol (a b c d : V) : ℤ := bil (normal a b c) d

set_option maxHeartbeats 1200000 in
lemma cyclic (a b c d : V) : vol b c d a = -vol a b c d := by
  simp [vol, bil, normal, minor]
  ring

set_option maxHeartbeats 1500000 in
lemma nulls (a b c : V) : vol a b c a = 0 ∧ vol a b c b = 0 ∧ vol a b c c = 0 := by
  simp [vol, bil, normal, minor]
  exact ⟨by ring, by ring, by ring⟩

def equation (a b c d : V) (x y z t : ℝ) : Prop :=
  ∀ l, (a l : ℝ) * x + b l * y + c l * z + d l * t = 0

lemma last_zero {a b c d : V} {x y z t : ℝ} (h : vol a b c d ≠ 0)
    (he : equation a b c d x y z t) : t = 0 := by
  have ht : (vol a b c a : ℝ) * x + vol a b c b * y + vol a b c c * z + vol a b c d * t = 0 := by
    unfold vol bil
    push_cast
    linear_combination ((normal a b c 0 : ℤ) : ℝ) * he 0 + ((normal a b c 1 : ℤ) : ℝ) * he 1 +
      ((normal a b c 2 : ℤ) : ℝ) * he 2 + ((normal a b c 3 : ℤ) : ℝ) * he 3
  obtain ⟨p, q, s⟩ := nulls a b c
  rw [p, q, s] at ht
  simp only [Int.cast_zero, zero_mul, zero_add] at ht
  exact (mul_eq_zero.mp ht).resolve_left (by exact_mod_cast h)

lemma spin {a b c d : V} {x y z t : ℝ} (h : vol a b c d ≠ 0) (he : equation a b c d x y z t) :
    vol b c d a ≠ 0 ∧ equation b c d a y z t x := by
  refine ⟨by rwa [cyclic, neg_ne_zero], fun l => ?_⟩
  linarith only [he l]

lemma independent {a b c d : V} {x y z t : ℝ} (h : vol a b c d ≠ 0)
    (he : equation a b c d x y z t) : x = 0 ∧ y = 0 ∧ z = 0 ∧ t = 0 := by
  obtain ⟨h1, e1⟩ := spin h he
  obtain ⟨h2, e2⟩ := spin h1 e1
  obtain ⟨h3, e3⟩ := spin h2 e2
  exact ⟨last_zero h1 e1, last_zero h2 e2, last_zero h3 e3, last_zero h he⟩

-- Depth-3 laminar bundles: u = 0 -> {i}, 1 -> {i, label i}, 2 -> {i, mid i}, 3 -> {i, mid i, label i}
def bundle (i : ℕ) (u : Fin 4) : Finset ℕ :=
  match u.val with
  | 0 => {i}
  | 1 => {i, label i}
  | 2 => {i, mid i}
  | _ => {i, mid i, label i}

def bv (i : ℕ) (u : Fin 4) : V :=
  match u.val with
  | 0 => vec i
  | 1 => vec i + vec (label i)
  | 2 => vec i + vec (mid i)
  | _ => vec i + vec (mid i) + vec (label i)

def token (i : ℕ) (u : Fin 4) : ℕ :=
  match u.val with
  | 0 => 2 ^ pos i
  | 1 => 2 ^ pos i ||| 2 ^ pos (label i)
  | 2 => 2 ^ pos i ||| 2 ^ pos (mid i)
  | _ => 2 ^ pos i ||| 2 ^ pos (mid i) ||| 2 ^ pos (label i)

def validChoice (i : ℕ) (u : Fin 4) : Prop :=
  match u.val with
  | 0 => True
  | 1 => 28 ≤ i
  | 2 => 179 ≤ i ∧ i < 181
  | _ => 179 ≤ i ∧ i < 181

def choices (i : ℕ) : List (Fin 4) :=
  if i < 28 then [0] else if i < 179 then [0, 1] else [0, 1, 2, 3]

def lineOK (a : V) (z : ℕ) : Bool := decide (signedOK a) && ((both a ||| z) == z)

def tcheck (i j k : ℕ) : Bool :=
  (choices i).all fun u => (choices j).all fun v => (choices k).all fun w =>
    lineOK (normal (bv i u) (bv j v) (bv k w))
      (token i u ||| token j v ||| token k w)

def later (i j : ℕ) : Bool := decide (label i < label j) && ((rb i &&& rb j) != 0)

def rootTest (i : ℕ) : Bool :=
  let a := (List.range 181).filter (later i)
  a.all fun j => a.all fun k => !(later j k) || tcheck i j k

lemma token_ok {i r : ℕ} {u : Fin 4} :
    (token i u).testBit (pos r) = true ↔ r ∈ bundle i u := by
  have inj : Function.Injective pos := by intro x y h; unfold pos at h; omega
  rcases u with ⟨u, hu⟩
  interval_cases u <;>
    dsimp only [token, bundle] <;>
    simp only [Nat.testBit_two_pow, Nat.testBit_or, inj.eq_iff,
      Bool.or_eq_true, decide_eq_true_eq, mem_insert, mem_singleton] <;>
    simp only [eq_comm, or_assoc]

lemma later_ok {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I)
    (hs : label i < label j) (hm : ¬ Disjoint (R i) (R j)) : later i j = true := by
  obtain ⟨x, hi', hj'⟩ := not_disjoint_iff.mp hm
  have he : (rb i &&& rb j).testBit x = true := by
    rw [Nat.testBit_and, Bool.and_eq_true, bit hi, bit hj]
    exact ⟨hi', hj'⟩
  have hn : rb i &&& rb j ≠ 0 := by intro h; simp [h] at he
  simp [later, hs, hn]

lemma choice_mem {i : ℕ} {u : Fin 4} (hu : validChoice i u) : u ∈ choices i := by
  unfold validChoice at hu
  unfold choices
  rcases u with ⟨u, hlt⟩
  interval_cases u <;> split_ifs at * <;> simp_all <;> omega

lemma nonsing (tested : ∀ {a : ℕ}, a < 181 → rootTest a = true)
    {i j k r : ℕ} {u v w : Fin 4} (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    (ij : label i < label j) (jk : label j < label k)
    (p : ¬ Disjoint (R i) (R j)) (q : ¬ Disjoint (R i) (R k)) (s : ¬ Disjoint (R j) (R k))
    (hu : validChoice i u) (hv : validChoice j v) (hw : validChoice k w)
    (hr : r ∈ I) (ho : r ∉ bundle i u ∪ bundle j v ∪ bundle k w) :
    vol (bv i u) (bv j v) (bv k w) (vec r) ≠ 0 := by
  have p1 := later_ok hi hj ij p
  have p2 := later_ok hi hk (ij.trans jk) q
  have p3 := later_ok hj hk jk s
  have h : tcheck i j k = true := by
    have ha := tested (mem_range.mp hi)
    unfold rootTest at ha
    have e := List.all_eq_true.mp (List.all_eq_true.mp ha j
      (List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp hj), p1⟩)) k
      (List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp hk), p2⟩)
    simpa [p3] using e
  have e := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h u (choice_mem hu)) v
    (choice_mem hv)) w (choice_mem hw)
  simp only [lineOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at e
  intro he
  have h0 := zero_bit hr e.1 he
  have t := congrArg (fun z : ℕ => z.testBit (pos r) = true) e.2
  simp only [Nat.testBit_or, Bool.or_eq_true, h0, token_ok, true_or] at t
  exact ho (by simpa only [mem_union] using (Iff.of_eq t).mp trivial)

end OA08Frame
