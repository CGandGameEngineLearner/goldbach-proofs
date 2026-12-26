import Mathlib

-- SPDX-License-Identifier: Apache-2.0
namespace A153330Goal3Proof

/-!
The shortcut segment, product identities, reciprocal sums and elementary bound
below are adapted from SatoriYoukai, collatz-step-differences-lean4,
UpstreamRelaxedReduction.lean and DownstreamCore.lean at
d7c92086b8aefc05f5081b6751742bbba2d97c74 (Apache 2.0).
https://github.com/SatoriYoukai/collatz-step-differences-lean4
This version uses a natural-number bound with an extra unit of slack at
the start, and derives it using the reciprocal sum above the first low hit.
-/
namespace Strata

def isOdd (n : ℕ) : Prop := n % 2 = 1

instance (n : ℕ) : Decidable (isOdd n) := inferInstanceAs (Decidable (n % 2 = 1))

def correction (n : ℕ) : ℚ := if isOdd n then 1 / (3 * n) else 0

def corrections (xs : List ℕ) : List ℚ := xs.map correction

def product (xs : List ℕ) : ℚ := ((corrections xs).map (fun t => 1 + t)).prod

def residue (n e u : ℕ) : ℚ := (2 : ℚ) ^ e / ((3 : ℚ) ^ u * n)

/-- Segment of the shortcut Collatz map `T(x) = (3x+1)/2` (odd) or `x/2` (even).
Inputs are recorded and strictly `> 1`. -/
inductive Segment : ℕ → ℕ → List ℕ → ℕ → ℕ → Prop where
  | nil (n : ℕ) : Segment n n [] 0 0
  | cons {x y z e u : ℕ} {xs : List ℕ}
      (hx : 1 < x) (step : 2 * y = if isOdd x then 3 * x + 1 else x)
      (rest : Segment y z xs e u) :
      Segment x z (x :: xs) (e + 1) (u + if isOdd x then 1 else 0)

theorem Segment.length_eq {n z xs e u} (s : Segment n z xs e u) : xs.length = e := by
  induction s with
  | nil => rfl
  | cons _ _ _ ih => simp [ih]

theorem Segment.endpoint_pos {n z xs e u} (s : Segment n z xs e u) (hn : 0 < n) : 0 < z := by
  induction s with
  | nil => exact hn
  | @cons x y z e u xs hx st rest ih =>
    have hy : 0 < y := by
      by_cases hodd : isOdd x
      · rw [ite_eq_left hodd] at st; omega
      · rw [ite_eq_right hodd] at st; omega
    exact ih hy

theorem Segment.start_pos {n xs e u} (s : Segment n 1 xs e u) : 0 < n := by
  cases s with
  | nil => decide
  | cons hx _ _ => omega

theorem Segment.cut {n z xs e u} (s : Segment n z xs e u) (c : ℕ) (hz : z ≤ c) :
    ∃ y hi lo eh uh el ul,
      y ≤ c ∧ xs = hi ++ lo ∧ (∀ j ∈ hi, c < j) ∧
        Segment n y hi eh uh ∧ Segment y z lo el ul := by
  induction s with
  | nil n => exact ⟨n, [], [], 0, 0, 0, 0, hz, rfl, by simp, .nil n, .nil n⟩
  | @cons x y z e u xs hx st rest ih =>
    by_cases h : x ≤ c
    · exact ⟨x, [], x :: xs, 0, 0, e + 1, _, h, rfl, by simp, .nil x, .cons hx st rest⟩
    · obtain ⟨w, hi, lo, eh, uh, el, ul, hw, hxs, hhi, h1, h2⟩ := ih hz
      refine ⟨w, x :: hi, lo, eh + 1, _, el, ul, hw, ?_, ?_, .cons hx st h1, h2⟩
      · simp [hxs]
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact Nat.lt_of_not_ge h
        · exact hhi j hj

theorem Segment.product_identity {n z xs e u} (s : Segment n z xs e u) :
    (2 : ℚ) ^ e * z = (3 : ℚ) ^ u * n * product xs := by
  induction s with
  | nil => simp [product, corrections]
  | @cons x y z e u xs hx st rest ih =>
    have hxq : (0 : ℚ) < x := by exact_mod_cast (show 0 < x by omega)
    have product_cons : product (x :: xs) = (1 + correction x) * product xs := rfl
    rw [product_cons, pow_succ]
    by_cases h : isOdd x
    · rw [ite_eq_left h] at st
      have hs : (2 : ℚ) * y = 3 * x + 1 := by exact_mod_cast st
      simp only [ite_eq_left h, correction, pow_succ]
      calc
        (2 : ℚ) ^ e * 2 * z = 2 * ((2 : ℚ) ^ e * z) := by ring
        _ = 2 * ((3 : ℚ) ^ u * y * product xs) := by rw [ih]
        _ = (3 : ℚ) ^ u * (2 * y) * product xs := by ring
        _ = (3 : ℚ) ^ u * 3 * x * ((1 + 1 / (3 * x)) * product xs) := by
          rw [hs]
          field_simp [ne_of_gt hxq]
    · rw [ite_eq_right h] at st
      have hs : (2 : ℚ) * y = x := by exact_mod_cast st
      simp only [ite_eq_right h, correction, add_zero, one_mul]
      calc
        (2 : ℚ) ^ e * 2 * z = 2 * ((2 : ℚ) ^ e * z) := by ring
        _ = 2 * ((3 : ℚ) ^ u * y * product xs) := by rw [ih]
        _ = (3 : ℚ) ^ u * (2 * y) * product xs := by ring
        _ = (3 : ℚ) ^ u * x * product xs := by rw [hs]

theorem Segment.residue_eq_product {n xs e u} (s : Segment n 1 xs e u) (hn : 0 < n) :
    residue n e u = product xs := by
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  apply (div_eq_iff (by positivity : (3 : ℚ) ^ u * n ≠ 0)).2
  simpa only [Nat.cast_one, mul_one, mul_comm (product xs)] using s.product_identity

theorem Segment.unique_inputs {n z xs ys e u f v}
    (s : Segment n z xs e u) (t : Segment n z ys f v) (hz : z = 1) : xs = ys := by
  induction s generalizing ys f v with
  | nil =>
    cases t with
    | nil => rfl
    | cons hx _ _ => omega
  | @cons x y z e u xs hx step rest ih =>
    cases t with
    | nil => omega
    | @cons _ y' _ f v ys _ step' tail =>
      have he : y = y' := by omega
      subst y'
      rw [ih tail hz]

private theorem Segment.suffix_at_input {n z xs e u}
    (s : Segment n z xs e u) {a : ℕ} (ha : a ∈ xs) :
    ∃ ys f v, Segment a z ys f v ∧ ys.length ≤ xs.length := by
  induction s with
  | nil => simp at ha
  | @cons x y z e u xs hx step rest ih =>
    rcases List.mem_cons.mp ha with heq | hm
    · subst a
      exact ⟨x :: xs, e + 1, _, .cons hx step rest, le_rfl⟩
    · obtain ⟨ys, f, v, ts, hl⟩ := ih hm
      exact ⟨ys, f, v, ts, hl.trans (by simp)⟩

theorem Segment.input_nodup {n z xs e u} (s : Segment n z xs e u) (hz : z = 1) : xs.Nodup := by
  induction s with
  | nil => simp
  | @cons x y z e u xs hx step rest ih =>
    rw [List.nodup_cons]
    refine ⟨?_, ih hz⟩
    intro hm
    obtain ⟨ys, f, v, ts, hl⟩ := rest.suffix_at_input hm
    have eq := (Segment.cons hx step rest).unique_inputs ts hz
    rw [← eq, List.length_cons] at hl
    omega

theorem product_append (a b : List ℕ) : product (a ++ b) = product a * product b := by
  simp [product, corrections, List.map_append, List.prod_append]

def expTaylor10 (B : ℚ) : ℚ :=
  (∑ m ∈ Finset.range 10, B ^ m / (m.factorial : ℚ)) +
    B ^ 10 * 11 / ((Nat.factorial 10 : ℚ) * 10)

private theorem corr_nonneg (n : ℕ) : 0 ≤ correction n := by
  unfold correction
  split <;> positivity

theorem corrections_nonneg (xs : List ℕ) : ∀ r ∈ corrections xs, 0 ≤ r := by
  intro r hr
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hr
  exact corr_nonneg k

private theorem list_prod_one_add_le_exp (ls : List ℚ) (hnn : ∀ x ∈ ls, 0 ≤ x) :
    (((ls.map (fun x => 1 + x)).prod : ℚ) : ℝ) ≤ Real.exp ((ls.sum : ℚ) : ℝ) := by
  induction ls with
  | nil => simp
  | cons x xs ih =>
    have hx : 0 ≤ x := hnn x (by simp)
    have hxs : ∀ y ∈ xs, 0 ≤ y := fun y hy => hnn y (by simp [hy])
    have hih := ih hxs
    have hP0 : 0 ≤ ((xs.map (fun y => 1 + y)).prod : ℚ) := by
      have aux : ∀ l : List ℚ, (∀ y ∈ l, 0 ≤ y) → 0 ≤ (l.map (fun y => 1 + y)).prod := by
        intro l hl
        induction l with
        | nil => simp
        | cons a as iha =>
          simp only [List.map_cons, List.prod_cons]
          exact mul_nonneg (by linarith [hl a (by simp)]) (iha (fun b hb => hl b (by simp [hb])))
      exact aux xs hxs
    have hP0r : (0 : ℝ) ≤ (((xs.map (fun y => 1 + y)).prod : ℚ) : ℝ) := by exact_mod_cast hP0
    have h1x : (1 + (x : ℝ)) ≤ Real.exp (x : ℝ) := by
      linarith [Real.add_one_le_exp (x : ℝ)]
    have h1x0 : (0 : ℝ) ≤ 1 + (x : ℝ) := by
      have hxr : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
      linarith
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Rat.cast_mul, Rat.cast_add,
      Rat.cast_one]
    rw [Real.exp_add]
    exact mul_le_mul h1x hih hP0r (Real.exp_nonneg _)

/-- Pure rational upper bound `product xs ≤ expTaylor10 B` when `(corrections xs).sum ≤ B ≤ 1`. -/
theorem product_le_expTaylor10 (xs : List ℕ) {B : ℚ}
    (hB0 : 0 ≤ B) (hB1 : B ≤ 1) (hsum : (corrections xs).sum ≤ B) :
    product xs ≤ expTaylor10 B := by
  have h1 : ((product xs : ℚ) : ℝ) ≤ Real.exp (((corrections xs).sum : ℚ) : ℝ) := by
    unfold product
    exact list_prod_one_add_le_exp (corrections xs) (corrections_nonneg xs)
  have h2 : Real.exp (((corrections xs).sum : ℚ) : ℝ) ≤ Real.exp (B : ℝ) := by
    apply Real.exp_le_exp.mpr
    exact_mod_cast hsum
  have h3 : Real.exp (B : ℝ) ≤ (expTaylor10 B : ℝ) := by
    have hb := Real.exp_bound' (x := (B : ℝ)) (by exact_mod_cast hB0) (by exact_mod_cast hB1)
      (n := 10) (by decide)
    unfold expTaylor10
    push_cast
    convert hb using 1
    norm_num
  exact_mod_cast (h1.trans (h2.trans h3))


def shortcutStep (x : ℕ) : ℕ :=
  if x % 2 = 1 then (3 * x + 1) / 2 else x / 2

def shortcutOrbit (x : ℕ) (k : ℕ) : ℕ :=
  shortcutStep^[k] x

@[simp] theorem shortcutOrbit_zero (x : ℕ) : shortcutOrbit x 0 = x := rfl

theorem shortcutOrbit_succ (x k : ℕ) :
    shortcutOrbit x (k + 1) = shortcutOrbit (shortcutStep x) k := by
  simp [shortcutOrbit, Function.iterate_succ_apply]

theorem shortcutOrbit_succ' (x k : ℕ) :
    shortcutOrbit x (k + 1) = shortcutStep (shortcutOrbit x k) := by
  simp [shortcutOrbit, Function.iterate_succ_apply']

theorem shortcutOrbit_add (x a b : ℕ) :
    shortcutOrbit x (a + b) = shortcutOrbit (shortcutOrbit x a) b := by
  unfold shortcutOrbit
  rw [add_comm, Function.iterate_add_apply]

theorem shortcutStep_not_three_of_not_three {x : ℕ} (h : x % 3 ≠ 0) :
    shortcutStep x % 3 ≠ 0 := by
  unfold shortcutStep
  split_ifs with hodd <;> omega

theorem shortcutStep_not_three_of_odd {x : ℕ} (hodd : x % 2 = 1) :
    shortcutStep x % 3 ≠ 0 := by
  unfold shortcutStep
  rw [ite_eq_left hodd]
  omega

theorem step_eq_shortcutStep {x y : ℕ} (st : 2 * y = if isOdd x then 3 * x + 1 else x) :
    y = shortcutStep x := by
  unfold isOdd at st
  unfold shortcutStep
  by_cases h : x % 2 = 1 <;> simp only [h, ite_true, ite_false] at st ⊢ <;> omega

theorem segment_end_eq_orbit {n y xs e u} (s : Segment n y xs e u) :
    shortcutOrbit n e = y := by
  induction s with
  | nil n => rfl
  | @cons x y z e u xs hx st rest ih =>
    have hy := step_eq_shortcutStep st
    rw [shortcutOrbit_succ, ← hy]
    exact ih

theorem segment_orbit_mem {n y xs e u} (s : Segment n y xs e u) {i : ℕ} (hi : i < e) :
    shortcutOrbit n i ∈ xs := by
  induction s generalizing i with
  | nil n => omega
  | @cons x y z e u xs hx st rest ih =>
    cases i with
    | zero => simp
    | succ i =>
      have hy := step_eq_shortcutStep st
      rw [shortcutOrbit_succ, ← hy]
      exact List.mem_cons_of_mem x (ih (by omega))

theorem segment_orbit_inj {n y xs e u} (s : Segment n y xs e u) (hnd : xs.Nodup)
    {i j : ℕ} (hi : i < e) (hj : j < e) (heq : shortcutOrbit n i = shortcutOrbit n j) :
    i = j := by
  induction s generalizing i j with
  | nil n => omega
  | @cons x y z e u xs hx st rest ih =>
    have hy := step_eq_shortcutStep st
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        rw [shortcutOrbit_zero, shortcutOrbit_succ, ← hy] at heq
        have hmem := segment_orbit_mem rest (i := j) (by omega)
        rw [← heq] at hmem
        exact absurd hmem hnd.1
    | succ i =>
      cases j with
      | zero =>
        rw [shortcutOrbit_zero, shortcutOrbit_succ, ← hy] at heq
        have hmem := segment_orbit_mem rest (i := i) (by omega)
        rw [heq] at hmem
        exact absurd hmem hnd.1
      | succ j =>
        rw [shortcutOrbit_succ, shortcutOrbit_succ, ← hy] at heq
        exact congrArg Nat.succ (ih hnd.2 (by omega) (by omega) heq)

theorem segment_all_not_three_of_start {n y xs e u} (s : Segment n y xs e u) (h3 : n % 3 ≠ 0) :
    ∀ j ∈ xs, j % 3 ≠ 0 := by
  induction s with
  | nil => simp
  | @cons x y z e u xs hx st rest ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact h3
    · have hy := step_eq_shortcutStep st
      exact ih (hy ▸ shortcutStep_not_three_of_not_three h3) j hj

def oddRecipTerm (x : ℕ) : ℚ :=
  if x % 2 = 1 then (1 : ℚ) / x else 0

def oddRecipPrefix (x : ℕ) (k : ℕ) : ℚ :=
  ∑ i ∈ Finset.range k, oddRecipTerm (shortcutOrbit x i)

theorem oddRecipPrefix_zero (x : ℕ) : oddRecipPrefix x 0 = 0 := by
  simp [oddRecipPrefix]

theorem oddRecipPrefix_succ (x k : ℕ) :
    oddRecipPrefix x (k + 1) = oddRecipPrefix x k + oddRecipTerm (shortcutOrbit x k) := by
  simp [oddRecipPrefix, Finset.sum_range_succ]

theorem oddRecipPrefix_shift (x k : ℕ) :
    oddRecipPrefix x (k + 1) = oddRecipTerm x + oddRecipPrefix (shortcutStep x) k := by
  unfold oddRecipPrefix
  rw [Finset.sum_range_succ']
  simp [shortcutOrbit_succ, add_comm]

theorem oddRecipPrefix_add (x a b : ℕ) :
    oddRecipPrefix x (a + b) = oddRecipPrefix x a + oddRecipPrefix (shortcutOrbit x a) b := by
  induction b with
  | zero => simp [oddRecipPrefix_zero]
  | succ b ih =>
    rw [← Nat.add_assoc, oddRecipPrefix_succ, ih, oddRecipPrefix_succ, shortcutOrbit_add]
    ring

theorem segment_three_mul_corrections_sum {n y xs e u} (s : Segment n y xs e u) :
    3 * (corrections xs).sum = oddRecipPrefix n e := by
  induction s with
  | nil n => simp [corrections, oddRecipPrefix]
  | @cons x y z e u xs hx st rest ih =>
    have hy := step_eq_shortcutStep st
    have hcons : (corrections (x :: xs)).sum = correction x + (corrections xs).sum := by
      simp [corrections]
    rw [hcons, mul_add, ih, oddRecipPrefix_shift, ← hy]
    congr 1
    unfold correction oddRecipTerm
    by_cases h : x % 2 = 1
    · rw [ite_eq_left (show isOdd x from h), ite_eq_left h]
      have hxq : (x : ℚ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
      field_simp [hxq]
    · rw [ite_eq_right (show ¬ isOdd x from h), ite_eq_right h]; ring

/-- Split a high segment at its first odd element: at most `1/65536` from that single odd element,
plus a clean tail segment whose elements all satisfy `65536 < j ∧ j % 3 ≠ 0`. -/
theorem first_odd_three_free_split {n y xs e u} (s : Segment n y xs e u)
    (hnd : xs.Nodup) (hhi : ∀ j ∈ xs, 65536 < j) :
    (corrections xs).sum = 0 ∨
      ∃ a xs' e' u', Segment a y xs' e' u' ∧ xs'.Nodup ∧
        (∀ j ∈ xs', 65536 < j ∧ j % 3 ≠ 0) ∧
        3 * (corrections xs).sum ≤ (1 : ℚ) / 65536 + oddRecipPrefix a e' := by
  induction s with
  | nil n => left; simp [corrections]
  | @cons x y z e u xs hx st rest ih =>
    have hy := step_eq_shortcutStep st
    rw [List.nodup_cons] at hnd
    have hxhi : 65536 < x := hhi x (by simp)
    have hresthi : ∀ j ∈ xs, 65536 < j := fun j hj => hhi j (by simp [hj])
    by_cases hodd : x % 2 = 1
    · right
      refine ⟨y, xs, e, u, rest, hnd.2, ?_, ?_⟩
      · have hy3 : y % 3 ≠ 0 := hy ▸ shortcutStep_not_three_of_odd hodd
        intro j hj
        exact ⟨hresthi j hj, segment_all_not_three_of_start rest hy3 j hj⟩
      · rw [segment_three_mul_corrections_sum (Segment.cons hx st rest), oddRecipPrefix_shift, ← hy]
        have hterm : oddRecipTerm x ≤ (1 : ℚ) / 65536 := by
          unfold oddRecipTerm
          rw [ite_eq_left hodd]
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hxhi.le)
        linarith
    · rcases ih hnd.2 hresthi with h0 | ⟨a, xs', e', u', sr, hndr, hhir, hle⟩
      · left
        have hcons : (corrections (x :: xs)).sum = correction x + (corrections xs).sum := by
          simp [corrections]
        have hcx : correction x = 0 := by unfold correction; rw [ite_eq_right (show ¬ isOdd x from hodd)]
        rw [hcons, hcx, zero_add]
        exact h0
      · right
        refine ⟨a, xs', e', u', sr, hndr, hhir, ?_⟩
        have hcons : (corrections (x :: xs)).sum = correction x + (corrections xs).sum := by
          simp [corrections]
        have hcx : correction x = 0 := by unfold correction; rw [ite_eq_right (show ¬ isOdd x from hodd)]
        rw [hcons, hcx, zero_add]
        exact hle

def Wide : Prop :=
  ∀ {n xs e u}, Segment n 1 xs e u → 17 ≤ n → 3 * 2^e < 4 * 3^u * (n - 1)

def Low : Prop :=
  ∀ {n xs e u}, Segment n 1 xs e u → n ≤ 65536 →
    residue n e u ≤ (2 ^ 61 : ℚ) / (3 ^ 32 * 993)

theorem Segment.affine_lower {n z xs e u} (s : Segment n z xs e u) :
    3^u * n ≤ 2^e * z := by
  induction s with
  | nil => simp
  | @cons x y z e u xs hx hs rest ih =>
    have h := Nat.mul_le_mul_left 2 ih
    rw [pow_succ]
    have hd : 3 ^ (if isOdd x then 1 else 0) * x ≤ 2 * y := by
      rw [hs]
      split <;> simp
    rw [pow_add, mul_assoc]
    exact (Nat.mul_le_mul_left _ hd).trans (by convert h using 1 <;> ring)

theorem residue_lt_of_high_bound (low : Low) {B M : ℚ} (hB0 : 0 ≤ B) (hB1 : B ≤ 1)
    (hnum : expTaylor10 B * ((2 ^ 61 : ℚ) / (3 ^ 32 * 993)) < M)
    (high : ∀ {n y xs e u}, Segment n y xs e u → y ≤ 65536 → xs.Nodup →
      (∀ j ∈ xs, 65536 < j) → (corrections xs).sum ≤ B)
    {n xs e u} (s : Segment n 1 xs e u) : residue n e u < M := by
  have hnpos : 0 < n := s.start_pos
  obtain ⟨y, hi, lo, eh, uh, el, ul, hy, hxs, hhi, front, back⟩ := s.cut 65536 (by decide)
  have hnodup : hi.Nodup := (List.nodup_append.mp (hxs ▸ s.input_nodup rfl)).1
  have hsum := high front hy hnodup hhi
  have hprod : product hi ≤ expTaylor10 B := product_le_expTaylor10 hi hB0 hB1 hsum
  have hlow : residue y el ul ≤ (2 ^ 61 : ℚ) / (3 ^ 32 * 993) :=
    low back hy
  have hypos : 0 < y := front.endpoint_pos hnpos
  have hL0 : 0 ≤ residue y el ul := by unfold residue; positivity
  have hB_exp0 : 0 ≤ expTaylor10 B := by
    have h0 : 0 ≤ product hi := by
      have aux : ∀ l : List ℚ, (∀ t ∈ l, 0 ≤ t) → 0 ≤ (l.map (fun t => 1 + t)).prod := by
        intro l hl
        induction l with
        | nil => simp
        | cons a as iha =>
          simp only [List.map_cons, List.prod_cons]
          exact mul_nonneg (by linarith [hl a (by simp)]) (iha (fun b hb => hl b (by simp [hb])))
      exact aux (corrections hi) (corrections_nonneg hi)
    exact h0.trans hprod
  have hres : residue n e u = product hi * residue y el ul := by
    calc residue n e u = product xs := s.residue_eq_product hnpos
      _ = product (hi ++ lo) := by rw [hxs]
      _ = product hi * product lo := product_append _ _
      _ = product hi * residue y el ul := by rw [back.residue_eq_product hypos]
  rw [hres]
  calc product hi * residue y el ul
      ≤ expTaylor10 B * ((2 ^ 61 : ℚ) / (3 ^ 32 * 993)) := mul_le_mul hprod hlow hL0 hB_exp0
    _ < M := hnum

/-- The needed reciprocal bound concerns only the part strictly above
65536 on a finite path without repetitions, after the first odd input. -/
def High : Prop :=
  ∀ {n y xs e u}, Segment n y xs e u → y ≤ 65536 → xs.Nodup →
    (∀ j ∈ xs, 65536 < j ∧ j % 3 ≠ 0) → oddRecipPrefix n e ≤ 186 / 1000

theorem high_to_wide (low : Low) (high : High) : Wide := by
  intro n xs e u seg hn
  have hp : (0 : ℚ) < n := by exact_mod_cast seg.start_pos
  suffices h : 3 * residue n e u * n < 4 * ((n : ℚ) - 1) by
    unfold residue at h
    have hq : 3 * (2:ℚ)^e < 4 * 3^u * (n - (1:ℚ)) := by
      field_simp at h
      linarith
    exact_mod_cast (show 3 * (2:ℚ)^e < 4 * 3^u * ((↑(n - 1) : ℚ)) by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      exact hq)
  by_cases hn' : n ≤ 65536
  · have h := mul_le_mul_of_nonneg_right (low seg hn') hp.le
    have hm : (17 : ℚ) ≤ n := by exact_mod_cast hn
    linarith
  have rh : residue n e u < (4 * 65536 : ℚ) / (3 * 65537) := by
    apply residue_lt_of_high_bound low (B := (1 / 65536 + 186 / 1000) / 3)
      (by norm_num) (by norm_num) _ _ seg
    · decide +kernel
    · intro x y ys f v s hy nd hh
      rcases first_odd_three_free_split s nd hh with he | ⟨a, zs, g, w, s', nd', hh', hb⟩
      · rw [he]
        norm_num
      · linarith [high s' hy nd' hh']
  have hm : (65537 : ℚ) ≤ n := by exact_mod_cast (by omega : 65537 ≤ n)
  linarith [mul_lt_mul_of_pos_right rh hp]

end Strata

end A153330Goal3Proof

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      “License” shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      “Licensor” shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      “Legal Entity” shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      “control” means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent ( 50 % ) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      “You” (or “Your”) shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      “Source” form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      “Object” form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      “Work” shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      “Derivative Works” shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, ANNOTATIONS, ELABORATIONS, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      “Contribution” shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, “submitted”
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as “Not a Contribution.”

      “Contributor” shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, IMPORT, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a “NOTICE” text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an “AS IS” BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS
-/
