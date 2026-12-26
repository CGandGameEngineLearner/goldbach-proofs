import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Dyadic

/-
Quantitative two-sided error estimates and balance for products and disjoint sums.
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2
under Apache-2.0, OAI/NumberTheory/HeckeWeil/Flats/{Near,Balance}.lean.
-/

noncomputable section
namespace Conjectures.Bsd.PatchUpperFaithfulV3.V3
open scoped Classical

/-- Integer coefficient of bounded bit length. -/
structure Coeff (n : ℕ) (x : ℚ) : Prop where
  whole : ∃ d : ℤ, x = d
  bound : |x| ≤ 2 ^ n

variable {ι : Type*} {m n : ℕ} {x y : ℚ}

lemma pow2_zmono {a b : ℤ} (h : a ≤ b) : (2 : ℚ) ^ a ≤ (2 : ℚ) ^ b :=
  zpow_right_mono₀ (by norm_num) h

lemma abs_sum_bits_int [Fintype ι] {a b : ℤ} {f : ι → ℚ} (h : ∀ i, |f i| ≤ 2 ^ a)
    (le : (Nat.clog 2 (Nat.card ι) : ℤ) + a ≤ b) : |∑ i, f i| ≤ 2 ^ b := by
  have hc : (Nat.card ι : ℚ) ≤ (2 : ℚ) ^ (Nat.clog 2 (Nat.card ι)) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (Nat.card ι)
  apply (Finset.abs_sum_le_sum_abs ..).trans
  refine (Finset.sum_le_sum (fun i _ => h i)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  apply (mul_le_mul_of_nonneg_right hc (by positivity)).trans
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
  exact pow2_zmono le

theorem abs_sum_bits [Fintype ι] {f : ι → ℚ} (h : ∀ i, |f i| ≤ 2 ^ m)
    (hn : Nat.clog 2 (Nat.card ι) + m ≤ n) :
    |∑ i, f i| ≤ 2 ^ n := by
  simp only [← zpow_natCast] at *
  exact abs_sum_bits_int h (by omega)

namespace Coeff

theorem mono (h : Coeff m x) (hm : m ≤ n) : Coeff n x :=
  ⟨h.whole, h.bound.trans (by gcongr; norm_num)⟩

theorem zero : Coeff n 0 :=
  ⟨⟨0, by simp⟩, by simp⟩

theorem one : Coeff n 1 :=
  ⟨⟨1, by simp⟩, by rw [abs_one]; exact one_le_pow₀ (by norm_num)⟩

theorem neg (h : Coeff n x) : Coeff n (-x) := by
  obtain ⟨d, rfl⟩ := h.whole
  exact ⟨⟨-d, by simp⟩, by simpa using h.bound⟩

theorem sign (s : SignType) : Coeff 0 (s : ℚ) := by
  have h : Coeff 0 (-1) := one.neg
  rcases s.trichotomy with e | e | e <;> simp [e, zero, one, h]

theorem mul (h : Coeff m x) (g : Coeff n y) : Coeff (m + n) (x * y) := by
  constructor
  · obtain ⟨d, rfl⟩ := h.whole
    obtain ⟨e, rfl⟩ := g.whole
    exact ⟨d * e, by simp⟩
  · rw [abs_mul, pow_add]; gcongr
    · exact h.bound
    · exact g.bound

theorem prod [Fintype ι] {f : ι → ℚ} {b : ι → ℕ} (h : ∀ i, Coeff (b i) (f i)) :
    Coeff (∑ i, b i) (∏ i, f i) := by
  classical
  induction Finset.univ (α := ι) using Finset.induction_on with
  | empty => simp [one]
  | @insert _ _ hi ih => simp only [Finset.prod_insert hi, Finset.sum_insert hi]; exact (h _).mul ih

theorem prod_zero [Fintype ι] {f : ι → ℚ} (h : ∀ i, Coeff 0 (f i)) :
    Coeff 0 (∏ i, f i) := by
  simpa using prod (b := fun _ => 0) h

theorem sum [Fintype ι] {f : ι → ℚ} (h : ∀ i, Coeff m (f i))
    (hn : Nat.clog 2 (Nat.card ι) + m ≤ n) :
    Coeff n (∑ i, f i) := by
  constructor
  · choose d e using fun i => (h i).whole
    exact ⟨∑ i, d i, by simp [e]⟩
  · exact abs_sum_bits (fun i => (h i).bound) hn

end Coeff

namespace NearV3

theorem small (h : |x - y| ≤ (2 : ℚ) ^ (-(n : ℤ))) : NearV3 n x y :=
  ⟨0, by simpa using h⟩

theorem divisible (h : ∃ d : ℤ, x - y = 2 ^ n * d) : NearV3 n x y :=
  ⟨h.choose, by rw [sub_eq_zero.mpr h.choose_spec, abs_zero]; positivity⟩

theorem refl (x : ℚ) : NearV3 n x x :=
  small (by rw [sub_self, abs_zero]; positivity)

theorem symm (h : NearV3 n x y) : NearV3 n y x := by
  obtain ⟨d, hd⟩ := h
  use -d
  rw [Int.cast_neg, show y - x - 2 ^ n * -(d : ℚ) = -(x - y - 2 ^ n * d) by ring, abs_neg]
  exact hd

theorem add_right (h : NearV3 n x y) (z : ℚ) : NearV3 n (x + z) (y + z) := by
  unfold NearV3
  rw [add_sub_add_right_eq_sub]
  exact h

theorem add_left (h : NearV3 n x y) (z : ℚ) : NearV3 n (z + x) (z + y) := by
  rw [add_comm z x, add_comm z y]
  exact h.add_right _

private theorem factor (d : ℤ) {e : ℤ} (h : n ≤ e) :
    ∃ d' : ℤ, (2 : ℚ) ^ e * d = 2 ^ n * d' := by
  use 2 ^ (e - n).toNat * d
  push_cast
  rw [← mul_assoc, ← pow_add, ← zpow_natCast, show ((n + (e - n).toNat : ℕ) : ℤ) = e by omega]

theorem cert (d : ℤ) {e : ℤ} (h : n ≤ e)
    (lo : |x - y - (2 : ℚ) ^ e * d| ≤ (2 : ℚ) ^ (-(n : ℤ))) :
    NearV3 n x y := by
  obtain ⟨d', h⟩ := factor d h
  exact ⟨d', by rwa [← h]⟩

theorem mono (h : NearV3 m x y) (le : n ≤ m) : NearV3 n x y := by
  obtain ⟨d, hd⟩ := h
  refine cert d (Int.ofNat_le.mpr le) ?_
  rw [zpow_natCast]; exact hd.trans (pow2_zmono (by omega))

theorem mul_coeff {a : ℚ} {k : ℕ} (h : NearV3 m x y) (c : Coeff k a)
    (le : n + k ≤ m) : NearV3 n (a * x) (a * y) := by
  obtain ⟨b, rfl⟩ := c.whole
  obtain ⟨d, hd⟩ := h
  refine cert (b * d) (e := m) (by omega) ?_
  rw [zpow_natCast, Int.cast_mul, mul_left_comm (2 ^ m : ℚ) (b : ℚ), ← mul_sub, ← mul_sub, abs_mul]
  refine (mul_le_mul c.bound hd (by positivity) (by positivity)).trans ?_
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
  exact pow2_zmono (by omega)

theorem shift (h : NearV3 m x y) (i : ℤ) (le : n + i.natAbs ≤ m) :
    NearV3 n (2 ^ i * x) (2 ^ i * y) := by
  obtain ⟨d, hd⟩ := h
  refine cert d (e := i + m) (by omega) ?_
  rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast, mul_assoc, ← mul_sub, ← mul_sub, abs_mul,
    abs_of_pos (by positivity : (0 : ℚ) < 2 ^ i)]
  apply (mul_le_mul_of_nonneg_left hd (by positivity)).trans
  rw [← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
  exact pow2_zmono (by omega)

theorem sum [Fintype ι] {f g : ι → ℚ} (h : ∀ i, NearV3 m (f i) (g i))
    (le : n + Nat.clog 2 (Nat.card ι) ≤ m) :
    NearV3 n (∑ i, f i) (∑ i, g i) := by
  choose d hd using h
  refine cert (∑ i, d i) (e := m) (by omega) ?_
  rw [zpow_natCast, Int.cast_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact abs_sum_bits_int hd (by omega)

theorem trans {z : ℚ} {r : ℕ} (h : NearV3 m x y) (g : NearV3 n y z)
    (le : r < min m n) : NearV3 r x z := by
  let f : Bool → ℚ := fun | true => x | false => y
  let p : Bool → ℚ := fun | true => y | false => z
  have hs : NearV3 r (∑ b, f b) (∑ b, p b) :=
    sum (m := min m n) (fun | true => h.mono (by omega) | false => g.mono (by omega)) (by
      have h : Nat.clog 2 (Nat.card Bool) ≤ 1 :=
        (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by simp)
      omega)
  simpa [f, p] using hs.add_right (-y)

/-- Dropping terms with large absolute exponent. -/
theorem far (i : ℤ) (c : Coeff m x) (le : n + m ≤ i.natAbs) :
    NearV3 n (2 ^ i * x) 0 := by
  by_cases hi : i < 0
  · apply small
    rw [sub_zero, abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ i)]
    apply (mul_le_mul_of_nonneg_left c.bound (by positivity)).trans
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
    exact pow2_zmono (by omega)
  · obtain ⟨d, rfl⟩ := c.whole
    exact divisible (by rw [sub_zero]; exact factor _ (by omega))

end NearV3

namespace EntV3

variable {e d : ℤ} {x y : ℚ}

theorem zero : EntV3 e 0 := ⟨0, by simp⟩
theorem one : EntV3 0 1 := ⟨1, by simp⟩
theorem whole {x : ℚ} (h : ∃ d : ℤ, x = d) : EntV3 0 x := by simpa [EntV3]
theorem int (d : ℤ) : EntV3 0 d := whole ⟨_, rfl⟩
theorem power : EntV3 e (2 ^ e) := ⟨1, by simp⟩

theorem mul (h : EntV3 e x) (j : EntV3 d y) : EntV3 (e + d) (x * y) := by
  obtain ⟨i, rfl⟩ := h; obtain ⟨j, rfl⟩ := j
  exact ⟨i * j, by push_cast; rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]; ring⟩

theorem mono (h : EntV3 e x) (le : d ≤ e) : EntV3 d x := by
  obtain ⟨i, rfl⟩ := h
  use 2 ^ (e - d).toNat * i
  push_cast
  rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0),
    show d + (e - d).toNat = e by omega]

theorem sum {ι : Type*} [Fintype ι] {f : ι → ℚ} (h : ∀ i, EntV3 e (f i)) :
    EntV3 e (∑ i, f i) := by
  choose d hd using h
  exact ⟨∑ i, d i, by simp [hd, Finset.mul_sum]⟩

end EntV3

namespace BalanceV3

open scoped Classical
variable {L H m n z : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
  {lo hi : ι → ℕ} {lo' hi' : κ → ℕ} {f : ι → ℚ} {g : κ → ℚ}

theorem mono (h : BalanceV3 L H m lo hi f) (le : m ≤ n) :
    BalanceV3 L H n lo hi f where
  low t c r := (h.low t c r).trans (pow2_zmono (by omega))
  high t c r := (h.high t c r).mono (by gcongr)

/-- Invariance under regrouping terms by counters. -/
theorem transfer (h : BalanceV3 L H m lo hi f)
    (eq : ∀ t : ℕ → ℕ → ℚ,
      ∑ j, g j * t (lo' j) (hi' j) = ∑ i, f i * t (lo i) (hi i)) :
    BalanceV3 L H m lo' hi' g where
  low t c r := by rw [eq (fun l _ => t l)]; exact h.low t c r
  high t c r := by rw [eq]; exact h.high t c r

theorem zero : BalanceV3 L H m lo hi (fun _ => 0) where
  low _ _ _ := by
    simp only [zero_mul, Finset.sum_const_zero, abs_zero]
    positivity
  high _ _ _ := by simp [EntV3.zero]

/-- For high lo, appeal to absolute value bound. Then among the rest
consider high hi, using the divisibility bound. -/
theorem cut (h : BalanceV3 L H m lo hi f) (b : ℕ)
    (le : z + m ≤ L * (b + 1)) (div : z + L * m ≤ H * (b + 1)) :
    NearV3 z (∑ i, f i) (∑ i, if lo i ≤ b ∧ hi i ≤ b then f i else 0) := by
  let s (l) : ℚ := if l ≤ b then 0 else 1
  let d (l u) : ℚ := if l ≤ b ∧ b < u then 1 else 0
  have low := h.low s (-↑(z + m)) (by
    intro l
    unfold s
    split
    · rw [abs_zero]; positivity
    · have : z + m ≤ L * l := le.trans (Nat.mul_le_mul_left _ (by omega))
      rw [abs_one, ← zpow_zero (2 : ℚ)]; exact pow2_zmono (by omega))
  have high := h.high d (↑(z + L * m)) (by
    intro l u
    unfold d
    split
    · have : z + L * m ≤ H * u := div.trans (Nat.mul_le_mul_left _ (by omega))
      exact EntV3.one.mono (by omega)
    · exact EntV3.zero)
  rw [show -↑(z + m) + (m : ℤ) = -z by omega] at low
  rw [show (↑(z + L * m) : ℤ) - ↑(L * m) = z by omega] at high
  obtain ⟨i, hi'⟩ := high
  rw [zpow_natCast] at hi'
  use i
  rw [← hi', ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  convert low using 2
  apply Finset.sum_congr rfl
  intro j _
  by_cases hl : lo j ≤ b <;> by_cases hu : hi j ≤ b <;>
    simp [s, d, hl, hu, ← not_le (a := hi j), -not_le]

/-- Independent product: tests on total counters can be applied
first in one argument and then in the other. -/
theorem pair (hf : BalanceV3 L H m lo hi f) (hg : BalanceV3 L H n lo' hi' g) :
    BalanceV3 L H (m + n) (fun p : ι × κ => lo p.1 + lo' p.2)
      (fun p => hi p.1 + hi' p.2) (fun p => f p.1 * g p.2) := by
  constructor
  · intro t c ht
    let t' l := ∑ j, g j * t (l + lo' j)
    have hu l : |t' l| ≤ 2 ^ (c + n + ↑(L * l)) := by
      rw [add_right_comm]
      apply hg.low (fun b => t (l + b))
      intro b; simpa only [Nat.mul_add, Nat.cast_add, add_assoc] using ht (l + b)
    rw [Fintype.sum_prod_type]
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [show c + ↑(m + n) = c + n + m by omega]
    exact hf.low t' _ hu
  · intro t c ht
    let t' l u := ∑ j, g j * t (l + lo' j) (u + hi' j)
    have hu l u : EntV3 (c - ↑(L * n) - ↑(H * u)) (t' l u) := by
      rw [sub_right_comm]
      apply hg.high (fun a b => t (l + a) (u + b))
      intro a b; simpa only [Nat.mul_add, Nat.cast_add, sub_add_eq_sub_sub] using ht (l + a) (u + b)
    rw [Fintype.sum_prod_type]
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [show c - ↑(L * (m + n)) = c - ↑(L * n) - ↑(L * m) by rw [Nat.mul_add]; omega]
    exact hf.high t' _ hu

theorem unit [Unique ι] {x : ℚ} (b : |x| ≤ 2 ^ m) (e : EntV3 (-↑(L * m)) x) :
    BalanceV3 L H m (fun _ : ι => 0) (fun _ => 0) (fun _ => x) := by
  constructor
  · intro t c ht
    rw [Fintype.sum_unique, abs_mul]
    have t0 : |t 0| ≤ 2 ^ c := by simpa using ht 0
    rw [add_comm, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast]
    exact mul_le_mul b t0 (by positivity) (by positivity)
  · intro t c ht
    rw [Fintype.sum_unique]
    have t0 : EntV3 c (t 0 0) := by simpa using ht 0 0
    exact (e.mul t0).mono (by omega)

theorem scalar (h : BalanceV3 L H m lo hi f) {x : ℚ}
    (b : |x| ≤ 2 ^ n) (e : EntV3 (-↑(L * n)) x) :
    BalanceV3 L H (n + m) lo hi (fun i => x * f i) := by
  apply ((unit (ι := Unit) b e).pair h).transfer
  intro t; simp [Fintype.sum_prod_type]

/-- Independent products preserve both bounds. -/
theorem pi {ι : Type} [Fintype ι] {J : ι → Type} [∀ i, Fintype (J i)]
    {f : ∀ i, J i → ℚ} {mass : ι → ℕ} {lo hi : ∀ i, J i → ℕ}
    (h : ∀ i, BalanceV3 L H (mass i) (lo i) (hi i) (f i))
    [Fintype (∀ i, J i)] :
    BalanceV3 L H (∑ i, mass i)
      (fun x : ∀ i, J i => ∑ i, lo i (x i)) (fun x => ∑ i, hi i (x i))
      (fun x => ∏ i, f i (x i)) := by
  cases isEmpty_or_nonempty ι
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty]
    exact unit (by norm_num) (by simpa using EntV3.one)
  · let i : ι := Classical.ofNonempty
    have tail := pi (fun j : {j // j ≠ i} => h j.val)
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
    apply ((h i).pair tail).transfer
    intro t
    apply Fintype.sum_equiv (Equiv.piSplitAt i J)
    intro x
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i,
      Fintype.sum_eq_add_sum_subtype_ne (fun j => lo j (x j)) i,
      Fintype.sum_eq_add_sum_subtype_ne (fun j => hi j (x j)) i]
    rfl
termination_by Fintype.card ι
decreasing_by
  exact Fintype.card_subtype_lt (x := i) (by simp)

/-- Combining certificates in parallel sums (rather than products)
costs only the number of bits indexing the sum. -/
theorem sigma {J : ι → Type} [∀ i, Fintype (J i)]
    {f : ∀ i, J i → ℚ} {lo hi : ∀ i, J i → ℕ}
    (h : ∀ i, BalanceV3 L H m (lo i) (hi i) (f i))
    (le : Nat.clog 2 (Nat.card ι) + m ≤ n) :
    BalanceV3 L H n (fun p : Σ i, J i => lo p.1 p.2) (fun p => hi p.1 p.2)
      (fun p => f p.1 p.2) := by
  constructor
  · intro t c ht
    rw [Fintype.sum_sigma]
    exact abs_sum_bits_int (fun i => (h i).low t c ht) (by omega)
  · intro t c ht
    rw [Fintype.sum_sigma]
    exact EntV3.sum fun i => ((h i).mono (show m ≤ n by omega)).high t c ht

theorem sum {f : κ → ι → ℚ} (h : ∀ j, BalanceV3 L H m lo hi (f j))
    (le : Nat.clog 2 (Nat.card κ) + m ≤ n) :
    BalanceV3 L H n lo hi (fun i => ∑ j, f j i) := by
  apply (sigma h le).transfer
  intro t
  rw [Fintype.sum_sigma, Finset.sum_comm (f := fun j i => f j i * t (lo i) (hi i))]
  simp [Finset.sum_mul]

/-- Termwise bound implies the high part of a certificate. -/
theorem high_of_ent (h : ∀ i, EntV3 (↑(H * hi i) - ↑(L * m)) (f i))
    (t : ℕ → ℕ → ℚ) (c : ℤ) (ht : ∀ l j, EntV3 (c - ↑(H * j)) (t l j)) :
    EntV3 (c - ↑(L * m)) (∑ i, f i * t (lo i) (hi i)) :=
  EntV3.sum fun i => ((h i).mul (ht _ _)).mono (by omega)

end BalanceV3

end Conjectures.Bsd.PatchUpperFaithfulV3.V3
