import Mathlib

/-!
# Modular inverse windows and centered variance tools

Reusable, Mathlib-only facts extracted from the Farey inverse-window / centered divisor
variance work:

* `inv_unique`: in a window of length at most `n`, the inverse of a unit modulo `n` is unique.
* `coprime_of_mul_mod_eq_one`: a product congruent to `1` modulo `n` forces its first factor
  to be coprime to `n`.
* `variance_le_around_const`: the mean minimizes the sum of squared deviations, so the
  empirical mean in a centered-variance estimate may be replaced by any constant (for
  example the local model).
* `card_Aset_eq_Pset`: the inverse-window count `A(y,d)` equals the sieve-restricted
  rectangle count of pairs `(u,a)` with `u` in the central interval, `a` in the window,
  `d` dividing `u*(n-u)` and the product congruent to `1` modulo `n`.

These are supporting tools; they do not by themselves solve any open task.
-/

open Finset

namespace Conjectures.Goldbach.ModularInverseWindow_aux

/-- The central interval used in the Farey inverse-window tasks. -/
def I (n : ℕ) : Finset ℕ := Finset.Icc ((n + 2) / 3) ((2 * n) / 3)

/-- The inverse-window count: `u` in `I` with a modular inverse in `[y, y + H)`. -/
def Aset (n H y d : ℕ) : Finset ℕ :=
  (I n).filter (fun u =>
    u.Coprime n ∧ d ∣ u * (n - u) ∧
      ∃ a ∈ Finset.Ico y (y + H), Nat.mod (a * u) n = 1)

/-- The corresponding sieve-restricted rectangle count of pairs `(u, a)`. -/
def Pset (n H y d : ℕ) : Finset (ℕ × ℕ) :=
  (((I n).filter (fun u => u.Coprime n ∧ d ∣ u * (n - u))).product
      (Finset.Ico y (y + H))).filter (fun p => Nat.mod (p.1 * p.2) n = 1)

/-- Extract the inverse-existence witness from membership in `Aset`. -/
lemma exists_inv_of_mem {n H y d u : ℕ} (hu : u ∈ Aset n H y d) :
    ∃ a ∈ Finset.Ico y (y + H), Nat.mod (a * u) n = 1 := by
  obtain ⟨_, _, hex⟩ := (Finset.mem_filter.mp hu).2
  exact hex

/-- In a window of length at most `n`, the inverse of a unit modulo `n` is unique. -/
lemma inv_unique {n H y u a b : ℕ} (hu : u.Coprime n)
    (ha : a ∈ Finset.Ico y (y + H)) (hb : b ∈ Finset.Ico y (y + H))
    (hyH : y + H ≤ n) (hau : Nat.mod (a * u) n = 1)
    (hbu : Nat.mod (b * u) n = 1) : a = b := by
  have hmod : a * u ≡ b * u [MOD n] := by
    rw [Nat.ModEq]
    change Nat.mod (a * u) n = Nat.mod (b * u) n
    rw [hau, hbu]
  have hc : Nat.gcd n u = 1 := by
    rw [Nat.gcd_comm]
    exact hu
  have hab : a ≡ b [MOD n] := Nat.ModEq.cancel_right_of_coprime hc hmod
  have han : a < n := by
    have := (Finset.mem_Ico.mp ha).2
    omega
  have hbn : b < n := by
    have := (Finset.mem_Ico.mp hb).2
    omega
  simpa [Nat.ModEq, Nat.mod_eq_of_lt han, Nat.mod_eq_of_lt hbn] using hab

/-- A product congruent to `1` modulo `n` forces the first factor to be a unit. -/
lemma coprime_of_mul_mod_eq_one {u a n : ℕ} (hn : 1 < n)
    (h : Nat.mod (u * a) n = 1) : u.Coprime n := by
  have hmod : u * a ≡ 1 [MOD n] := by
    rw [Nat.ModEq]
    change Nat.mod (u * a) n = Nat.mod 1 n
    have h1 : Nat.mod 1 n = 1 := Nat.mod_eq_of_lt hn
    rw [h1]
    exact h
  have hz : ((u * a : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
    rw [ZMod.natCast_eq_natCast_iff]
    exact hmod
  have hz' : (u : ZMod n) * (a : ZMod n) = 1 := by
    simpa [Nat.cast_mul] using hz
  exact (ZMod.isUnit_iff_coprime u n).mp (isUnit_iff_exists_inv.mpr ⟨a, hz'⟩)

/-- The mean minimizes the sum of squared deviations: replacing it by any constant
only increases the sum. -/
lemma variance_le_around_const (A : ℕ → ℝ) (Y : Finset ℕ) (hY : Y.Nonempty) (c : ℝ) :
    (∑ y ∈ Y, (A y - (∑ y ∈ Y, A y) / (Y.card : ℝ)) ^ 2)
      ≤ ∑ y ∈ Y, (A y - c) ^ 2 := by
  let m : ℝ := (∑ y ∈ Y, A y) / (Y.card : ℝ)
  have hcard : (Y.card : ℝ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr hY
  have hsum : (∑ y ∈ Y, (A y - c)) = (Y.card : ℝ) * (m - c) := by
    dsimp only [m]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp [hcard]
  calc
    (∑ y ∈ Y, (A y - m) ^ 2)
        = ∑ y ∈ Y, ((A y - c) ^ 2 - 2 * (m - c) * (A y - c) + (m - c) ^ 2) := by
          apply Finset.sum_congr rfl
          intro y _
          ring
    _ = (∑ y ∈ Y, (A y - c) ^ 2) - 2 * (m - c) * (∑ y ∈ Y, (A y - c))
          + (Y.card : ℝ) * (m - c) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, nsmul_eq_mul]
    _ = (∑ y ∈ Y, (A y - c) ^ 2) - (Y.card : ℝ) * (m - c) ^ 2 := by
          rw [hsum]
          ring
    _ ≤ ∑ y ∈ Y, (A y - c) ^ 2 := by
          have hnonneg : 0 ≤ (Y.card : ℝ) * (m - c) ^ 2 := by positivity
          linarith

/-- The inverse-window count equals the sieve-restricted rectangle count. -/
theorem card_Aset_eq_Pset (n H y d : ℕ) (hyH : y + H ≤ n) :
    (Aset n H y d).card = (Pset n H y d).card := by
  classical
  let f : (u : ℕ) → u ∈ Aset n H y d → ℕ × ℕ := fun u hu =>
    (u, Classical.choose (exists_inv_of_mem hu))
  refine Finset.card_bij f ?_ ?_ ?_
  · intro u hu
    have huI : u ∈ I n := (Finset.mem_filter.mp hu).1
    obtain ⟨hcop, hdvd, _⟩ := (Finset.mem_filter.mp hu).2
    have hch := Classical.choose_spec (exists_inv_of_mem hu)
    dsimp only [f]
    rw [Pset, Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨huI, hcop, hdvd⟩, hch.1⟩
    · simpa [Nat.mul_comm] using hch.2
  · intro u1 hu1 u2 hu2 heq
    have h := congrArg Prod.fst heq
    simpa [f] using h
  · intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hpI' : p.1 ∈ (I n).filter (fun u => u.Coprime n ∧ d ∣ u * (n - u)) :=
      (Finset.mem_product.mp hp'.1).1
    have hpJ : p.2 ∈ Finset.Ico y (y + H) := (Finset.mem_product.mp hp'.1).2
    have hpI : p.1 ∈ I n := (Finset.mem_filter.mp hpI').1
    have hcop : p.1.Coprime n := (Finset.mem_filter.mp hpI').2.1
    have hdvd : d ∣ p.1 * (n - p.1) := (Finset.mem_filter.mp hpI').2.2
    have hprod : Nat.mod (p.1 * p.2) n = 1 := hp'.2
    have huA : p.1 ∈ Aset n H y d :=
      Finset.mem_filter.mpr ⟨hpI, hcop, hdvd, p.2, hpJ,
        by simpa [Nat.mul_comm] using hprod⟩
    refine ⟨p.1, huA, ?_⟩
    have hex := exists_inv_of_mem huA
    have hch := Classical.choose_spec hex
    have heq : Classical.choose hex = p.2 :=
      inv_unique hcop hch.1 hpJ hyH hch.2 (by simpa [Nat.mul_comm] using hprod)
    have hchoose : Classical.choose (exists_inv_of_mem huA) = p.2 := by
      simpa only [hex] using heq
    dsimp only [f]
    rw [hchoose]

end Conjectures.Goldbach.ModularInverseWindow_aux

open Conjectures.Goldbach.ModularInverseWindow_aux

/-- Packaged modular-inverse-window and centered-variance tools. -/
theorem Conjectures.Goldbach.ModularInverseWindow :
    (∀ (n H y u a b : ℕ), u.Coprime n →
      a ∈ Finset.Ico y (y + H) → b ∈ Finset.Ico y (y + H) →
      y + H ≤ n → Nat.mod (a * u) n = 1 → Nat.mod (b * u) n = 1 → a = b) ∧
    (∀ (u a n : ℕ), 1 < n → Nat.mod (u * a) n = 1 → u.Coprime n) ∧
    (∀ (A : ℕ → ℝ) (Y : Finset ℕ), Y.Nonempty → ∀ c : ℝ,
      (∑ y ∈ Y, (A y - (∑ y ∈ Y, A y) / (Y.card : ℝ)) ^ 2)
        ≤ ∑ y ∈ Y, (A y - c) ^ 2) ∧
    (∀ (n H y d : ℕ), y + H ≤ n →
      (Aset n H y d).card = (Pset n H y d).card) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n H y u a b hu ha hb hyH hau hbu
    exact inv_unique hu ha hb hyH hau hbu
  · intro u a n hn h
    exact coprime_of_mul_mod_eq_one hn h
  · intro A Y hY c
    exact variance_le_around_const A Y hY c
  · intro n H y d hyH
    exact card_Aset_eq_Pset n H y d hyH
