import Mathlib

set_option maxHeartbeats 500000

/-!
Declaration-level port of the *combinatorial* last step in
`OAI.Ostmann.density_all_zero_count`.  The two analytic inputs are explicit
parameters: a separated-zero estimate and a local bound for each bin.  No
zero-density assertion is postulated or hidden as an axiom here.
-/

open scoped BigOperators Classical

universe u v

theorem binned_count_from_separated_count
    {ι : Type u} {γ : Type v}
    [DecidableEq γ]
    (R : Finset ι) (bin : ι → γ) (color : ι → Fin 10)
    (character : ι → ℕ) (ordinate abscissa : ι → ℝ) (isZero : ι → Prop)
    (Q : ℕ) (T σ L D : ℝ)
    (hL : 0 ≤ L)
    (hLocal : ∀ k ∈ R.image bin,
      ((R.filter fun i => bin i = k).card : ℝ) ≤ L)
    (hSeparatedBins : ∀ i ∈ R, ∀ j ∈ R,
      character i = character j → color i = color j → bin i ≠ bin j →
        1 ≤ |ordinate i - ordinate j|)
    (hSeparatedCount : ∀ {κ : Type v} (S : Finset κ)
      (q : κ → ℕ) (c : κ → ℕ) (t β : κ → ℝ) (z : κ → Prop),
      (∀ i ∈ S, q i ≤ Q) →
      (∀ i ∈ S, |t i| ≤ T) →
      (∀ i ∈ S, ∀ j ∈ S, c i = c j → i ≠ j → 1 ≤ |t i - t j|) →
      (∀ i ∈ S, σ ≤ β i ∧ β i ≤ 1 ∧ z i) →
      (S.card : ℝ) ≤ D)
    (hQ : ∀ i ∈ R, character i ≤ Q)
    (hT : ∀ i ∈ R, |ordinate i| ≤ T)
    (hZero : ∀ i ∈ R, σ ≤ abscissa i ∧ abscissa i ≤ 1 ∧ isZero i) :
    (R.card : ℝ) ≤ 10 * D * L := by
  classical
  let K : Finset γ := R.image bin
  let I : Type v := {k : γ // k ∈ K}
  let rep : I → ι := fun k => Classical.choose (Finset.mem_image.mp k.property)
  have hrep (k : I) : rep k ∈ R ∧ bin (rep k) = k.val :=
    Classical.choose_spec (Finset.mem_image.mp k.property)
  let U : Finset I := Finset.univ
  have hU : U.card = K.card := by simp [U, I, K]
  have hFiber : (R.card : ℝ) ≤ (K.card : ℝ) * L := by
    have hcard : R.card = ∑ k ∈ K, (R.filter fun i => bin i = k).card :=
      Finset.card_eq_sum_card_image bin R
    rw [hcard, Nat.cast_sum]
    calc
      _ ≤ ∑ k ∈ K, L := by
        apply Finset.sum_le_sum
        intro k hk
        exact hLocal k hk
      _ = (K.card : ℝ) * L := by simp [mul_comm]
  have hColor (j : Fin 10) :
      (((U.filter fun k => color (rep k) = j).card : ℝ)) ≤ D := by
    refine hSeparatedCount (U.filter fun k => color (rep k) = j)
      (fun k => character (rep k)) (fun k => character (rep k))
      (fun k => ordinate (rep k)) (fun k => abscissa (rep k))
      (fun k => isZero (rep k)) ?_ ?_ ?_ ?_
    · intro k hk
      exact hQ (rep k) (hrep k).1
    · intro k hk
      exact hT (rep k) (hrep k).1
    · intro k hk l hl hcl hne
      have hcolor : color (rep k) = color (rep l) :=
        (Finset.mem_filter.mp hk).2.trans (Finset.mem_filter.mp hl).2.symm
      have hbin : bin (rep k) ≠ bin (rep l) := by
        rw [(hrep k).2, (hrep l).2]
        intro he
        exact hne (Subtype.ext he)
      exact hSeparatedBins (rep k) (hrep k).1 (rep l) (hrep l).1 hcl hcolor hbin
    · intro k hk
      exact hZero (rep k) (hrep k).1
  have hColors : U.card = ∑ j ∈ Finset.univ, (U.filter fun k => color (rep k) = j).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro k hk
    exact Finset.mem_univ _
  have hK : (K.card : ℝ) ≤ 10 * D := by
    rw [← hU, hColors, Nat.cast_sum]
    calc
      _ ≤ ∑ _j ∈ Finset.univ, D := by
        apply Finset.sum_le_sum
        intro j hj
        exact hColor j
      _ = 10 * D := by simp [mul_comm]
  calc
    (R.card : ℝ) ≤ (K.card : ℝ) * L := hFiber
    _ ≤ 10 * D * L := mul_le_mul_of_nonneg_right hK hL

theorem floor_residue_separated (x y : ℝ)
    (hmod : ⌊x⌋ % 10 = ⌊y⌋ % 10) (hne : ⌊x⌋ ≠ ⌊y⌋) :
    1 ≤ |x / (2 * Real.pi) - y / (2 * Real.pi)| := by
  have hgap : ⌊x⌋ + 10 ≤ ⌊y⌋ ∨ ⌊y⌋ + 10 ≤ ⌊x⌋ := by omega
  have hdist : 9 ≤ |x - y| := by
    rcases hgap with h | h
    · have hc : (⌊x⌋ : ℝ) + 10 ≤ ⌊y⌋ := by exact_mod_cast h
      have hh : 9 ≤ y - x := by linarith [Int.floor_le y, Int.lt_floor_add_one x]
      rw [abs_sub_comm]
      exact hh.trans (le_abs_self _)
    · have hc : (⌊y⌋ : ℝ) + 10 ≤ ⌊x⌋ := by exact_mod_cast h
      exact (show 9 ≤ x - y by linarith [Int.floor_le x, Int.lt_floor_add_one y]).trans
        (le_abs_self _)
  rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  apply (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
  nlinarith [Real.pi_lt_four]

#print axioms binned_count_from_separated_count
#print axioms floor_residue_separated
