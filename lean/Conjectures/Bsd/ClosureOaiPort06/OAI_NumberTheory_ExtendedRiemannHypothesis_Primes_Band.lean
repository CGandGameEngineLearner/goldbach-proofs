import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
   Original file: lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Band.lean
   Original module: OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Band -/
section
noncomputable section

open Set

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

 
structure Band where
  intervals : Finset (ℝ × ℝ)
  pos : ∀ i ∈ intervals, 0 < i.1
  lt : ∀ i ∈ intervals, i.1 < i.2
  separated : ∀ i ∈ intervals, ∀ j ∈ intervals, i ≠ j → i.2 ≤ j.1 ∨ j.2 ≤ i.1

namespace Band

variable (B : Band)

 
def carrier : Set ℝ := ⋃ i ∈ B.intervals, Icc i.1 i.2

 
def card : ℕ := B.intervals.card

 
def logLength : ℝ := ∑ i ∈ B.intervals, (Real.log i.2 - Real.log i.1)

 
def Covers (r : ℝ) : Prop := ∀ x : ℝ, 0 < x → ∃ n : ℤ, x * r ^ n ∈ B.carrier

 
structure Fundamental (r : ℝ) : Prop where
  covers : B.Covers r
  length : B.logLength = Real.log r

lemma mem_carrier {x : ℝ} : x ∈ B.carrier ↔ ∃ i ∈ B.intervals, x ∈ Icc i.1 i.2 := by
  simp only [carrier, mem_iUnion, exists_prop]

lemma interval_subset {i} (hi : i ∈ B.intervals) : Icc i.1 i.2 ⊆ B.carrier :=
  fun _ hx ↦ B.mem_carrier.mpr ⟨i, hi, hx⟩

lemma pos_of_mem {x} (hx : x ∈ B.carrier) : 0 < x := by
  obtain ⟨i, hi, h⟩ := B.mem_carrier.mp hx
  exact (B.pos i hi).trans_le h.1

lemma isCompact : IsCompact B.carrier :=
  B.intervals.finite_toSet.isCompact_biUnion fun _ _ ↦ isCompact_Icc

lemma finite_primes (s : ℝ) : {p : Nat.Primes | s * p.val ∈ B.carrier}.Finite := by
  by_cases hs : 0 < s
  · obtain ⟨a, ha⟩ := B.isCompact.bddAbove
    obtain ⟨n, hn⟩ := exists_nat_gt (a / s)
    refine ((Set.finite_Iic n).preimage Nat.Primes.coe_nat_injective.injOn).subset ?_
    intro p hp
    change p.val ≤ n
    exact_mod_cast ((le_div_iff₀' hs).mpr (ha hp)).trans hn.le
  · refine Set.finite_empty.subset ?_
    intro p hp
    exact ((B.pos_of_mem hp).not_ge
      (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hs) (Nat.cast_nonneg _))).elim

 
def primes (s : ℝ) : Finset Nat.Primes := (B.finite_primes s).toFinset

lemma mem_primes {s : ℝ} {p : Nat.Primes} :
    p ∈ B.primes s ↔ s * p.val ∈ B.carrier := by
  simp [primes]

 
def weight (s : ℝ) (w : Nat.Primes → ℝ) : ℝ := ∑ p ∈ B.primes s, w p

end Band

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
