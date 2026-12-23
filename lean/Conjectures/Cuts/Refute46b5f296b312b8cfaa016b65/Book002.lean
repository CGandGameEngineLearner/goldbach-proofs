import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Lemmas
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Logic.Equiv.Prod
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.MetricSpace.IsometricSMul
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section

namespace OAI.LinearAlgebra.TensorSpectrum

theorem exists_nonneg_affine_of_pairwise {ι : Type*} [Fintype ι]
    (a b : ι → ℚ)
    (hzero : ∀ i, a i = 0 → 0 ≤ b i)
    (hpair : ∀ i j, 0 < a i → a j < 0 →
      0 ≤ (-a j) * b i + a i * b j) :
    ∃ x : ℚ, ∀ i, 0 ≤ a i * x + b i := by
  classical
  let P : Finset ι := Finset.univ.filter (fun i => 0 < a i)
  by_cases hP : P.Nonempty
  · obtain ⟨p, hpP, hmax⟩ := P.exists_max_image (fun i => -b i / a i) hP
    have hp : 0 < a p := (Finset.mem_filter.mp hpP).2
    have hpx : a p * (-b p / a p) = -b p :=
      mul_div_cancel₀ _ (ne_of_gt hp)
    refine ⟨-b p / a p, ?_⟩
    intro i
    rcases lt_trichotomy (a i) 0 with hi | hi | hi
    · have hprod : 0 ≤ a p * (a i * (-b p / a p) + b i) := by
        calc
          0 ≤ (-a i) * b p + a p * b i := hpair p i hp hi
          _ = a i * (a p * (-b p / a p)) + a p * b i := by
            rw [hpx]
            ring
          _ = a p * (a i * (-b p / a p) + b i) := by ring
      exact nonneg_of_mul_nonneg_right hprod hp
    · simpa [hi] using hzero i hi
    · have hiP : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      have hbound : -b i ≤ a i * (-b p / a p) :=
        (div_le_iff₀' hi).mp (hmax i hiP)
      linarith only [hbound]
  · have hnonpos : ∀ i, a i ≤ 0 := by
      intro i
      apply le_of_not_gt
      intro hi
      exact hP ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let N : Finset ι := Finset.univ.filter (fun i => a i < 0)
    by_cases hN : N.Nonempty
    · obtain ⟨n, hnN, hmin⟩ := N.exists_min_image (fun i => -b i / a i) hN
      refine ⟨-b n / a n, ?_⟩
      intro i
      by_cases hi : a i < 0
      · have hiN : i ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        have hbound : -b i ≤ a i * (-b n / a n) :=
          (le_div_iff_of_neg' hi).mp (hmin i hiN)
        linarith only [hbound]
      · have hi0 : a i = 0 := le_antisymm (hnonpos i) (le_of_not_gt hi)
        simpa [hi0] using hzero i hi0
    · refine ⟨0, ?_⟩
      intro i
      have hnonneg : 0 ≤ a i := by
        apply le_of_not_gt
        intro hi
        exact hN ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      have hi0 : a i = 0 := le_antisymm (hnonpos i) hnonneg
      simpa using hzero i hi0

end OAI.LinearAlgebra.TensorSpectrum
end

section

open scoped BigOperators

namespace OAI.LinearAlgebra.TensorSpectrum.AdditiveCone

universe u

structure RationalCertificate {ι : Type u} [Fintype ι] {n : ℕ}
    (a : ι → Fin n → ℚ) (b : ι → ℚ) where
  weight : ι → ℚ
  nonneg : ∀ i, 0 ≤ weight i
  cancel : ∀ k, ∑ i, weight i * a i k = 0
  negative : ∑ i, weight i * b i < 0

theorem weighted_sum_assoc {ι κ : Type*} [Fintype ι] [Fintype κ]
    (d : κ → ℚ) (w : κ → ι → ℚ) (v : ι → ℚ) :
    (∑ i, (∑ j, d j * w j i) * v i) =
      ∑ j, d j * (∑ i, w j i * v i) := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

private abbrev EliminationIndex {ι : Type u} {n : ℕ}
    (a : ι → Fin (n + 1) → ℚ) :=
  {i : ι // a i 0 = 0} ⊕
    ({i : ι // 0 < a i 0} × {i : ι // a i 0 < 0})

private noncomputable def eliminationWeight {ι : Type u} {n : ℕ}
    (a : ι → Fin (n + 1) → ℚ) (j : EliminationIndex a) (i : ι) : ℚ := by
  classical
  exact match j with
  | Sum.inl z => if i = z.val then 1 else 0
  | Sum.inr p =>
      (if i = p.1.val then -a p.2.val 0 else 0) +
      (if i = p.2.val then a p.1.val 0 else 0)

private theorem eliminationWeight_nonneg {ι : Type u} {n : ℕ}
    (a : ι → Fin (n + 1) → ℚ) (j : EliminationIndex a) (i : ι) :
    0 ≤ eliminationWeight a j i := by
  classical
  cases j with
  | inl z => simp only [eliminationWeight]; split <;> norm_num
  | inr p =>
      simp only [eliminationWeight]
      apply add_nonneg
      · split
        · exact neg_nonneg.mpr p.2.property.le
        · exact le_rfl
      · split
        · exact p.1.property.le
        · exact le_rfl

private theorem eliminationWeight_zero {ι : Type u} [Fintype ι] {n : ℕ}
    (a : ι → Fin (n + 1) → ℚ) (z : {i : ι // a i 0 = 0})
    (v : ι → ℚ) :
    (∑ i, eliminationWeight a (Sum.inl z) i * v i) = v z.val := by
  classical
  simp [eliminationWeight]

private theorem eliminationWeight_pair {ι : Type u} [Fintype ι] {n : ℕ}
    (a : ι → Fin (n + 1) → ℚ)
    (p : {i : ι // 0 < a i 0} × {i : ι // a i 0 < 0}) (v : ι → ℚ) :
    (∑ i, eliminationWeight a (Sum.inr p) i * v i) =
      (-a p.2.val 0) * v p.1.val + a p.1.val 0 * v p.2.val := by
  classical
  simp [eliminationWeight, add_mul, Finset.sum_add_distrib, ite_mul]

private theorem eliminationWeight_head {ι : Type u} [Fintype ι] {n : ℕ}
    (a : ι → Fin (n + 1) → ℚ) (j : EliminationIndex a) :
    (∑ i, eliminationWeight a j i * a i 0) = 0 := by
  cases j with
  | inl z => rw [eliminationWeight_zero]; exact z.property
  | inr p => rw [eliminationWeight_pair]; ring

theorem rational_dichotomy (n : ℕ) :
    ∀ {ι : Type u} [Fintype ι] (a : ι → Fin n → ℚ) (b : ι → ℚ),
      (∃ x : Fin n → ℚ, ∀ i, 0 ≤ (∑ k, a i k * x k) + b i) ∨
        Nonempty (RationalCertificate a b) := by
  classical
  induction n with
  | zero =>
      intro ι _ a b
      by_cases h : ∀ i, 0 ≤ b i
      · left
        exact ⟨Fin.elim0, by simpa using h⟩
      · right
        obtain ⟨i, hi⟩ := not_forall.mp h
        have hi : b i < 0 := lt_of_not_ge hi
        refine ⟨{
          weight := fun j => if j = i then 1 else 0
          nonneg := ?_
          cancel := ?_
          negative := ?_
        }⟩
        · intro j; split <;> norm_num
        · intro k; exact Fin.elim0 k
        · simpa using hi
  | succ n ih =>
      intro ι _ a b
      let J := EliminationIndex a
      let : Fintype J := inferInstanceAs (Fintype (EliminationIndex a))
      let w : J → ι → ℚ := eliminationWeight a
      let a' : J → Fin n → ℚ := fun j k => ∑ i, w j i * a i k.succ
      let b' : J → ℚ := fun j => ∑ i, w j i * b i
      rcases ih a' b' with h | hc
      · obtain ⟨x, hx⟩ := h
        let residual : ι → ℚ := fun i => (∑ k, a i k.succ * x k) + b i
        have hres (j : J) : 0 ≤ ∑ i, w j i * residual i := by
          have heq : (∑ i, w j i * residual i) =
              (∑ k, a' j k * x k) + b' j := by
            simp only [residual, mul_add, Finset.sum_add_distrib, b', a']
            congr 1
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro k hk
            apply Finset.sum_congr rfl
            intro i hi
            ring
          rw [heq]
          exact hx j
        have hz : ∀ i, a i 0 = 0 → 0 ≤ residual i := by
          intro i hi
          have h := hres (Sum.inl ⟨i, hi⟩)
          simpa only [w, eliminationWeight_zero] using h
        have hp : ∀ i j, 0 < a i 0 → a j 0 < 0 →
            0 ≤ (-a j 0) * residual i + a i 0 * residual j := by
          intro i j hi hj
          have h := hres (Sum.inr (⟨i, hi⟩, ⟨j, hj⟩))
          simpa only [w, eliminationWeight_pair] using h
        obtain ⟨x₀, hx₀⟩ := TensorSpectrum.exists_nonneg_affine_of_pairwise
          (fun i => a i 0) residual hz hp
        left
        refine ⟨Fin.cases x₀ x, ?_⟩
        intro i
        simpa only [Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
          residual, add_assoc] using hx₀ i
      · let c := Classical.choice hc
        right
        refine ⟨{
          weight := fun i => ∑ j, c.weight j * w j i
          nonneg := ?_
          cancel := ?_
          negative := ?_
        }⟩
        · intro i
          exact Finset.sum_nonneg fun j hj =>
            mul_nonneg (c.nonneg j) (eliminationWeight_nonneg a j i)
        · intro k
          refine Fin.cases ?_ (fun k => ?_) k
          · rw [weighted_sum_assoc]
            have hhead (j : J) : (∑ i, w j i * a i 0) = 0 :=
              eliminationWeight_head a j
            simp_rw [hhead, mul_zero]
            simp
          · rw [weighted_sum_assoc]
            exact c.cancel k
        · rw [weighted_sum_assoc]
          exact c.negative

theorem rational_certificate_of_infeasible {ι : Type u} [Fintype ι] {n : ℕ}
    (a : ι → Fin n → ℚ) (b : ι → ℚ)
    (h : ¬ ∃ x : Fin n → ℚ, ∀ i, 0 ≤ (∑ k, a i k * x k) + b i) :
    Nonempty (RationalCertificate a b) := by
  rcases rational_dichotomy n a b with hs | hc
  · exact False.elim (h hs)
  · exact hc

end OAI.LinearAlgebra.TensorSpectrum.AdditiveCone
end

section

namespace OAI.LinearAlgebra.TensorSpectrum.AdditiveCone

open scoped BigOperators

theorem exists_pos_nat_mul_eq_int {ι : Type*} [Fintype ι] (c : ι → ℚ) :
    ∃ m : ℕ, 0 < m ∧ ∃ z : ι → ℤ,
      (∀ i, (z i : ℚ) = (m : ℚ) * c i) ∧
      (∀ i, 0 ≤ c i → 0 ≤ z i) := by
  classical
  let m : ℕ := ∏ i, (c i).den
  let z : ι → ℤ := fun i =>
    (∏ j ∈ Finset.univ.erase i, (c j).den : ℕ) * (c i).num
  have hm : 0 < m := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => (c i).den_pos.ne')
  refine ⟨m, hm, z, ?_, ?_⟩
  · intro i
    have hprod : m = (∏ j ∈ Finset.univ.erase i, (c j).den) * (c i).den :=
      (Finset.prod_erase_mul Finset.univ (fun j => (c j).den)
        (Finset.mem_univ i)).symm
    dsimp only [z]
    simp only [Int.cast_mul, Int.cast_natCast]
    rw [hprod, Nat.cast_mul, mul_assoc, Rat.den_mul_eq_num]
  · intro i hi
    exact Int.mul_nonneg (Int.natCast_nonneg _) (Rat.num_nonneg.mpr hi)

theorem exists_nonneg_int_scaling {ι : Type*} [Fintype ι]
    (c : ι → ℚ) (hc : ∀ i, 0 ≤ c i) :
    ∃ m : ℕ, 0 < m ∧ ∃ z : ι → ℤ,
      (∀ i, 0 ≤ z i) ∧ (∀ i, (z i : ℚ) = (m : ℚ) * c i) := by
  obtain ⟨m, hm, z, hz, hnonneg⟩ := exists_pos_nat_mul_eq_int c
  exact ⟨m, hm, z, fun i => hnonneg i (hc i), hz⟩

theorem cast_sum_mul_of_cleared {ι : Type*} [Fintype ι]
    {c : ι → ℚ} {z : ι → ℤ} {m : ℕ}
    (hz : ∀ i, (z i : ℚ) = (m : ℚ) * c i) (v : ι → ℤ) :
    ((∑ i, z i * v i : ℤ) : ℚ) = (m : ℚ) * ∑ i, c i * (v i : ℚ) := by
  rw [Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Int.cast_mul, hz i, mul_assoc]

theorem sum_mul_eq_nat_mul_of_cleared {ι : Type*} [Fintype ι]
    {c : ι → ℚ} {z : ι → ℤ} {m : ℕ}
    (hz : ∀ i, (z i : ℚ) = (m : ℚ) * c i) (v : ι → ℤ) (b : ℤ)
    (h : ∑ i, c i * (v i : ℚ) = (b : ℚ)) :
    ∑ i, z i * v i = (m : ℤ) * b := by
  apply Rat.intCast_injective
  rw [cast_sum_mul_of_cleared hz v, h, Int.cast_mul, Int.cast_natCast]

end OAI.LinearAlgebra.TensorSpectrum.AdditiveCone
end

section

open scoped BigOperators

namespace OAI.LinearAlgebra.TensorSpectrum.AdditiveCone

universe u

theorem integer_certificate_of_no_real_solution {ι : Type u} [Fintype ι] {n : ℕ}
    (a : ι → Fin n → ℤ) (b : ι → ℤ)
    (h : ¬ ∃ x : Fin n → ℝ,
      ∀ i, 0 ≤ (∑ k, (a i k : ℝ) * x k) + (b i : ℝ)) :
    ∃ c : ι → ℤ, (∀ i, 0 ≤ c i) ∧
      (∀ k, ∑ i, c i * a i k = 0) ∧ (∑ i, c i * b i) < 0 := by
  classical
  have hq : ¬ ∃ x : Fin n → ℚ,
      ∀ i, 0 ≤ (∑ k, (a i k : ℚ) * x k) + (b i : ℚ) := by
    rintro ⟨x, hx⟩
    apply h
    refine ⟨fun k => (x k : ℝ), ?_⟩
    intro i
    change (0 : ℝ) ≤ (∑ k, (a i k : ℝ) * (x k : ℝ)) + (b i : ℝ)
    exact_mod_cast hx i
  obtain ⟨c⟩ := rational_certificate_of_infeasible
    (fun i k => (a i k : ℚ)) (fun i => (b i : ℚ)) hq
  obtain ⟨m, hm, z, hz, hzpos⟩ := exists_pos_nat_mul_eq_int c.weight
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  refine ⟨z, (fun i => hzpos i (c.nonneg i)), ?_, ?_⟩
  · intro k
    have heq : (∑ i, (z i : ℚ) * (a i k : ℚ)) = 0 := by
      simp_rw [hz]
      rw [show (∑ i, (m : ℚ) * c.weight i * (a i k : ℚ)) =
        (m : ℚ) * (∑ i, c.weight i * (a i k : ℚ)) by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          ring]
      rw [c.cancel, mul_zero]
    exact_mod_cast heq
  · have hneg : (∑ i, (z i : ℚ) * (b i : ℚ)) < 0 := by
      simp_rw [hz]
      rw [show (∑ i, (m : ℚ) * c.weight i * (b i : ℚ)) =
        (m : ℚ) * (∑ i, c.weight i * (b i : ℚ)) by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          ring]
      exact mul_neg_of_pos_of_neg hm' c.negative
    exact_mod_cast hneg

private abbrev NormalizedRow (ι κ : Type u) := ι ⊕ (κ ⊕ (κ ⊕ Bool))

private def normalizedCoefficients {ι κ : Type u} {n : ℕ}
    (g : ι → Fin n → ℤ) (r : κ → Fin n → ℤ) (unit : Fin n → ℤ) :
    NormalizedRow ι κ → Fin n → ℤ
  | Sum.inl i => g i
  | Sum.inr (Sum.inl j) => r j
  | Sum.inr (Sum.inr (Sum.inl j)) => fun k => -r j k
  | Sum.inr (Sum.inr (Sum.inr true)) => unit
  | Sum.inr (Sum.inr (Sum.inr false)) => fun k => -unit k

private def normalizedConstants {ι κ : Type u} : NormalizedRow ι κ → ℤ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr (Sum.inl _)) => 0
  | Sum.inr (Sum.inr (Sum.inr true)) => -1
  | Sum.inr (Sum.inr (Sum.inr false)) => 1

theorem integer_cone_certificate_of_no_state
    {ι κ : Type u} [Fintype ι] [Fintype κ] {n : ℕ}
    (g : ι → Fin n → ℤ) (r : κ → Fin n → ℤ) (unit : Fin n → ℤ)
    (h : ¬ ∃ L : Fin n → ℝ,
      (∑ k, (unit k : ℝ) * L k) = 1 ∧
      (∀ i, 0 ≤ ∑ k, (g i k : ℝ) * L k) ∧
      (∀ j, (∑ k, (r j k : ℝ) * L k) = 0)) :
    ∃ m : ℤ, 0 < m ∧ ∃ c : ι → ℤ, ∃ d : κ → ℤ,
      (∀ i, 0 ≤ c i) ∧
      ∀ k, -m * unit k = (∑ i, c i * g i k) + ∑ j, d j * r j k := by
  classical
  let a := normalizedCoefficients g r unit
  let b : NormalizedRow ι κ → ℤ := normalizedConstants
  have hsys : ¬ ∃ L : Fin n → ℝ,
      ∀ i, 0 ≤ (∑ k, (a i k : ℝ) * L k) + (b i : ℝ) := by
    rintro ⟨L, hL⟩
    apply h
    refine ⟨L, ?_, ?_, ?_⟩
    · have hp := hL (Sum.inr (Sum.inr (Sum.inr true)))
      have hn := hL (Sum.inr (Sum.inr (Sum.inr false)))
      simp only [a, b, normalizedCoefficients, normalizedConstants,
        Int.cast_neg, Int.cast_one, neg_mul, Finset.sum_neg_distrib] at hp hn
      linarith
    · intro i
      have hi := hL (Sum.inl i)
      simpa only [a, b, normalizedCoefficients, normalizedConstants,
        Int.cast_zero, add_zero] using hi
    · intro j
      have hp := hL (Sum.inr (Sum.inl j))
      have hn := hL (Sum.inr (Sum.inr (Sum.inl j)))
      simp only [a, b, normalizedCoefficients, normalizedConstants,
        Int.cast_neg, Int.cast_zero, neg_mul, Finset.sum_neg_distrib, add_zero] at hp hn
      linarith
  obtain ⟨w, hwpos, hwzero, hwneg⟩ :=
    integer_certificate_of_no_real_solution a b hsys
  let α := w (Sum.inr (Sum.inr (Sum.inr true)))
  let β := w (Sum.inr (Sum.inr (Sum.inr false)))
  let c : ι → ℤ := fun i => w (Sum.inl i)
  let d : κ → ℤ := fun j =>
    w (Sum.inr (Sum.inl j)) - w (Sum.inr (Sum.inr (Sum.inl j)))
  have hm : 0 < α - β := by
    have hneg : -α + β < 0 := by
      simpa [b, normalizedConstants, Fintype.sum_sum_type, α, β] using hwneg
    linarith
  refine ⟨α - β, hm, c, d, (fun i => hwpos (Sum.inl i)), ?_⟩
  intro k
  have heq := hwzero k
  have heq' : (∑ i, c i * g i k) + (∑ j, d j * r j k) +
      (α - β) * unit k = 0 := by
    simp only [a, normalizedCoefficients, Fintype.sum_sum_type,
      Fintype.sum_bool, mul_neg, Finset.sum_neg_distrib] at heq
    simp only [d, sub_mul, Finset.sum_sub_distrib]
    dsimp [c, α, β] at *
    linarith
  linarith

end OAI.LinearAlgebra.TensorSpectrum.AdditiveCone
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Sphere

open Finset

variable {R : Type*} [CommRing R]

private theorem negative_binomial (x : R) (N : ℕ) (hx : x ^ N = 0) (q : ℕ) :
    (∑ j ∈ range N, x ^ j * (j + q).choose q) * (1 - x) ^ (q + 1) = 1 := by
  induction q with
  | zero => simpa [hx] using geom_sum_mul_neg x N
  | succ q ih =>
    let h (j : ℕ) := x ^ j * (j + q).choose (q + 1)
    have recu : (∑ j ∈ range N, x ^ j * (j + (q + 1)).choose (q + 1)) * (1 - x) =
        ∑ j ∈ range N, x ^ j * (j + q).choose q := by
      apply sub_eq_zero.mp
      rw [sum_mul, ← sum_sub_distrib]
      calc
        _ = ∑ j ∈ range N, (h j - h (j + 1)) := by
          apply sum_congr rfl
          intro j _
          unfold h
          rw [show j + 1 + q = j + (q + 1) by omega, ← Nat.add_assoc,
            Nat.choose_succ_succ, Nat.cast_add, pow_succ]
          ring
        _ = h 0 - h N := sum_range_sub' _ _
        _ = 0 := by simp [h, hx]
    rw [pow_succ', ← mul_assoc, recu, ih]

theorem kernel_translate (u z a : R) (N m n : ℕ) (hu : u ^ N = 0) :
    (∑ f ∈ range N, u ^ (2 * f + 1) * (f.choose m : R) * ((f + n).choose n : R) * z ^ (f + n + 1) * a ^ (f - m)) *
        (1 - a * u ^ 2 * z) ^ (m + n + 1) = u ^ (2 * m + 1) * ((m + n).choose n : R) * z ^ (m + n + 1) := by
  let g (f : ℕ) := u ^ (2 * f + 1) * (f.choose m : R) * ((f + n).choose n : R) * z ^ (f + n + 1) * a ^ (f - m)
  have head : ∑ f ∈ range m, g f = 0 := by
    apply sum_eq_zero
    intro f hf
    simp [g, Nat.choose_eq_zero_of_lt (mem_range.mp hf)]
  have tail : ∑ j ∈ range m, g (N + j) = 0 := by
    apply sum_eq_zero
    intro j _
    unfold g
    rw [pow_eq_zero_of_le (by omega : N ≤ 2 * (N + j) + 1) hu]
    simp
  have shift : ∑ f ∈ range N, g f = ∑ j ∈ range N, g (m + j) := by
    rw [← add_zero (∑ f ∈ range N, g f), ← tail, ← sum_range_add, Nat.add_comm N m,
      sum_range_add, head, zero_add]
  let c := u ^ (2 * m + 1) * ((m + n).choose n : R) * z ^ (m + n + 1)
  have term (j : ℕ) : g (m + j) = c * ((a * u ^ 2 * z) ^ j * (j + (m + n)).choose (m + n)) := by
    have hc : (m + j).choose m * (m + j + n).choose n =
        (m + n).choose n * (j + (m + n)).choose (m + n) := by
      rw [show j + (m + n) = m + j + n by omega, Nat.mul_comm ((m + n).choose n),
        Nat.choose_mul (Nat.le_add_left n m)]
      simp [Nat.mul_comm]
    unfold g c
    rw [mul_assoc (u ^ _), ← Nat.cast_mul, hc, Nat.cast_mul,
      show 2 * (m + j) + 1 = 2 * m + 1 + 2 * j by omega, show m + j + n + 1 = m + n + 1 + j by omega,
      pow_add u (2 * m + 1), pow_add z (m + n + 1), mul_pow, mul_pow, pow_mul, Nat.add_sub_cancel_left]
    ring
  have hx : (a * u ^ 2 * z) ^ N = 0 := by
    rw [mul_pow, mul_pow, ← pow_mul, pow_eq_zero_of_le (by omega : N ≤ 2 * N) hu, mul_zero, zero_mul]
  change (∑ f ∈ range N, g f) * _ = c
  rw [shift]
  simp_rw [term]
  rw [← mul_sum, mul_assoc, negative_binomial _ _ hx, mul_one]

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Sphere

open Finset

theorem binom_forward (K : Type*) [CommRing K] (m b : ℕ) :
    (∑ f ∈ range (m + 1), (m.choose f : K) * b.choose f) = (b + m).choose m := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.cast_sum]
  apply sum_congr rfl
  intro f hf
  rw [Nat.choose_symm (mem_range_succ_iff.mp hf), Nat.cast_mul, mul_comm]

theorem binom_difference (K : Type*) [CommRing K] (m b d : ℕ) :
    (∑ f ∈ range (m + 1), (m.choose f : K) * ((-1) ^ f * (b + f).choose (f + d))) =
      (-1 : K) ^ m * b.choose (m + d) := by
  induction m generalizing d with
  | zero => simp
  | succ m ih =>
    rw [sum_choose_succ_mul (fun f _ => (-1 : K) ^ f * (b + f).choose (f + d)) m,
      ← sum_add_distrib]
    calc
      _ = -(∑ f ∈ range (m + 1), (m.choose f : K) * ((-1) ^ f * (b + f).choose (f + (d + 1)))) := by
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro f _
        rw [show f + 1 + d = (f + d) + 1 by omega, ← Nat.add_assoc b f 1, Nat.choose_succ_succ,
          Nat.cast_add, pow_succ, ← Nat.add_assoc f d 1]
        ring
      _ = _ := by rw [ih, pow_succ, show m + 1 + d = m + (d + 1) by omega]; ring

theorem binom_backward (K : Type*) [CommRing K] (m b : ℕ) :
    (∑ f ∈ range (m + 1), (-1 : K) ^ f * m.choose f * (b + f).choose f) =
      (-1 : K) ^ m * b.choose m := by
  simpa only [Nat.add_zero, mul_left_comm, mul_assoc] using binom_difference K m b 0

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Sphere

abbrev Mode (r : ℕ) := Fin r × ℕ

def energy {r : ℕ} (x : List (Mode r)) : ℕ :=
  (x.map fun i => 2 * i.2 + 1).sum

inductive Chart
  | origin | middle | dual | infinity
  deriving DecidableEq

def Chart.reflect : Chart → Chart
  | .origin => .infinity
  | .middle => .dual
  | .dual => .middle
  | .infinity => .origin

abbrev Mark (r : ℕ) := Chart × Mode r

variable (R : Type*) [CommRing R] {r : ℕ}

private def near (l m : ℕ) : R := (-1) ^ m * (l + m).choose m

private def kernel (s t : Chart) (l m : ℕ) : R :=
  match s, t with
  | .origin, .middle => near R l m
  | .middle, .origin => -near R m l
  | .origin, .infinity => if l = m then 1 else 0
  | .infinity, .origin => -(if l = m then 1 else 0)
  | .middle, .infinity => m.choose l
  | .infinity, .middle => -(l.choose m : R)
  | .origin, .dual => l.choose m
  | .dual, .origin => -(m.choose l : R)
  | .dual, .infinity => near R m l
  | .infinity, .dual => -near R l m
  | _, _ => 0

def pairing (x y : Mark r) : R :=
  if x.2.1 = y.2.1 then kernel R x.1 y.1 x.2.2 y.2.2 else 0

theorem pairing_self (x : Mark r) : pairing R x x = 0 := by
  obtain ⟨s, x⟩ := x
  cases s <;> simp [pairing, kernel]

theorem pairing_skew (x y : Mark r) : pairing R y x = -pairing R x y := by
  obtain ⟨s, i, l⟩ := x
  obtain ⟨t, j, m⟩ := y
  by_cases h : i = j
  · subst j
    cases s <;> cases t <;> simp [pairing, kernel, eq_comm]
  · simp [pairing, h, Ne.symm h]

def reflect (x : Mark r) : Mark r := (x.1.reflect, x.2)

theorem pairing_reflect (x y : Mark r) :
    pairing R (reflect x) (reflect y) = -pairing R x y := by
  obtain ⟨s, i, l⟩ := x
  obtain ⟨t, j, m⟩ := y
  by_cases h : i = j
  · subst j
    cases s <;> cases t <;> simp [pairing, kernel, reflect, Chart.reflect] <;> rfl
  · simp [pairing, reflect, h]

def lower (m f : ℕ) : R := (-1) ^ m * m.choose f

theorem pairing_lower (x : Mode r) (y : Mark r) :
    pairing R (.dual, x) y = ∑ f ∈ Finset.range (x.2 + 1),
      lower R x.2 f * pairing R (.middle, x.1, f) y := by
  obtain ⟨i, m⟩ := x
  obtain ⟨t, j, b⟩ := y
  by_cases h : i = j
  · subst j
    cases t <;> simp only [pairing, kernel, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    · simp only [near, lower]
      have he (f : ℕ) :
          (-1 : R) ^ m * m.choose f * -((-1) ^ f * (b + f).choose f) =
            -((-1) ^ m) * ((-1) ^ f * m.choose f * (b + f).choose f) := by ring
      simp_rw [he]
      rw [← Finset.mul_sum, binom_backward, neg_mul, ← mul_assoc, ← mul_pow]
      simp
    · simp only [near, lower, mul_assoc, ← Finset.mul_sum, binom_forward]
  · simp [pairing, h]

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Sphere

open Finset

variable {R : Type*} [CommRing R] {F : Type*} [Field F] {r : ℕ}

def coeff (x y : Mode r) (z : R) : R :=
  if x.1 = y.1 then (-1) ^ y.2 * (x.2 + y.2).choose y.2 * z ^ (x.2 + y.2 + 1) else 0

def shift (u z : R) (N : ℕ) := z * ∑ i ∈ range N, (u ^ 2 * z) ^ i

def shifted (u z a : R) (N : ℕ) := z * ∑ i ∈ range N, (a * u ^ 2 * z) ^ i

abbrev Site (F : Type*) (r : ℕ) := F × Mode r

def fieldKernel (x y : Site F r) : F := coeff x.2 y.2 (y.1 - x.1)⁻¹

theorem coeff_skew (x y : Mode r) (z : R) : coeff y x (-z) = -coeff x y z := by
  unfold coeff
  by_cases h : x.1 = y.1
  · rw [ite_eq_left h.symm, ite_eq_left h, Nat.add_comm y.2 x.2, Nat.choose_symm_add, neg_pow z]
    have hs : (-1 : R) ^ x.2 * (-1) ^ (x.2 + y.2 + 1) = -(-1) ^ y.2 := by
      rw [pow_succ, pow_add, ← mul_assoc, ← mul_assoc, ← mul_pow]
      simp
    rw [mul_mul_mul_comm, hs, neg_mul, mul_assoc]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, neg_zero]

theorem fieldKernel_skew (x y : Site F r) : fieldKernel y x = -fieldKernel x y := by
  unfold fieldKernel
  rw [← neg_sub y.1 x.1, inv_neg, coeff_skew]

theorem fieldKernel_self (x : Site F r) : fieldKernel x x = 0 := by
  simp [fieldKernel, coeff, pow_succ]

private theorem geom_inv (u z a : R) (N : ℕ) (hu : u ^ N = 0) :
    (∑ i ∈ range N, (a * u ^ 2 * z) ^ i) * (1 - a * u ^ 2 * z) = 1 := by
  rw [geom_sum_mul_neg, mul_pow, mul_pow, ← pow_mul, pow_eq_zero_of_le (by omega : N ≤ 2 * N) hu,
    mul_zero, zero_mul, sub_zero]

theorem shifted_mul (u z a : R) (N : ℕ) (hu : u ^ N = 0) : shifted u z a N * (1 - a * u ^ 2 * z) = z := by
  rw [shifted, mul_assoc, geom_inv u z a N hu, mul_one]

theorem coeff_shifted (u z a : R) (N : ℕ) (hu : u ^ N = 0) (x y : Mode r) :
    u ^ (2 * x.2 + 1) * coeff x y (shifted u z a N) =
      ∑ f ∈ range N, u ^ (2 * f + 1) * (f.choose x.2 : R) * a ^ (f - x.2) * coeff (x.1, f) y z := by
  by_cases h : x.1 = y.1
  · let G := ∑ i ∈ range N, (a * u ^ 2 * z) ^ i
    let d := x.2 + y.2 + 1
    have hi : (1 - a * u ^ 2 * z) ^ d * G ^ d = 1 := by
      rw [← mul_pow, mul_comm, geom_inv u z a N hu, one_pow]
    let T := ∑ f ∈ range N, u ^ (2 * f + 1) * (f.choose x.2 : R) * (f + y.2).choose y.2 * z ^ (f + y.2 + 1) * a ^ (f - x.2)
    have ht : T * (1 - a * u ^ 2 * z) ^ d = u ^ (2 * x.2 + 1) * ((x.2 + y.2).choose y.2 : R) * z ^ d :=
      kernel_translate u z a N x.2 y.2 hu
    simp only [coeff, ite_eq_left h]
    calc
      _ = (-1) ^ y.2 * ((u ^ (2 * x.2 + 1) * ((x.2 + y.2).choose y.2 : R) * z ^ d) * G ^ d) := by
        unfold shifted G d
        rw [mul_pow]
        ring
      _ = (-1) ^ y.2 * T := by rw [← ht, mul_assoc T, hi, mul_one]
      _ = _ := by
        unfold T
        rw [mul_sum]
        apply sum_congr rfl
        intro f _
        ring
  · simp [coeff, h]

theorem coeff_shift (u z : R) (N : ℕ) (hu : u ^ N = 0) (x y : Mode r) :
    u ^ (2 * x.2 + 1) * coeff x y (shift u z N) =
      ∑ f ∈ range N, (u ^ (2 * f + 1) * (f.choose x.2 : R)) * coeff (x.1, f) y z := by
  simpa only [shift, shifted, one_mul, one_pow, mul_one] using coeff_shifted u z 1 N hu x y

theorem shift_mul (u z : R) (N : ℕ) (hu : u ^ N = 0) : shift u z N * (1 - u ^ 2 * z) = z := by
  simpa only [shift, shifted, one_mul] using shifted_mul u z 1 N hu

theorem shifted_add (u z a b : R) (N : ℕ) (hu : u ^ N = 0) :
    shifted u (shifted u z a N) b N = shifted u z (a + b) N := by
  let z' := shifted u z a N
  have ha : z' * (1 - a * u ^ 2 * z) = z := shifted_mul _ _ _ _ hu
  have hprod : (1 - b * u ^ 2 * z') * (1 - a * u ^ 2 * z) = 1 - (a + b) * u ^ 2 * z := by
    rw [sub_mul, one_mul, mul_assoc (b * u ^ 2), ha]
    ring
  have hab : shifted u z' b N * (1 - (a + b) * u ^ 2 * z) = z := by
    rw [← hprod, ← mul_assoc, shifted_mul _ _ _ _ hu, ha]
  let G := ∑ i ∈ range N, ((a + b) * u ^ 2 * z) ^ i
  change shifted u z' b N = z * G
  rw [← hab, mul_assoc, mul_comm (1 - _) G, geom_inv u z (a + b) N hu, mul_one]

end OAI.LinearAlgebra.MatrixExponent.Sphere
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Sphere

open Finset Polynomial

variable {F A B : Type*} [Field F] [Fintype A]

theorem span_of_separates (v : B → A → F)
    (h : ∀ c : A → F, (∀ b, ∑ i, c i * v b i = 0) → c = 0) :
    Submodule.span F (Set.range v) = ⊤ := by
  classical
  by_contra hn
  obtain ⟨φ, hφ, hz⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hn)
    inferInstance
  let c i := φ (Pi.basisFun F A i)
  have he (x : A → F) : ∑ i, c i * x i = φ x := by
    conv_rhs => rw [← (Pi.basisFun F A).sum_repr x, map_sum]
    simp only [map_smul, Pi.basisFun_repr, smul_eq_mul, mul_comm, c]
  have hc : c = 0 := h c fun b => by
    rw [he, ← Submodule.mem_bot F, ← hz]
    exact ⟨v b, Submodule.subset_span ⟨b, rfl⟩, rfl⟩
  apply hφ
  apply LinearMap.ext
  intro x
  simp [← he, hc]

theorem cauchy_span_degrees [Fintype B] (a : A ↪ F × ℕ) (z : B ↪ F)
    (V : Finset F) (q : F → ℕ) (hV : ∀ i, (a i).1 ∈ V) (ha : ∀ i, (a i).2 < q (a i).1)
    (hz : ∀ j i, z j ≠ (a i).1) (hcard : (∑ x ∈ V, q x) ≤ Fintype.card B) :
    Submodule.span F (Set.range (fun j i => (z j - (a i).1)⁻¹ ^ ((a i).2 + 1))) = ⊤ := by
  classical
  apply span_of_separates
  intro c hc
  by_contra hne
  let s := univ.filter fun i => c i ≠ 0
  have hs : s.Nonempty := by
    contrapose! hne
    funext i
    have : i ∉ s := by rw [hne]; simp
    simpa [s] using this
  obtain ⟨i, hi, hmax⟩ := s.exists_max_image (fun t => (a t).2) hs
  let d := Function.update q (a i).1 ((a i).2 + 1)
  have hdi : d (a i).1 = (a i).2 + 1 := Function.update_self _ _ _
  have hdq (x : F) : d x ≤ q x := by
    by_cases h : x = (a i).1
    · subst x; rw [hdi]; exact ha i
    · simp [d, h]
  let m j := d (a j).1 - ((a j).2 + 1)
  have hm (j : A) (hj : j ∈ s) : (a j).2 + 1 + m j = d (a j).1 := by
    apply Nat.add_sub_of_le
    by_cases h : (a j).1 = (a i).1
    · rw [h, hdi]; exact Nat.succ_le_succ (hmax j hj)
    · rw [show d (a j).1 = q (a j).1 from Function.update_of_ne h _ _]; exact ha j
  let p (j : A) := C (c j) * (X - C (a j).1) ^ (m j) *
    ∏ x ∈ V.erase (a j).1, (X - C x) ^ d x
  let P := ∑ j ∈ s, p j
  have hdeg (x : F) (k : ℕ) : ((X - C x) ^ k).natDegree = k := by
    rw [Polynomial.natDegree_pow, natDegree_X_sub_C, mul_one]
  have hpdeg (j : A) (hj : j ∈ s) : (p j).natDegree < ∑ x ∈ V, q x := calc
    _ ≤ m j + ∑ x ∈ V.erase (a j).1, d x := by
      apply natDegree_mul_le.trans
      apply Nat.add_le_add
      · exact (natDegree_C_mul_le _ _).trans_eq (hdeg _ _)
      · refine (natDegree_prod_le _ _).trans_eq ?_
        simp only [hdeg]
    _ < ∑ x ∈ V, d x := by
      rw [← add_sum_erase V d (hV j)]
      have := hm j hj
      omega
    _ ≤ _ := sum_le_sum fun x _ => hdq x
  have hd : P.natDegree < ∑ x ∈ V, q x := by
    have hb : P.natDegree ≤ (∑ x ∈ V, q x) - 1 :=
      natDegree_sum_le_of_forall_le _ _ (fun j hj => Nat.le_sub_one_of_lt (hpdeg j hj))
    have := hpdeg i hi
    omega
  have ev (x : F) (j : A) :
      (p j).eval x = c j * (x - (a j).1) ^ (m j) *
        ∏ y ∈ V.erase (a j).1, (x - y) ^ d y := by
    simp [p, eval_prod]
  have he (b : B) : P.eval (z b) = 0 := by
    have hc' : ∑ j ∈ s, c j * (z b - (a j).1)⁻¹ ^ ((a j).2 + 1) = 0 := by
      rw [← hc b]
      apply sum_subset (subset_univ _)
      intro j _ hj
      have : c j = 0 := by simpa [s] using hj
      simp [this]
    rw [show P = ∑ j ∈ s, p j from rfl, eval_finsetSum]
    calc
      _ = (∑ j ∈ s, c j * (z b - (a j).1)⁻¹ ^ ((a j).2 + 1)) *
          ∏ x ∈ V, (z b - x) ^ d x := by
        rw [sum_mul]
        apply sum_congr rfl
        intro j hj
        have hp : (z b - (a j).1) ^ d (a j).1 =
            (z b - (a j).1) ^ ((a j).2 + 1) * (z b - (a j).1) ^ (m j) := by
          rw [← pow_add, hm j hj]
        rw [ev, ← mul_prod_erase V (fun x => (z b - x) ^ d x) (hV j), hp, inv_pow]
        simp only [mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ (sub_ne_zero.mpr (hz b j)))]
      _ = 0 := by rw [hc', zero_mul]
  have hp := eq_zero_of_natDegree_lt_card_of_eval_eq_zero P z.injective he (hd.trans_le hcard)
  have hv : P.eval (a i).1 = (p i).eval (a i).1 := by
    rw [show P = ∑ j ∈ s, p j from rfl, eval_finsetSum]
    apply sum_eq_single_of_mem i hi
    intro j hj hji
    rw [ev]
    by_cases h : (a j).1 = (a i).1
    · have hn : (a j).2 ≠ (a i).2 := fun he => hji (a.injective (Prod.ext h he))
      have hmj : m j ≠ 0 := by have := hm j hj; rw [h, hdi] at this; omega
      simp [h, hmj]
    · rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm h, hV i⟩) (by simp [hdi]), mul_zero]
  have hn : (p i).eval (a i).1 ≠ 0 := by
    rw [ev, show m i = 0 by simp [m, hdi], pow_zero, mul_one]
    refine mul_ne_zero (mem_filter.mp hi).2 (prod_ne_zero_iff.mpr ?_)
    intro x hx
    exact pow_ne_zero _ (sub_ne_zero.mpr (mem_erase.mp hx).1.symm)
  exact hn (by rw [← hv, hp, eval_zero])

theorem cauchy_span [Fintype B] (a : A ↪ F × ℕ) (z : B ↪ F) (q : ℕ)
    (ha : ∀ i, (a i).2 < q) (hz : ∀ j i, z j ≠ (a i).1)
    (hcard : (1 + Fintype.card A) * q < Fintype.card B) :
    Submodule.span F (Set.range (fun j i => (z j - (a i).1)⁻¹ ^ ((a i).2 + 1))) = ⊤ := by
  classical
  let V := univ.image (fun i => (a i).1)
  apply cauchy_span_degrees a z V (fun _ => q) (fun j => mem_image_of_mem _ (mem_univ j)) ha hz
  simp only [sum_const, Nat.nsmul_eq_mul]
  exact (Nat.mul_le_mul_right q (card_image_le.trans (Nat.le_add_left _ _))).trans hcard.le

end OAI.LinearAlgebra.MatrixExponent.Sphere
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Routing

open scoped BigOperators

def Comparison (Y : Type*) [MetricSpace Y] : Prop :=
  ∀ (x y : Y) (t : ℝ), 0 ≤ t → t ≤ 1 →
    ∃ m : Y, dist x m = t * dist x y ∧
      ∀ z, dist m z ^ 2 ≤
        (1 - t) * dist x z ^ 2 + t * dist y z ^ 2 - t * (1 - t) * dist x y ^ 2

def Bary {Y A : Type*} [MetricSpace Y] [Fintype A] (x : A → Y) (o : Y) : Prop :=
  ∀ z, (𝔼 i, dist o (x i) ^ 2) + dist o z ^ 2 ≤ (𝔼 i, dist z (x i) ^ 2)

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open UniformSpace

abbrev Fraction := ↥(Set.Icc (0 : ℝ) 1)

def Along {Y : Type*} [PseudoMetricSpace Y] (u : Fraction) (x y m : Y) : Prop :=
  ∀ z, dist m z ^ 2 ≤ (1 - u.val) * dist x z ^ 2 + u.val * dist y z ^ 2 -
    u.val * (1 - u.val) * dist x y ^ 2

section
variable {Y : Type*} [PseudoMetricSpace Y] {u : Fraction} {x y m x' y' m' : Y}

def Fraction.rev (u : Fraction) : Fraction :=
  ⟨1 - u.val, sub_nonneg.mpr u.2.2, sub_le_self _ u.2.1⟩

theorem Along.rev (h : Along u x y m) : Along u.rev y x m := by
  intro z
  rw [dist_comm y x]
  change dist m z ^ 2 ≤ (1 - (1 - u.val)) * dist y z ^ 2 + (1 - u.val) * dist x z ^ 2 -
    (1 - u.val) * (1 - (1 - u.val)) * dist x y ^ 2
  linarith only [h z]

private theorem Along.dist_le (h : Along u x y m) : dist x m ≤ u.val * dist x y := by
  have hh := h x
  rw [dist_self, dist_comm m x, dist_comm y x] at hh
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg u.2.1 dist_nonneg)).mp
  linarith only [hh]

theorem Along.start (h : Along u x y m) : dist x m = u.val * dist x y := by
  have hh := h.rev.dist_le
  change dist y m ≤ (1 - u.val) * dist y x at hh
  rw [dist_comm y m, dist_comm y x] at hh
  linarith [h.dist_le, dist_triangle x m y]

theorem Along.dist_right (h : Along u x y m) (h' : Along u x y' m') :
    dist m m' ≤ u.val * dist y y' := by
  have h₁ := h m'
  rw [h'.start, dist_comm y m'] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (h' y) u.2.1
  rw [dist_comm y' y] at h₂
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg u.2.1 dist_nonneg)).mp
  linarith only [h₁, h₂]

theorem uniformContinuous_along (f : Y → Y → Y) (hf : ∀ x y, Along u x y (f x y)) :
    UniformContinuous₂ f := by
  apply LipschitzWith.uniformContinuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  rintro ⟨x, y⟩ ⟨z, w⟩
  have h₁ := (hf x y).rev.dist_right (hf z y).rev
  have h₂ := (hf z y).dist_right (hf z w)
  have h₃ := mul_le_mul_of_nonneg_left (le_max_left (dist x z) (dist y w)) u.rev.2.1
  have h₄ := mul_le_mul_of_nonneg_left (le_max_right (dist x z) (dist y w)) u.2.1
  change dist (f x y) (f z w) ≤ 1 * max (dist x z) (dist y w)
  dsimp only [Fraction.rev] at h₁ h₃
  linarith only [h₁, h₂, h₃, h₄, dist_triangle (f x y) (f z y) (f z w)]
end

variable {Y : Type*} [MetricSpace Y] (C : Comparison Y)

def Comparison.seg (u : Fraction) (x y : Y) : Y := (C x y u u.2.1 u.2.2).choose

theorem Comparison.along (u : Fraction) (x y : Y) : Along u x y (C.seg u x y) :=
  (C x y u u.2.1 u.2.2).choose_spec.2

theorem Along.unique {u : Fraction} {x y m m' : Y}
    (h : Along u x y m) (h' : Along u x y m') : m = m' := by
  have hh := h.dist_right h'
  simpa using hh

inductive Term (G : Type*) where
  | mark (g : G)
  | seg (u : Fraction) (a b : Term G)

namespace Term
variable {G : Type*}

def eval (x : G → Y) : Term G → Y
  | .mark g => x g
  | .seg u a b => C.seg u (eval x a) (eval x b)

def map {G' : Type*} (f : G → G') : Term G → Term G'
  | .mark g => .mark (f g)
  | .seg u a b => .seg u (map f a) (map f b)

instance [Group G] : MulAction G (Term G) where
  smul g := map (g * ·)
  one_smul t := by
    change map (1 * ·) t = t
    induction t with
    | mark => simp [map]
    | seg u a b ha hb => exact congrArg₂ (seg u) ha hb
  mul_smul g h t := by
    change map (g * h * ·) t = map (g * ·) (map (h * ·) t)
    induction t with
    | mark => simp [map, mul_assoc]
    | seg u a b ha hb => exact congrArg₂ (seg u) ha hb

end Term
end OAI.LinearAlgebra.MatrixExponent.Routing
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Equiv

variable {A B : Type*} [Fintype A]

private lemma stays_inside (g : Perm (A × B)) (s : Finset B)
    (hg : ∀ a b, b ∉ s → (g (a, b)).2 = b) (a : A) (b : B) (hb : b ∈ s) :
    (g (a, b)).2 ∈ s := by
  by_contra h
  let c := (g (a, b)).2
  have inj : Function.Injective (fun x => (g (x, c)).1) := by
    intro x y hxy
    exact congrArg Prod.fst (g.injective (Prod.ext hxy ((hg x c h).trans (hg y c h).symm)))
  obtain ⟨x, hx⟩ := inj.bijective_of_finite.2 (g (a, b)).1
  have he : (x, c) = (a, b) := g.injective (Prod.ext hx (hg x c h))
  have : c = b := congrArg Prod.snd he
  exact h (show c ∈ s from this.symm ▸ hb)

private lemma matching (g : Perm (A × B)) (s : Finset B) (hs : s.Nonempty)
    (hg : ∀ a b, b ∉ s → (g (a, b)).2 = b) :
    ∃ p : Perm A, ∀ a, ∃ b ∈ s, (g (a, b)).1 = p a := by
  classical
  let N (a : A) := s.image fun b => (g (a, b)).1
  have hall (t : Finset A) : t.card ≤ (t.biUnion N).card := by
    have maps : Set.MapsTo g (↑(t ×ˢ s)) (↑(t.biUnion N ×ˢ s)) := by
      rintro ⟨a, b⟩ hab
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      exact Finset.mem_product.mpr
        ⟨Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩,
         stays_inside g s hg a b hb⟩
    have h := Finset.card_le_card_of_injOn g maps g.injective.injOn
    simp only [Finset.card_product] at h
    exact Nat.le_of_mul_le_mul_right h hs.card_pos
  obtain ⟨f, hf, hm⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  exact ⟨Equiv.ofBijective f hf.bijective_of_finite, fun a => Finset.mem_image.mp (hm a)⟩

theorem perm_factor [Fintype B] (g : Perm (A × B)) :
    ∃ u v w : Perm (A × B),
      (∀ p, (u p).1 = p.1) ∧ (∀ p, (v p).2 = p.2) ∧ (∀ p, (w p).1 = p.1) ∧
      g = u * v * w := by
  classical
  suffices ∀ (s : Finset B) (g : Perm (A × B)), (∀ a b, b ∉ s → (g (a, b)).2 = b) →
      ∃ u v w : Perm (A × B),
        (∀ p, (u p).1 = p.1) ∧ (∀ p, (v p).2 = p.2) ∧ (∀ p, (w p).1 = p.1) ∧
        g = u * v * w from this Finset.univ g (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro g hg
    exact ⟨1, g, 1, fun _ => rfl, fun p => hg _ _ (by simp), fun _ => rfl, by simp⟩
  | @insert b s hb ih =>
    intro g hg
    obtain ⟨p, hp⟩ := matching g (insert b s) ⟨b, by simp⟩ hg
    choose x hx he using hp
    let y (a : A) := (g (p.symm a, x (p.symm a))).2
    have hy (a : A) : y a ∈ insert b s := stays_inside g _ hg _ _ (hx _)
    let X := prodCongrRight fun a => swap b (x a)
    let Y := prodCongrRight fun a => swap b (y a)
    have ht (a : A) (c : B) (hc : c ∉ s) : ((Y * g * X) (a, c)).2 = c := by
      by_cases heq : c = b
      · subst c
        have ht : g (a, x a) = (p a, y (p a)) := Prod.ext (he a) (by simp [y])
        simp [X, Y, Perm.mul_apply, ht]
      · have h : c ∉ insert b s := by simp [heq, hc]
        have xne : c ≠ x a := fun e => h (e.symm ▸ hx a)
        have yne (j : A) : c ≠ y j := fun e => h (e.symm ▸ hy j)
        change (Y (g (a, swap b (x a) c))).2 = c
        rw [swap_apply_of_ne_of_ne heq xne]
        change swap b (y (g (a, c)).1) (g (a, c)).2 = c
        rw [hg a c h, swap_apply_of_ne_of_ne heq (yne _)]
    obtain ⟨u, v, w, hu, hv, hw, he⟩ := ih (Y * g * X) ht
    refine ⟨Y⁻¹ * u, v, w * X⁻¹, hu, hv, fun z => hw (X⁻¹ z), ?_⟩
    calc
      g = Y⁻¹ * (Y * g * X) * X⁻¹ := by simp [mul_assoc]
      _ = (Y⁻¹ * u) * v * (w * X⁻¹) := by rw [he]; simp [mul_assoc]

end OAI.LinearAlgebra.MatrixExponent.Routing
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Routing

open scoped BigOperators Topology
open Filter

variable {Y : Type*} [MetricSpace Y]

theorem minimize [CompleteSpace Y] {I : Type*} [Nonempty I]
    (f : I → Y → ℝ) (hc : ∀ i, Continuous (f i)) (hn : ∀ i z, 0 ≤ f i z)
    (hb : ∃ (a : ℝ) (z : Y), ∀ i, f i z ≤ a)
    (hv : ∀ (x y : Y) (t : ℝ), 0 ≤ t → t ≤ 1 → ∃ m, ∀ i,
      f i m ≤ (1 - t) * f i x + t * f i y - t * (1 - t) * dist x y ^ 2) :
    ∃ (o : Y) (a : ℝ), (∀ i, f i o ≤ a) ∧
      ∀ (z : Y) (b : ℝ), (∀ i, f i z ≤ b) → a + dist o z ^ 2 ≤ b := by
  let S := {a : ℝ | ∃ z, ∀ i, f i z ≤ a}
  have hbelow : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro b ⟨z, hz⟩
    exact (hn (Classical.arbitrary I) z).trans (hz _)
  let a := sInf S
  have hmin (z : Y) (b : ℝ) (h : ∀ i, f i z ≤ b) : a ≤ b :=
    csInf_le hbelow ⟨z, h⟩
  obtain ⟨u, hu, hlim, hS⟩ := exists_seq_tendsto_sInf (show S.Nonempty from hb) hbelow
  choose x hx using hS
  have hxu : CauchySeq x := by
    refine cauchySeq_of_le_tendsto_0' (fun n => Real.sqrt (4 * (u n - a))) ?_ ?_
    · intro n k hnk
      obtain ⟨m, hm⟩ := hv (x n) (x k) (1 / 2) (by norm_num) (by norm_num)
      have h : a ≤ u n - dist (x n) (x k) ^ 2 / 4 := by
        apply hmin m
        intro i
        linarith [hm i, hx n i, hx k i, hu hnk]
      exact Real.le_sqrt_of_sq_le (by linarith)
    · have ha : Tendsto u atTop (𝓝 a) := hlim
      simpa using ((ha.sub_const a).const_mul 4).sqrt
  obtain ⟨o, ho⟩ := cauchySeq_tendsto_of_complete hxu
  have hfo (i : I) : f i o ≤ a :=
    le_of_tendsto_of_tendsto' ((hc i).tendsto o |>.comp ho) hlim (fun n => hx n i)
  refine ⟨o, a, hfo, ?_⟩
  intro z b hz
  have hab := hmin z b hz
  by_contra! bad
  have hd : 0 < dist o z ^ 2 := by linarith
  let t := (a + dist o z ^ 2 - b) / (2 * dist o z ^ 2)
  have hpos : 0 < t := div_pos (sub_pos.mpr bad) (by positivity)
  have hle : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have he : t * (2 * dist o z ^ 2) = a + dist o z ^ 2 - b :=
    div_mul_cancel₀ _ (by positivity)
  obtain ⟨m, hm⟩ := hv o z t hpos.le hle
  have hh : a ≤ (1 - t) * a + t * b - t * (1 - t) * dist o z ^ 2 := by
    apply hmin m
    intro i
    refine (hm i).trans ?_
    gcongr
    · exact hfo i
    · exact hz i
  have : 0 < t * (a + dist o z ^ 2 - b - t * dist o z ^ 2) :=
    mul_pos hpos (by linarith)
  linarith

theorem Comparison.bary [CompleteSpace Y] (h : Comparison Y)
    {A : Type*} [Fintype A] [Nonempty A] (x : A → Y) : ∃ o, Bary x o := by
  let f (_ : Unit) (z : Y) := 𝔼 i, dist z (x i) ^ 2
  have hc (i : Unit) : Continuous (f i) := by
    simp only [f, Fintype.expect_eq_sum_div_card]
    fun_prop
  have hn (i : Unit) (z : Y) : 0 ≤ f i z :=
    Finset.expect_nonneg fun _ _ => sq_nonneg _
  let z := x (Classical.arbitrary A)
  obtain ⟨o, a, ha, ho⟩ := minimize f hc hn ⟨f () z, z, fun _ => le_rfl⟩ (by
    intro u v t ht ht'
    obtain ⟨m, _, hm⟩ := h u v t ht ht'
    refine ⟨m, fun _ => ?_⟩
    have he := Finset.expect_le_expect (s := Finset.univ) fun i _ => hm (x i)
    simpa only [Finset.expect_sub_distrib, Finset.expect_add_distrib, ← Finset.mul_expect,
      Fintype.expect_const] using he)
  exact ⟨o, fun y => (add_le_add_left (ha ()) _).trans (ho y (f () y) fun _ => le_rfl)⟩

variable {G : Type*} [Group G] [MulAction G Y] [IsIsometricSMul G Y]

theorem Bary.fixed {A : Type*} [Fintype A] {x : A → Y} {o : Y}
    (h : Bary x o) {g : G} (hx : ∀ i, g • x i = x i) : g • o = o := by
  have hd (i : A) : dist (g • o) (x i) = dist o (x i) := by
    rw [← hx i, dist_smul, hx]
  have hv := h (g • o)
  simp_rw [hd] at hv
  exact (dist_eq_zero.mp (by nlinarith : dist o (g • o) = 0)).symm

theorem Comparison.orbit [CompleteSpace Y] (h : Comparison Y) (K : Subgroup G)
    (x : Y) (R : ℝ) (hb : ∀ g ∈ K, dist x (g • x) ^ 2 ≤ R) :
    ∃ o, (∀ g ∈ K, g • o = o) ∧ 2 * dist x o ^ 2 ≤ R := by
  let f (g : K) (y : Y) := dist y ((g : G) • x) ^ 2
  obtain ⟨o, a, ha, ho⟩ := minimize f (fun _ => by unfold f; fun_prop)
    (fun _ _ => sq_nonneg _) ⟨R, x, fun g => hb g g.property⟩ (by
      intro u v t ht ht'
      obtain ⟨m, _, hm⟩ := h u v t ht ht'
      exact ⟨m, fun g => hm _⟩)
  refine ⟨o, ?_, ?_⟩
  · intro g hg
    have hk : ∀ i, f i (g • o) ≤ a := by
      intro i
      have hh := ha ⟨g⁻¹ * i, K.mul_mem (K.inv_mem hg) i.property⟩
      change dist o ((g⁻¹ * i.val) • x) ^ 2 ≤ a at hh
      rw [← dist_smul g, ← mul_smul, mul_inv_cancel_left] at hh
      exact hh
    have := ho (g • o) a hk
    exact (dist_eq_zero.mp (by nlinarith : dist o (g • o) = 0)).symm
  · have hrad : dist o x ^ 2 ≤ a := by simpa [f] using ha 1
    rw [dist_comm]
    linarith [ho x R fun g => hb g g.property]

end OAI.LinearAlgebra.MatrixExponent.Routing
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Routing

def Bridges {G : Type*} [Group G] (H K : Subgroup G) {d : ℕ} (e f : Fin d → G) : Prop :=
  ∀ g ∈ K, ∃ v w : G,
    (∀ i, (e i)⁻¹ * (v * e i) ∈ H) ∧
    (∀ i, (g * e i)⁻¹ * (w * e i) ∈ H) ∧
    (∀ i, (v * f i)⁻¹ * (w * f i) ∈ H)

end OAI.LinearAlgebra.MatrixExponent.Routing
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Routing

theorem bridges_of_factor {G : Type*} [Group G] (H K : Subgroup G) {d : ℕ}
    (e f : Fin d → G)
    (factor : ∀ g ∈ K, ∃ u v w : G, g = u * v * w ∧
      (∀ i, (e i)⁻¹ * (u * e i) ∈ H) ∧ (∀ i, (f i)⁻¹ * (v * f i) ∈ H) ∧
      (∀ i, (e i)⁻¹ * (w * e i) ∈ H)) :
    Bridges H K e f := by
  intro g hg
  obtain ⟨u, v, w, rfl, hu, hv, hw⟩ := factor g hg
  refine ⟨u, u * v, hu, ?_, ?_⟩
  · intro i
    simpa [mul_inv_rev, mul_assoc] using H.inv_mem (hw i)
  · intro i
    simpa [mul_inv_rev, mul_assoc] using hv i

variable {J : Type} {X C : J → Type}

def preserving (name : ∀ i, X i → C i) : Subgroup (∀ i, Equiv.Perm (X i)) where
  carrier := {g | ∀ i x, name i (g i x) = name i x}
  one_mem' := fun _ _ => rfl
  mul_mem' hg hh := fun i x => (hg i _).trans (hh i x)
  inv_mem' {g} hg := fun i x => by simpa using (hg i ((g i).symm x)).symm

theorem factor_in_fibers {X C A B : Type} [Fintype A] [Fintype B]
    (s : X ≃ C × (A × B)) (g : Equiv.Perm X) (hg : ∀ x, (s (g x)).1 = (s x).1) :
    ∃ u v w : Equiv.Perm X, g = u * v * w ∧
      (∀ x, (s (u x)).1 = (s x).1 ∧ (s (u x)).2.1 = (s x).2.1) ∧
      (∀ x, (s (v x)).1 = (s x).1 ∧ (s (v x)).2.2 = (s x).2.2) ∧
      (∀ x, (s (w x)).1 = (s x).1 ∧ (s (w x)).2.1 = (s x).2.1) := by
  let r := s.permCongr g
  have hr (c : C) (p : A × B) : (r (c, p)).1 = c := by simp [r, hg]
  let φ (c : C) (p : A × B) := (r (c, p)).2
  have hi (c : C) : Function.Injective (φ c) := by
    intro x y h
    exact congrArg Prod.snd (r.injective (Prod.ext ((hr c x).trans (hr c y).symm) h))
  let ψ (c : C) := Equiv.ofBijective (φ c) ⟨hi c, Finite.surjective_of_injective (hi c)⟩
  choose u v w hu hv hw he using fun c => perm_factor (ψ c)
  let lift (t : C → Equiv.Perm (A × B)) := s.symm.permCongr (Equiv.prodCongrRight t)
  have hl (t : C → Equiv.Perm (A × B)) (x : X) :
      s (lift t x) = ((s x).1, t (s x).1 (s x).2) := by
    simp [lift, Equiv.prodCongrRight]
  refine ⟨lift u, lift v, lift w, ?_, ?_, ?_, ?_⟩
  · apply Equiv.ext
    intro x
    apply s.injective
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hl, hl, hl]
    refine Prod.ext (hg x) ?_
    have hx := DFunLike.congr_fun (he (s x).1) (s x).2
    simpa [ψ, φ, r] using hx
  · intro x; rw [hl]; exact ⟨rfl, hu _ _⟩
  · intro x; rw [hl]; exact ⟨rfl, hv _ _⟩
  · intro x; rw [hl]; exact ⟨rfl, hw _ _⟩

structure PermSystem (X : J → Type) (G : Type) [Group G] where
  World : Type
  read : World → G →* (∀ j, Equiv.Perm (X j))
  fixed : (∀ j, Equiv.Perm (X j)) → G
  read_fixed : ∀ t a, read t (fixed a) = a
  factor : ∀ {C A B : J → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (s : ∀ i, X i ≃ C i × (A i × B i)) (g : G),
    (∀ t i x, (s i (read t g i x)).1 = (s i x).1) →
    ∃ u v w : G, g = u * v * w ∧
      (∀ t i x, (s i (read t u i x)).1 = (s i x).1 ∧ (s i (read t u i x)).2.1 = (s i x).2.1) ∧
      (∀ t i x, (s i (read t v i x)).1 = (s i x).1 ∧ (s i (read t v i x)).2.2 = (s i x).2.2) ∧
      (∀ t i x, (s i (read t w i x)).1 = (s i x).1 ∧ (s i (read t w i x)).2.1 = (s i x).2.1)

namespace PermSystem
variable {G : Type} [Group G] (M : PermSystem X G)

def pull (H : Subgroup (∀ i, Equiv.Perm (X i))) : Subgroup G where
  carrier := {g | ∀ t, M.read t g ∈ H}
  one_mem' := by simp
  mul_mem' ha hb t := by rw [map_mul]; exact H.mul_mem (ha t) (hb t)
  inv_mem' ha t := by rw [map_inv]; exact H.inv_mem (ha t)

theorem pull_mono {H K : Subgroup (∀ i, Equiv.Perm (X i))} (h : H ≤ K) :
    M.pull H ≤ M.pull K := fun _ hg t => h (hg t)

def full (X : J → Type) : PermSystem X (∀ i, Equiv.Perm (X i)) where
  World := Unit
  read _ := MonoidHom.id _
  fixed := id
  read_fixed _ _ := rfl
  factor s g h := by
    choose u v w he hu hv hw using fun i => factor_in_fibers (s i) (g i) (h () i)
    exact ⟨u, v, w, funext he, fun _ => hu, fun _ => hv, fun _ => hw⟩

@[simp] theorem full_pull (H : Subgroup (∀ i, Equiv.Perm (X i))) : (full X).pull H = H :=
  le_antisymm (fun _ hg => hg ()) (fun _ hg _ => hg)

theorem bridges_of_product {Y A B : J → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (base : ∀ i, X i → C i) (name : ∀ i, X i → Y i)
    {d : ℕ} (e f : Fin d → ∀ i, Equiv.Perm (X i)) (s : ∀ i, X i ≃ C i × (A i × B i))
    (hs : ∀ i x, (s i x).1 = base i x)
    (he : ∀ j i x y, (s i x).1 = (s i y).1 → (s i x).2.1 = (s i y).2.1 →
      name i ((e j i).symm x) = name i ((e j i).symm y))
    (hf : ∀ j i x y, (s i x).1 = (s i y).1 → (s i x).2.2 = (s i y).2.2 →
      name i ((f j i).symm x) = name i ((f j i).symm y)) :
    Bridges (M.pull (preserving name)) (M.pull (preserving base)) (M.fixed ∘ e) (M.fixed ∘ f) := by
  apply bridges_of_factor
  intro g hg
  have hg' (t : M.World) (i : J) (x : X i) : (s i (M.read t g i x)).1 = (s i x).1 := by
    rw [hs, hs, hg t]
  obtain ⟨u, v, w, heq, hu, hv, hw⟩ := M.factor s g hg'
  refine ⟨u, v, w, heq, ?_, ?_, ?_⟩
  · intro j t
    simp only [map_inv, map_mul, Function.comp_apply, read_fixed]
    intro i x
    simpa using he j i _ _ (hu t i (e j i x)).1 (hu t i (e j i x)).2
  · intro j t
    simp only [map_inv, map_mul, Function.comp_apply, read_fixed]
    intro i x
    simpa using hf j i _ _ (hv t i (f j i x)).1 (hv t i (f j i x)).2
  · intro j t
    simp only [map_inv, map_mul, Function.comp_apply, read_fixed]
    intro i x
    simpa using he j i _ _ (hw t i (e j i x)).1 (hw t i (e j i x)).2

end PermSystem
end OAI.LinearAlgebra.MatrixExponent.Routing
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Routing

open scoped BigOperators Classical

variable {Y A B D E G : Type*} [MetricSpace Y]

def Incidence (Y : Type*) [MetricSpace Y] [Fintype E] [Fintype A]
    (p : E → A) (l : E → B) : Prop :=
  ∀ (x : A → Y) (y : B → Y) (o : Y), Bary x o →
    9 * (∑ i, (dist o (x (p i)) ^ 2 + dist o (y (l i)) ^ 2)) ≤
      10 * ∑ i, dist (x (p i)) (y (l i)) ^ 2

theorem Incidence.estimate [Fintype E] [Nonempty E] [Fintype A]
    {p : E → A} {l : E → B} (h : Incidence Y p l)
    {x : A → Y} (y : B → Y) {o : Y} (ho : Bary x o) :
    9 * ((𝔼 i, dist o (x (p i)) ^ 2) + (𝔼 i, dist o (y (l i)) ^ 2)) ≤
      10 * (𝔼 i, dist (x (p i)) (y (l i)) ^ 2) := by
  rw [← Finset.expect_add_distrib]
  simp only [Fintype.expect_eq_sum_div_card, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h x y o ho) (by positivity)

theorem expect_pair [Fintype A] [Fintype B] (f : A × B → ℝ) :
    (𝔼 p, f p) = 𝔼 i, 𝔼 j, f (i, j) := by
  rw [← Finset.univ_product_univ, Finset.expect_product]

theorem dist_sq_triangle (x y z : Y) :
    dist x z ^ 2 ≤ 2 * dist x y ^ 2 + 2 * dist y z ^ 2 := by
  have h := pow_le_pow_left₀ dist_nonneg (dist_triangle x y z) 2
  nlinarith only [h, sq_nonneg (dist x y - dist y z)]

variable [Group G] [MulAction G Y] [IsIsometricSMul G Y]

def Fixes (K : Subgroup G) (x : Y) : Prop := ∀ g ∈ K, g • x = x

omit [MetricSpace Y] [IsIsometricSMul G Y] in
private theorem Fixes.coset {K : Subgroup G} {x : Y} (hx : Fixes K x)
    {g h : G} (he : g⁻¹ * h ∈ K) : h • x = g • x := by
  rw [← mul_inv_cancel_left g h, mul_smul, hx _ he]

private theorem pair_displacement {H K : Subgroup G} {x : Y} (hx : Fixes H x)
    {a b : G} (ha : a ∈ K)
    (hp : Bridges H K (fun _ : Fin 1 => a) (fun _ => b)) {g : G} (hg : g ∈ K) :
    dist x (g • x) ≤ 2 * dist (a • x) (b • x) := by
  obtain ⟨v, w, hv, hw, hb⟩ := hp (a * g * a⁻¹) (K.mul_mem (K.mul_mem ha hg) (K.inv_mem ha))
  have h₁ : v • (a • x) = a • x := by simpa [mul_smul] using hx.coset (hv 0)
  have h₂ : w • (a • x) = a • (g • x) := by simpa [mul_smul] using hx.coset (hw 0)
  have h₃ : w • (b • x) = v • (b • x) := by simpa [mul_smul] using hx.coset (hb 0)
  calc
    dist x (g • x) = dist (v • (a • x)) (w • (a • x)) := by rw [h₁, h₂, dist_smul]
    _ ≤ dist (v • (a • x)) (v • (b • x)) + dist (w • (b • x)) (w • (a • x)) := by
      rw [h₃]
      exact dist_triangle _ _ _
    _ = _ := by rw [dist_smul, dist_smul, dist_comm (b • x), two_mul]

structure PlaneAction [Fintype A] (H K : Subgroup G) (L : D → Subgroup G)
    (l : A × D → B) (σ : A → G) : Prop where
  mem : ∀ a, σ a ∈ K
  projects : ∀ a a' d d', l (a, d) = l (a', d') →
    d = d' ∧ (σ a)⁻¹ * σ a' ∈ L d
  half : Fintype.card (A × A) ≤ 2 * (Finset.univ.filter fun p : A × A =>
    Bridges H K (fun _ : Fin 1 => σ p.1) (fun _ => σ p.2)).card

private theorem half_bound [Fintype E] [Nonempty E] (s : Finset E) (f : E → ℝ) (v : ℝ)
    (hv : 0 ≤ v) (hf : ∀ e, 0 ≤ f e) (hs : Fintype.card E ≤ 2 * s.card)
    (h : ∀ e ∈ s, v ≤ f e) : v ≤ 2 * (𝔼 e, f e) := by
  have hm : (s.card : ℝ) * v ≤ ∑ e : E, f e := by
    calc
      _ = ∑ _ ∈ s, v := by simp
      _ ≤ ∑ e ∈ s, f e := Finset.sum_le_sum h
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun i _ _ => hf i)
  rw [← Fintype.card_mul_expect] at hm
  have hs' : (Fintype.card E : ℝ) ≤ 2 * s.card := by exact_mod_cast hs
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card E : ℝ) by positivity)
  linarith only [hm, mul_le_mul_of_nonneg_right hs' hv]

variable [Fintype A] [Nonempty A] {H K : Subgroup G} {L : D → Subgroup G}
  {l : A × D → B} {σ : A → G}

private theorem PlaneAction.orbit_bound (h : PlaneAction H K L l σ) {x : Y}
    (hx : Fixes H x) (o : Y) (g : G) (hg : g ∈ K) :
    dist x (g • x) ^ 2 ≤ 32 * (𝔼 i, dist o (σ i • x) ^ 2) := by
  let f (e : A × A) := 8 * dist o (σ e.1 • x) ^ 2 + 8 * dist o (σ e.2 • x) ^ 2
  have hb : dist x (g • x) ^ 2 ≤ 2 * (𝔼 e, f e) := by
    refine half_bound _ f _ (sq_nonneg _) (fun _ => by unfold f; positivity) h.half ?_
    intro e he
    have ht := dist_sq_triangle (σ e.1 • x) o (σ e.2 • x)
    rw [dist_comm (σ e.1 • x) o] at ht
    have hd := pair_displacement hx (h.mem _) (Finset.mem_filter.mp he).2 hg
    dsimp only [f]
    linarith only [ht, pow_le_pow_left₀ dist_nonneg hd 2]
  rw [expect_pair] at hb
  simp only [f, Finset.expect_add_distrib, ← Finset.mul_expect, Fintype.expect_const] at hb
  linarith

theorem PlaneAction.fixed [Fintype D] [Nonempty D] [CompleteSpace Y]
    (h : PlaneAction H K L l σ) (C : Comparison Y) (hi : Incidence Y Prod.fst l)
    {x : Y} (hx : Fixes H x) (y : D → Y) (hy : ∀ d, Fixes (L d) (y d)) :
    ∃ z, Fixes K z ∧ 9 * dist x z ^ 2 ≤ 160 * (𝔼 d, dist x (y d) ^ 2) := by
  let v := fun a => σ a • x
  let w := fun e : A × D => σ e.1 • y e.2
  have hline : ∃ u : B → Y, ∀ e, u (l e) = w e := by
    have hw : ∀ b, ∃ z, ∀ e, l e = b → z = w e := by
      intro b
      by_cases he : ∃ e, l e = b
      · obtain ⟨⟨a, d⟩, h₁⟩ := he
        refine ⟨w (a, d), ?_⟩
        rintro ⟨a', d'⟩ h₂
        obtain ⟨rfl, hp⟩ := h.projects _ _ _ _ (h₁.trans h₂.symm)
        exact ((hy d).coset hp).symm
      · exact ⟨x, fun e he' => (he ⟨e, he'⟩).elim⟩
    choose u hu using hw
    exact ⟨u, fun e => hu _ e rfl⟩
  obtain ⟨u, hu⟩ := hline
  obtain ⟨o, ho⟩ := C.bary v
  obtain ⟨z, hz, hd⟩ := C.orbit K x _ (h.orbit_bound hx o)
  refine ⟨z, hz, ?_⟩
  have hb := hi.estimate u ho
  have hn : 0 ≤ (𝔼 i : A × D, dist o (u (l i)) ^ 2) :=
    Finset.expect_nonneg (fun _ _ => sq_nonneg _)
  have hv : 9 * (𝔼 i : A × D, dist o (v i.1) ^ 2) ≤
      10 * (𝔼 i : A × D, dist (v i.1) (u (l i)) ^ 2) := by linarith
  simp only [hu, v, w, dist_smul] at hv
  rw [expect_pair, expect_pair] at hv
  simp only [Fintype.expect_const] at hv
  linarith only [hd, hv]

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open scoped BigOperators

variable {Y : Type*} [MetricSpace Y] (C : Comparison Y)

private def weight (n : ℕ) : Set.Icc (0 : ℝ) 1 :=
  ⟨1 / ((n : ℝ) + 2), by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

def sampleMean {T : Type*} (f : Fraction → T → T → T) :
    (n : ℕ) → (Fin (n + 1) → T) → T
  | 0, x => x 0
  | n + 1, x => f (weight n) (sampleMean f n (Fin.tail x)) (x 0)

theorem sampleMean_map {T T' : Type*} (f : Fraction → T → T → T)
    (g : Fraction → T' → T' → T') (φ : T → T')
    (h : ∀ u x y, φ (f u x y) = g u (φ x) (φ y)) (n : ℕ) (x : Fin (n + 1) → T) :
    φ (sampleMean f n x) = sampleMean g n (φ ∘ x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sampleMean, h, ih]
    rfl

theorem continuous_sampleMean (n : ℕ) : Continuous (sampleMean C.seg n) := by
  induction n with
  | zero => exact continuous_apply _
  | succ n ih =>
    have h := (uniformContinuous_along (C.seg (weight n)) (C.along (weight n))).continuous
    have ht : Continuous (fun x : Fin (n + 1 + 1) → Y => Fin.tail x) :=
      continuous_pi fun i => continuous_apply i.succ
    exact h.comp ((ih.comp ht).prodMk (continuous_apply 0))

variable {A : Type*} [Fintype A] [Nonempty A]

private theorem step_estimate {x : A → Y} {o : Y} (ho : Bary x o) (n : ℕ) (y : Y) :
    ((n : ℝ) + 2) ^ 2 * (𝔼 i, dist (C.seg (weight n) y (x i)) o ^ 2) ≤
      ((n : ℝ) + 1) ^ 2 * dist y o ^ 2 + (𝔼 i, dist o (x i) ^ 2) := by
  let t := (weight n).val
  have ht : 0 ≤ t * (1 - t) := mul_nonneg (weight n).2.1 (sub_nonneg.mpr (weight n).2.2)
  have h (i : A) : dist (C.seg (weight n) y (x i)) o ^ 2 ≤
      (1 - t) * dist y o ^ 2 + t * dist o (x i) ^ 2 - t * (1 - t) * dist y (x i) ^ 2 := by
    rw [dist_comm o]
    exact C.along _ _ _ o
  have he := Finset.expect_le_expect (s := Finset.univ) (fun i _ => h i)
  simp only [Finset.expect_sub_distrib, Finset.expect_add_distrib, ← Finset.mul_expect,
    Fintype.expect_const] at he
  have hb := mul_le_mul_of_nonneg_left (ho y) ht
  rw [dist_comm o y] at hb
  have hh : (𝔼 i, dist (C.seg (weight n) y (x i)) o ^ 2) ≤
      (1 - t) ^ 2 * dist y o ^ 2 + t ^ 2 * (𝔼 i, dist o (x i) ^ 2) := by linarith only [he, hb]
  calc
    _ ≤ ((n : ℝ) + 2) ^ 2 * ((1 - t) ^ 2 * dist y o ^ 2 + t ^ 2 * (𝔼 i, dist o (x i) ^ 2)) :=
      mul_le_mul_of_nonneg_left hh (sq_nonneg _)
    _ = _ := by dsimp [t, weight]; field_simp; ring

theorem sampleMean_error {x : A → Y} {o : Y} (ho : Bary x o) (n : ℕ) :
    ((n : ℝ) + 1) * (𝔼 u : Fin (n + 1) → A, dist (sampleMean C.seg n (x ∘ u)) o ^ 2) ≤
      𝔼 i, dist o (x i) ^ 2 := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_add, one_mul]
    refine le_of_eq (Fintype.expect_equiv (Equiv.funUnique (Fin 1) A) _ _ ?_)
    intro u
    exact congrArg (· ^ 2) (dist_comm _ _)
  | succ n ih =>
    let f := fun u : Fin (n + 1) → A => sampleMean C.seg n (x ∘ u)
    have he : (𝔼 u : Fin (n + 1 + 1) → A, dist (sampleMean C.seg (n + 1) (x ∘ u)) o ^ 2) =
        𝔼 u : Fin (n + 1) → A, 𝔼 i, dist (C.seg (weight n) (f u) (x i)) o ^ 2 := by
      let E := (Fin.consEquiv (fun _ : Fin (n + 1 + 1) => A)).symm.trans (Equiv.prodComm _ _)
      let F := fun p : (Fin (n + 1) → A) × A => dist (C.seg (weight n) (f p.1) (x p.2)) o ^ 2
      exact (Fintype.expect_equiv E _ F (fun _ => rfl)).trans (expect_pair F)
    have h := Finset.expect_le_expect (s := Finset.univ)
      (fun u _ => step_estimate C ho n (f u))
    simp only [Finset.expect_add_distrib, ← Finset.mul_expect, Fintype.expect_const] at h
    rw [he, Nat.cast_succ]
    have hb := mul_le_mul_of_nonneg_left ih (show 0 ≤ (n : ℝ) + 1 by positivity)
    dsimp only [f] at h ⊢
    apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) + 2 by positivity)
    linarith only [h, hb]

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open scoped BigOperators Topology
open Filter

variable {Y A E B T : Type*} [MetricSpace Y]

def dsq (x y : Y) : ℝ := dist x y ^ 2

private theorem young (x y z : Y) {t : ℝ} (ht : 0 < t) :
    dsq x z ≤ (1 + t) * dsq y z + (1 + t⁻¹) * dsq x y := by
  have h := pow_le_pow_left₀ dist_nonneg (dist_triangle x y z) 2
  apply le_of_mul_le_mul_left _ ht
  unfold dsq
  rw [mul_add, ← mul_assoc t (1 + t⁻¹), mul_add t 1, mul_inv_cancel₀ ht.ne']
  linarith only [mul_le_mul_of_nonneg_left h ht.le, sq_nonneg (t * dist y z - dist x y)]

variable [Fintype E] [Nonempty E] [Fintype A] [Nonempty A]

def joint (R : T → T → ℝ) (u v : E → T) (z : T) : ℝ :=
  𝔼 i, (R z (u i) + R z (v i))

private theorem joint_le (u v : E → Y) (z w : Y) {t : ℝ} (ht : 0 < t) :
    joint dsq u v z ≤ (1 + t) * joint dsq u v w + 2 * (1 + t⁻¹) * dsq z w := by
  have h (i : E) : dsq z (u i) + dsq z (v i) ≤
      (1 + t) * (dsq w (u i) + dsq w (v i)) + 2 * (1 + t⁻¹) * dsq z w := by
    linarith only [young z w (u i) ht, young z w (v i) ht]
  have hh := Finset.expect_le_expect (s := Finset.univ) (fun i _ => h i)
  simpa only [joint, Finset.expect_add_distrib, ← Finset.mul_expect, Fintype.expect_const] using hh

def Tests (R : T → T → ℝ) (s : Fraction → T → T → T) (p : E → A) (l : E → B) : Prop :=
  ∀ (x : A → T) (y : B → T) (b : T) (n : ℕ) (t : ℝ), 0 < t →
    9 * (𝔼 u : Fin (n + 1) → A, joint R (x ∘ p) (y ∘ l) (sampleMean s n (x ∘ u))) ≤
      10 * (1 + t) * (𝔼 i, R (x (p i)) (y (l i))) +
        18 * (1 + t⁻¹) / (n + 1) * (𝔼 i, R b (x i))

omit [Nonempty E] in
private theorem sample_variance (C : Comparison Y) {x : A → Y} {o : Y}
    (ho : Bary x o) (b : Y) (n : ℕ) :
    (𝔼 u : Fin (n + 1) → A, dsq (sampleMean C.seg n (x ∘ u)) o) ≤
      (𝔼 i, dsq b (x i)) / (n + 1) := by
  unfold dsq
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [sampleMean_error C ho n, ho b, sq_nonneg (dist o b)]

theorem Incidence.tests [CompleteSpace Y] {p : E → A} {l : E → B}
    (h : Incidence Y p l) (C : Comparison Y) : Tests dsq C.seg p l := by
  intro x y b n t ht
  obtain ⟨o, ho⟩ := C.bary x
  let J := joint dsq (x ∘ p) (y ∘ l)
  let m := fun u : Fin (n + 1) → A => sampleMean C.seg n (x ∘ u)
  have hJ : 9 * J o ≤ 10 * (𝔼 i, dsq (x (p i)) (y (l i))) := by
    unfold J joint dsq
    rw [Finset.expect_add_distrib]
    exact h.estimate y ho
  have h₁ (u : Fin (n + 1) → A) : J (m u) ≤ (1 + t) * J o + 2 * (1 + t⁻¹) * dsq (m u) o :=
    joint_le _ _ _ _ ht
  have he := Finset.expect_le_expect (s := Finset.univ) (fun u _ => h₁ u)
  simp only [Finset.expect_add_distrib, ← Finset.mul_expect, Fintype.expect_const] at he
  have hv := mul_le_mul_of_nonneg_left (sample_variance C ho b n)
    (show 0 ≤ 18 * (1 + t⁻¹) by positivity)
  have hi := mul_le_mul_of_nonneg_left hJ (show 0 ≤ 1 + t by positivity)
  dsimp only [m, J] at he hi
  simp only [div_eq_mul_inv] at hv ⊢
  linarith only [he, hv, hi]

theorem Tests.incidence {p : E → A} {l : E → B}
    {C : Comparison Y} (h : Tests dsq C.seg p l) : Incidence Y p l := by
  intro x y o ho
  let J := joint dsq (x ∘ p) (y ∘ l)
  let R := 𝔼 i, dsq (x (p i)) (y (l i))
  let V := 𝔼 i, dsq o (x i)
  have htend : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlim (t : ℝ) (ht : 0 < t) : 9 * J o ≤ 10 * (1 + t) ^ 2 * R := by
    let K := 18 * (2 + t) * (1 + t⁻¹) * V
    have hb (n : ℕ) : 9 * J o ≤ 10 * (1 + t) ^ 2 * R + K * ((n : ℝ) + 1)⁻¹ := by
      let m := fun u : Fin (n + 1) → A => sampleMean C.seg n (x ∘ u)
      have h₁ (u : Fin (n + 1) → A) : J o ≤ (1 + t) * J (m u) + 2 * (1 + t⁻¹) * dsq (m u) o := by
        rw [show dsq (m u) o = dsq o (m u) by simp only [dsq, dist_comm]]
        exact joint_le _ _ _ _ ht
      have he := Finset.expect_le_expect (s := Finset.univ) (fun u _ => h₁ u)
      simp only [Finset.expect_add_distrib, ← Finset.mul_expect, Fintype.expect_const] at he
      have hv := mul_le_mul_of_nonneg_left (sample_variance C ho o n)
        (show 0 ≤ 18 * (1 + t⁻¹) by positivity)
      have hi := mul_le_mul_of_nonneg_left (h x y o n t ht) (show 0 ≤ 1 + t by positivity)
      dsimp only [m, J, K, R, V] at he ⊢
      simp only [div_eq_mul_inv] at hi hv
      linarith only [he, hi, hv]
    simpa using ge_of_tendsto' ((htend.const_mul K).const_add (10 * (1 + t) ^ 2 * R)) hb
  have hf : Continuous (fun t : ℝ => 10 * (1 + t) ^ 2 * R) := by fun_prop
  have hJ : 9 * J o ≤ 10 * R := by
    simpa using ge_of_tendsto' ((hf.tendsto 0).comp htend) (fun n => hlim _ (by positivity))
  simp only [J, joint, R, dsq, Function.comp_apply, Fintype.expect_eq_sum_div_card,
    ← mul_div_assoc, div_le_div_iff_of_pos_right (show 0 < (Fintype.card E : ℝ) by positivity)] at hJ
  exact hJ

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open scoped BigOperators
open UniformSpace

variable {G Y A B E T : Type*}

theorem Tests.dense [MetricSpace Y] [Fintype E] [Fintype A] {p : E → A} {l : E → B}
    {R : T → T → ℝ} {s : Fraction → T → T → T}
    (h : Tests R s p l) (C : Comparison Y) (f : T → Y)
    (hd : DenseRange f) (hs : ∀ u x y, f (s u x y) = C.seg u (f x) (f y))
    (hr : ∀ x y, dsq (f x) (f y) = R x y) : Tests dsq C.seg p l := by
  intro x y b n t ht
  let P := fun z : (A → Y) × (B → Y) × Y =>
    9 * (𝔼 u : Fin (n + 1) → A,
      joint dsq (z.1 ∘ p) (z.2.1 ∘ l) (sampleMean C.seg n (z.1 ∘ u))) ≤
      10 * (1 + t) * (𝔼 i, dsq (z.1 (p i)) (z.2.1 (l i))) +
        18 * (1 + t⁻¹) / (n + 1) * (𝔼 i, dsq z.2.2 (z.1 i))
  have hclosed : IsClosed {z | P z} := by
    simp only [P, joint, dsq, Fintype.expect_eq_sum_div_card, Function.comp_def]
    have hmean : Continuous (sampleMean C.seg n) := continuous_sampleMean C n
    generalize sampleMean C.seg n = g at hmean ⊢
    exact isClosed_le (by fun_prop) (by fun_prop)
  have h' := (DenseRange.piMap (fun _ : A => hd)).prodMap
    ((DenseRange.piMap (fun _ : B => hd)).prodMap hd)
  refine h'.induction_on (p := P) (x, y, b) hclosed ?_
  rintro ⟨a, c, d⟩
  change P (f ∘ a, f ∘ c, f d)
  have hm (u : Fin (n + 1) → A) :
      sampleMean C.seg n ((f ∘ a) ∘ u) = f (sampleMean s n (a ∘ u)) :=
    (sampleMean_map s C.seg f hs n _).symm
  dsimp only [P]
  simp only [hm, joint, Function.comp_apply, hr]
  exact h a c d n t ht

def Table (R : Term G → Term G → ℝ) : Prop :=
  (∀ x y, 0 ≤ R x y) ∧
  (∀ x, R x x = 0) ∧
  (∀ x y, R x y = R y x) ∧
  (∀ x y z, Real.sqrt (R x z) ≤ Real.sqrt (R x y) + Real.sqrt (R y z)) ∧
  ∀ t x y z, R (.seg t x y) z ≤
    (1 - t.val) * R x z + t.val * R y z - t.val * (1 - t.val) * R x y

private abbrev Table.metric {R : Term G → Term G → ℝ} (h : Table R) :
    PseudoMetricSpace (Term G) where
  dist x y := Real.sqrt (R x y)
  dist_self x := by rw [h.2.1]; exact Real.sqrt_zero
  dist_comm x y := by rw [h.2.2.1]
  dist_triangle := h.2.2.2.1

theorem completion_along [PseudoMetricSpace T] {s : T → T → T} {u : Fraction}
    (h : ∀ x y, Along u x y (s x y)) (x y : Completion T) :
    Along u x y (Completion.map₂ s x y) := by
  intro z
  induction x, y, z using Completion.induction_on₃ with
  | hp =>
    have hc : Continuous (fun a : Completion T × Completion T × Completion T =>
        Completion.map₂ s a.1 a.2.1) := Completion.continuous_map₂ (by fun_prop) (by fun_prop)
    exact isClosed_le (by fun_prop) (by fun_prop)
  | ih x y z =>
    rw [Completion.map₂_coe_coe _ _ _ (uniformContinuous_along s h)]
    simpa only [Completion.dist_eq] using h x y z

theorem Table.realize {G : Type} [Group G] {R : Term G → Term G → ℝ}
    (h : Table R) (hg : ∀ (g : G) x y, R (g • x) (g • y) = R x y) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompleteSpace Y) (_ : MulAction G Y)
      (_ : IsIsometricSMul G Y) (C : Comparison Y) (f : Term G → Y),
      DenseRange f ∧ (∀ t x y, f (.seg t x y) = C.seg t (f x) (f y)) ∧
        (∀ x y, dsq (f x) (f y) = R x y) ∧ ∀ (g : G) x, f (g • x) = g • f x := by
  let := h.metric
  have he (x y : Term G) : dist x y ^ 2 = R x y := Real.sq_sqrt (h.1 x y)
  have hs (u : Fraction) (x y : Term G) : Along u x y (.seg u x y) := by
    intro z
    simp only [he]
    exact h.2.2.2.2 _ _ _ _
  have hi (g : G) : Isometry ((g • ·) : Term G → Term G) :=
    Isometry.of_dist_eq (fun x y => congrArg Real.sqrt (hg g x y))
  have : UniformContinuousConstSMul G (Term G) := ⟨fun g => (hi g).uniformContinuous⟩
  let Y := Completion (Term G)
  have : IsIsometricSMul G Y := ⟨fun g => (hi g).completion_map⟩
  have C : Comparison Y := by
    intro x y t ht ht'
    have ha := completion_along (hs ⟨t, ht, ht'⟩) x y
    exact ⟨_, ha.start, ha⟩
  refine ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, C, Completion.coe',
    Completion.denseRange_coe, ?_, ?_, Completion.coe_smul⟩
  · intro t x y
    have ha := completion_along (hs t) (x : Y) (y : Y)
    rw [Completion.map₂_coe_coe _ _ _ (uniformContinuous_along _ (hs t))] at ha
    exact ha.unique (C.along _ _ _)
  · intro x y
    exact (congrArg (· ^ 2) (Completion.dist_eq x y)).trans (he x y)

end OAI.LinearAlgebra.MatrixExponent.Routing
end
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Transcript

structure Selector (I C : Type) where
  write : I → C
  read : C → Option I
  valid : ∀ c i, read c = some i ↔ c = write i

namespace Selector

variable {I C D : Type}

theorem injective (S : Selector I C) : Function.Injective S.write := by
  intro i j he
  exact Option.some.inj (((S.valid _ i).mpr rfl).symm.trans ((S.valid _ j).mpr he))

def ordinal (n k : ℕ) (h : n ≤ k) : Selector (Fin n) (Fin k) where
  write := Fin.castLE h
  read c := if hc : c.val < n then some ⟨c.val, hc⟩ else none
  valid c i := by
    split
    · simp only [Option.some.injEq, Fin.ext_iff, Fin.val_castLE]
    · rename_i hc
      simp only [reduceCtorEq, false_iff]
      rintro rfl
      exact hc i.isLt

def relabel (S : Selector I C) (e : C ≃ D) : Selector I D where
  write i := e (S.write i)
  read d := S.read (e.symm d)
  valid d i := by rw [S.valid, e.symm_apply_eq]

def bind {J : I → Type} (S : Selector I C) (T : ∀ i, Selector (J i) D) :
    Selector (Σ i, J i) (C × D) where
  write i := (S.write i.1, (T i.1).write i.2)
  read c := (S.read c.1).bind fun i => ((T i).read c.2).map (Sigma.mk i)
  valid c i := by
    rcases c with ⟨a, b⟩
    rcases i with ⟨i, j⟩
    constructor
    · intro h
      obtain ⟨x, hx, hy⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨y, he, hij⟩ := Option.map_eq_some_iff.mp hy
      cases hij
      exact Prod.ext ((S.valid _ _).mp hx) (((T i).valid _ _).mp he)
    · intro h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rw [(S.valid _ i).mpr rfl, Option.bind_some, ((T i).valid _ j).mpr rfl]
      rfl

def family {A : Type} [Fintype A] {I C : A → Type} (S : ∀ a, Selector (I a) (C a)) :
    Selector (∀ a, I a) (∀ a, C a) where
  write i a := (S a).write (i a)
  read c := if h : ∀ a, ((S a).read (c a)).isSome
    then some (fun a => ((S a).read (c a)).get (h a)) else none
  valid c i := by
    constructor
    · split
      · rename_i h
        intro eq
        cases Option.some.inj eq
        funext a
        exact ((S a).valid _ _).mp (Option.some_get _).symm
      · simp
    · rintro rfl
      have h (a : A) : (S a).read ((S a).write (i a)) = some (i a) := ((S a).valid _ _).mpr rfl
      simp [h]

noncomputable section
open scoped Classical

theorem sum [Fintype C] [Fintype I] {F : Type} [AddCommMonoid F] (S : Selector I C)
    (f : I → F) : ∑ c, (S.read c).elim 0 f = ∑ i, f i := by
  have he (c : C) : (S.read c).elim 0 f = ∑ i, if c = S.write i then f i else 0 := by
    simp_rw [← S.valid]
    cases S.read c <;> simp
  simp_rw [he]
  rw [Finset.sum_comm]
  simp

end
end Selector
end OAI.LinearAlgebra.MatrixExponent.Transcript
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent

abbrev Pos (n : ℕ) := Fin n × Fin n
abbrev Var (n : ℕ) := Pos n ⊕ Pos n
abbrev Rat (F : Type*) [Field F] (n : ℕ) := FractionRing (MvPolynomial (Var n) F)

def input (F : Type*) [Field F] {n : ℕ} (i : Var n) : Rat F n :=
  algebraMap (MvPolynomial (Var n) F) (Rat F n) (MvPolynomial.X i)

def initial (F : Type*) [Field F] (n : ℕ) : Set (Rat F n) :=
  Set.range (algebraMap F (Rat F n)) ∪ Set.range (input F)

def output (F : Type*) [Field F] {n : ℕ} (p : Pos n) : Rat F n :=
  ∑ k : Fin n, input F (.inl (p.1, k)) * input F (.inr (k, p.2))

inductive Build {K : Type*} [Field K] (S : Set K) : ℕ → Set K → Prop
  | nil : Build S 0 S
  | add {m T x y} : Build S m T → x ∈ T → y ∈ T → Build S (m + 1) (insert (x + y) T)
  | sub {m T x y} : Build S m T → x ∈ T → y ∈ T → Build S (m + 1) (insert (x - y) T)
  | mul {m T x y} : Build S m T → x ∈ T → y ∈ T → Build S (m + 1) (insert (x * y) T)
  | div {m T x y} : Build S m T → x ∈ T → y ∈ T → y ≠ 0 → Build S (m + 1) (insert (x / y) T)

def Computes (F : Type*) [Field F] (n m : ℕ) : Prop :=
  ∃ T, Build (initial F n) m T ∧ ∀ p : Pos n, output F p ∈ T

def Admissible (F : Type*) [Field F] (s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    ∃ m : ℕ, Computes F n m ∧ (m : ℝ) ≤ C * (n : ℝ) ^ (s + ε)

def omega (F : Type*) [Field F] : ℝ := sInf {s | Admissible F s}

def RankLE (F : Type*) [Field F] (n r : ℕ) : Prop :=
  ∃ a b c : Fin r → Pos n → F, ∀ x y z : Pos n,
    ∑ i : Fin r, a i x * b i y * c i z =
      if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then 1 else 0

end OAI.LinearAlgebra.MatrixExponent
end
end

section

noncomputable section

namespace OAI.LinearAlgebra.MatrixExponent

variable {F : Type*} [Field F] {σ : Type}

private def shiftedX (i j : σ) : DualNumber (FractionRing (MvPolynomial σ F)) := by
  classical
  exact (algebraMap (MvPolynomial σ F) (FractionRing (MvPolynomial σ F)) (MvPolynomial.X j), if i = j then 1 else 0)

private def shiftPoly (i : σ) : (MvPolynomial σ F) →ₐ[F] DualNumber (FractionRing (MvPolynomial σ F)) :=
  MvPolynomial.aeval (shiftedX i)

private theorem fst_shiftPoly (i : σ) (p : (MvPolynomial σ F)) :
    (shiftPoly i p).fst = algebraMap (MvPolynomial σ F) (FractionRing (MvPolynomial σ F)) p := by
  have h : (TrivSqZeroExt.fstHom F (FractionRing (MvPolynomial σ F)) (FractionRing (MvPolynomial σ F))).comp (shiftPoly i) = Algebra.algHom F (MvPolynomial σ F) (FractionRing (MvPolynomial σ F)) := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply, shiftPoly, MvPolynomial.aeval_X]
    rfl
  exact DFunLike.congr_fun h p

private theorem shiftPoly_unit (i : σ) (p : nonZeroDivisors (MvPolynomial σ F)) :
    IsUnit (shiftPoly (F := F) i p) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, fst_shiftPoly]
  exact IsLocalization.map_units (FractionRing (MvPolynomial σ F)) p

private def shift (i : σ) : (FractionRing (MvPolynomial σ F)) →ₐ[F] DualNumber (FractionRing (MvPolynomial σ F)) :=
  IsLocalization.liftAlgHom (shiftPoly_unit i)

private theorem shift_poly (i : σ) (p : (MvPolynomial σ F)) :
    shift i (algebraMap (MvPolynomial σ F) (FractionRing (MvPolynomial σ F)) p) = shiftPoly i p :=
  IsLocalization.lift_eq (shiftPoly_unit i) p

private theorem fst_shift (i : σ) (x : (FractionRing (MvPolynomial σ F))) : (shift i x).fst = x := by
  have h : (TrivSqZeroExt.fstHom F (FractionRing (MvPolynomial σ F)) (FractionRing (MvPolynomial σ F))).comp (shift i) = AlgHom.id F (FractionRing (MvPolynomial σ F)) := by
    apply IsLocalization.algHom_ext (nonZeroDivisors (MvPolynomial σ F))
    apply AlgHom.ext
    intro p
    change (shift i (algebraMap (MvPolynomial σ F) (FractionRing (MvPolynomial σ F)) p)).fst = algebraMap (MvPolynomial σ F) (FractionRing (MvPolynomial σ F)) p
    rw [shift_poly, fst_shiftPoly]
  exact DFunLike.congr_fun h x

def partialD (i : σ) : Derivation F (FractionRing (MvPolynomial σ F)) (FractionRing (MvPolynomial σ F)) where
  toLinearMap := ((TrivSqZeroExt.sndHom (FractionRing (MvPolynomial σ F)) (FractionRing (MvPolynomial σ F))).restrictScalars F).comp (shift i).toLinearMap
  map_one_eq_zero' := by
    change (shift (F := F) i 1).snd = 0
    simp
  leibniz' x y := by
    change (shift i (x * y)).snd = x * (shift i y).snd + y * (shift i x).snd
    rw [map_mul, DualNumber.snd_mul, fst_shift, fst_shift, mul_comm _ y]

@[simp] theorem partialD_X [DecidableEq σ] (i j : σ) :
    partialD (F := F) i (algebraMap (MvPolynomial σ F) (FractionRing (MvPolynomial σ F)) (MvPolynomial.X j)) = if i = j then 1 else 0 := by
  change (shift i (algebraMap (MvPolynomial σ F) (FractionRing (MvPolynomial σ F)) (MvPolynomial.X j))).snd = _
  rw [shift_poly, shiftPoly, MvPolynomial.aeval_X]
  by_cases h : i = j <;> simp [shiftedX, h, TrivSqZeroExt.snd]

end OAI.LinearAlgebra.MatrixExponent
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle

abbrev Pos (i j : ℕ) := Fin i × Fin j
abbrev Var (i j k : ℕ) := Pos i k ⊕ Pos k j
abbrev Rat (F : Type*) [Field F] (i j k : ℕ) := FractionRing (MvPolynomial (Var i j k) F)

def input (F : Type*) [Field F] {i j k : ℕ} (x : Var i j k) : Rat F i j k :=
  algebraMap (MvPolynomial (Var i j k) F) (Rat F i j k) (MvPolynomial.X x)

def initial (F : Type*) [Field F] (i j k : ℕ) : Set (Rat F i j k) :=
  Set.range (algebraMap F (Rat F i j k)) ∪ Set.range (input F)

def output (F : Type*) [Field F] {i j k : ℕ} (p : Pos i j) : Rat F i j k :=
  ∑ l : Fin k, input F (.inl (p.1, l)) * input F (.inr (l, p.2))

def Computes (F : Type*) [Field F] (i j k m : ℕ) : Prop :=
  ∃ T, Build (initial F i j k) m T ∧ ∀ p : Pos i j, output F p ∈ T

def side (n : ℕ) (a : ℝ) : ℕ := ⌈(n : ℝ) ^ a⌉₊

def Admissible (F : Type*) [Field F] (a b c s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    ∃ m : ℕ, Computes F (side n a) (side n b) (side n c) m ∧
      (m : ℝ) ≤ C * (n : ℝ) ^ (s + ε)

def exponent (F : Type*) [Field F] (a b c : ℝ) : ℝ := sInf {s | Admissible F a b c s}

def dual (F : Type*) [Field F] (a b : ℝ) : ℝ :=
  sSup {c ∈ Set.Icc 0 (min a b) | exponent F a b c = a + b}

def RankLE (F : Type*) [Field F] (i j k r : ℕ) : Prop :=
  ∃ (a : Fin r → Pos i k → F) (b : Fin r → Pos k j → F) (c : Fin r → Pos i j → F),
    ∀ x y z, ∑ l : Fin r, a l x * b l y * c l z =
      if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then 1 else 0

def benchmark (a b c : ℝ) : ℝ :=
  a + b + (max ((a + b) * c - a * b) 0) ^ 2 / (4 * a * b * c)

def U (a b c : ℝ) : ℝ :=
  if c ≤ min a b then benchmark a b c
  else if a ≤ b then benchmark b c a
  else benchmark c a b

def Rigidity (F : Type*) [Field F] : Prop :=
  (∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → exponent F a b c = U a b c) ∨
  (∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
    max (a + b) (max (a + c) (b + c)) < U a b c → exponent F a b c < U a b c)

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle

variable {F : Type*} [Field F] {I J K : ℕ}

private abbrev Factors (F : Type*) [Field F] (I J K : ℕ) :=
  (Pos I K → Rat F I J K) × (Pos K J → Rat F I J K)

private def outer (v : Factors F I J K) (i : Pos I K) (j : Pos K J) : Rat F I J K := v.1 i * v.2 j

private def cross (x y : Rat F I J K) : Factors F I J K :=
  (fun i => partialD (.inl i) x, fun j => partialD (.inr j) y)

private def mixed (x : Rat F I J K) (i : Pos I K) (j : Pos K J) : Rat F I J K :=
  partialD (.inl i) (partialD (.inr j) x)

private theorem mixed_mul (x y : Rat F I J K) :
    mixed (x * y) = y • mixed x + (x • mixed y + (outer (cross x y) + outer (cross y x))) := by
  funext i j
  simp only [mixed, Derivation.leibniz, smul_eq_mul, map_add, Pi.add_apply,
    Pi.smul_apply, outer, cross]
  ring

private theorem mixed_output (i : Pos I K) (j : Pos K J) (p : Pos I J) :
    mixed (output F p) i j =
      if i.1 = p.1 ∧ i.2 = j.1 ∧ j.2 = p.2 then 1 else 0 := by
  have hy : partialD (.inr j) (output F p) =
      if j.2 = p.2 then input F (.inl (p.1, j.1)) else 0 := by
    by_cases h : j.2 = p.2 <;>
      simp [output, map_sum, Derivation.leibniz, smul_eq_mul, input, partialD_X,
        Prod.ext_iff, h, mul_ite]
  rw [mixed, hy]
  by_cases h : j.2 = p.2 <;> simp [h, input, partialD_X, Prod.ext_iff]

private def Covered (T : Set (Rat F I J K)) (d : ℕ) : Prop :=
  ∃ v : Fin d → Factors F I J K, ∀ x ∈ T,
    mixed x ∈ Submodule.span (Rat F I J K) (Set.range fun i => outer (v i))

private theorem Covered.step {T : Set (Rat F I J K)} {d : ℕ} (h : Covered T d)
    {z : Rat F I J K} (a b : Rat F I J K)
    (hz : ∀ U : Submodule (Rat F I J K) (Pos I K → Pos K J → Rat F I J K),
      (∀ x ∈ T, mixed x ∈ U) → outer (cross a b) ∈ U → outer (cross b a) ∈ U → mixed z ∈ U) :
    Covered (insert z T) (d + 2) := by
  obtain ⟨v, hv⟩ := h
  let w : Fin (d + 2) → Factors F I J K := Fin.cons (cross a b) (Fin.cons (cross b a) v)
  let U := Submodule.span (Rat F I J K) (Set.range fun i => outer (w i))
  have hw (i) : outer (w i) ∈ U := Submodule.subset_span ⟨i, rfl⟩
  have hold : Submodule.span (Rat F I J K) (Set.range fun i => outer (v i)) ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    simpa [w] using hw i.succ.succ
  refine ⟨w, ?_⟩
  rintro x (rfl | hx)
  · exact hz U (fun x hx => hold (hv x hx)) (hw 0) (hw (Fin.succ 0))
  · exact hold (hv x hx)

private theorem covered_build {m : ℕ} {T : Set (Rat F I J K)}
    (h : Build (initial F I J K) m T) : Covered T (2 * m) := by
  induction h with
  | nil =>
    refine ⟨Fin.elim0, fun x hx => ?_⟩
    have hz : mixed x = 0 := by
      funext i j
      rcases hx with ⟨c, rfl⟩ | ⟨k, rfl⟩
      · simp [mixed]
      · simp only [mixed, input, partialD_X]
        split_ifs <;> simp
    rw [hz]
    exact Submodule.zero_mem _
  | @add m T x y _ hx hy ih =>
    apply ih.step x y
    intro U hu _ _
    have he : mixed (x + y) = mixed x + mixed y := by funext i j; simp [mixed]
    rw [he]
    exact U.add_mem (hu x hx) (hu y hy)
  | @sub m T x y _ hx hy ih =>
    apply ih.step x y
    intro U hu _ _
    have he : mixed (x - y) = mixed x - mixed y := by funext i j; simp [mixed]
    rw [he]
    exact U.sub_mem (hu x hx) (hu y hy)
  | @mul m T x y _ hx hy ih =>
    apply ih.step x y
    intro U hu ha hb
    rw [mixed_mul]
    exact U.add_mem (U.smul_mem y (hu x hx)) (U.add_mem (U.smul_mem x (hu y hy)) (U.add_mem ha hb))
  | @div m T x y _ hx hy hne ih =>
    apply ih.step (x / y) y
    intro U hu ha hb
    have hm : mixed ((x / y) * y) ∈ U := by rw [div_mul_cancel₀ _ hne]; exact hu x hx
    rw [mixed_mul] at hm
    have hr := U.sub_mem hm (U.add_mem (U.smul_mem (x / y) (hu y hy)) (U.add_mem ha hb))
    rw [add_sub_cancel_right] at hr
    simpa [smul_smul, hne] using U.smul_mem y⁻¹ hr

theorem bilinearize {m : ℕ} (h : Computes F I J K m) : RankLE (Rat F I J K) I J K (2 * m) := by
  obtain ⟨T, hT, hout⟩ := h
  obtain ⟨v, hv⟩ := covered_build hT
  have hc (p : Pos I J) := (Submodule.mem_span_range_iff_exists_fun _).mp (hv _ (hout p))
  choose c he using hc
  refine ⟨fun l => (v l).1, fun l => (v l).2, fun l p => c p l, ?_⟩
  intro i j p
  rw [← mixed_output i j p, ← he p]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, outer]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

end OAI.LinearAlgebra.MatrixExponent.Rectangle

namespace OAI.LinearAlgebra.MatrixExponent

theorem bilinearize {F : Type*} [Field F] {n m : ℕ} (h : Computes F n m) :
    RankLE (Rat F n) n (2 * m) :=
  Rectangle.bilinearize h

end OAI.LinearAlgebra.MatrixExponent
end
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
variable {F : Type*} [Field F] {i j k : ℕ}

def WeightedRankLE (w : Fin i → Fin j → Fin k → F) (r : ℕ) : Prop :=
  ∃ (a : Fin r → Pos i k → F) (b : Fin r → Pos k j → F) (c : Fin r → Pos i j → F),
    ∀ x y z, ∑ l : Fin r, a l x * b l y * c l z =
      if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then w x.1 y.2 x.2 else 0

open Classical in
noncomputable def supportSize (w : Fin i → Fin j → Fin k → F) : ℕ :=
  ∑ c, ∑ a, ∑ b, if w a c b = 0 then 0 else 1

def DensityBound (F : Type*) [Field F] : Prop :=
  ∀ i j k r : ℕ, 0 < i → 0 < j → 0 < k → ∀ w : Fin i → Fin j → Fin k → F,
    WeightedRankLE w r →
    supportSize w * Real.exp (exponent F (Real.log i) (Real.log j) (Real.log k)) ≤
      (i : ℝ) * j * k * r

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle

variable {F : Type*} [Field F] {i j k : ℕ}

def mask (w : Fin i → Fin j → Fin k → F) (u : Finset (Pos i j))
    (x : Fin i) (y : Fin j) (z : Fin k) : F := if (x, y) ∈ u then w x y z else 0

noncomputable def short (i j q : ℕ) : ℝ :=
  min (min (Real.log i) (Real.log j)) (Real.log q / 2)

def CellBound (F : Type*) [Field F] : Prop :=
  ∀ i j k r : ℕ, 0 < i → 0 < j → 0 < k →
    ∀ (w : Fin i → Fin j → Fin k → F) (u : Finset (Pos i j)),
    u.Nonempty → (∀ x y z, w x y z ≠ 0 ↔ (x, y) ∈ u) → WeightedRankLE w r →
      Real.exp (exponent F (short i j u.card)
        (Real.log u.card - short i j u.card) (Real.log k)) ≤ r

theorem short_bounds {i j q : ℕ} (hi : 0 < i) (hj : 0 < j) (hq : 0 < q) :
    0 ≤ short i j q ∧ short i j q ≤ Real.log q := by
  have hlog {n : ℕ} (hn : 0 < n) : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  exact ⟨le_min (le_min (hlog hi) (hlog hj)) (by linarith [hlog hq]),
    (min_le_right _ _).trans (by linarith [hlog hq])⟩

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open Filter

variable {F : Type*} [Field F] {i j k : ℕ}

def WPower (w : Fin i → Fin j → Fin k → F) (n : ℕ) :
    Fin (i ^ n) → Fin (j ^ n) → Fin (k ^ n) → F := fun a b c =>
  ∏ l : Fin n, w (finFunctionFinEquiv.symm a l)
    (finFunctionFinEquiv.symm b l) (finFunctionFinEquiv.symm c l)

def rankW (w : Fin i → Fin j → Fin k → F) : ℕ := sInf {r : ℕ | WeightedRankLE w r}

def asymptoticRank (w : Fin i → Fin j → Fin k → F) : ℝ :=
  limUnder atTop fun n : ℕ => (rankW (WPower w n) : ℝ) ^ (n : ℝ)⁻¹

def ordinary (F : Type*) [Field F] (i j k : ℕ) : Fin i → Fin j → Fin k → F :=
  fun _ _ _ => 1

def density (w : Fin i → Fin j → Fin k → F) : ℝ := supportSize w / ((i : ℝ) * j * k)

noncomputable def normalized (x y : ℝ) (r : ℕ → ℕ) (n : ℕ) : ℝ :=
  let A := (side n x : ℝ) * side n y
  ((r n : ℝ) - A) * Real.log A / A

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end
end

section

universe u v

namespace OAI.LinearAlgebra.MatrixExponent

private theorem int_jacobson : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro P hP
  by_cases hp : P = ⊥
  · subst P
    apply bot_unique
    intro x hx
    change x = 0

    rw [Ideal.jacobson_bot] at hx
    have hu := Int.isUnit_iff.mp (Ring.mem_jacobson_iff.mp hx 3)
    omega
  · have : P.IsMaximal := Ring.HasFiniteQuotients.maximalOfPrime hp
    exact Ideal.jacobson_eq_self_of_isMaximal

private theorem finite_field_of_finiteType (k : Type*) [Field k] [Algebra ℤ k]
    [Algebra.FiniteType ℤ k] : Finite k := by
  cases Subsingleton.elim (inferInstance : Algebra ℤ k) (Ring.toIntAlgebra k)
  have := int_jacobson
  have := finite_of_finite_type_of_isJacobsonRing ℤ k
  let p : Ideal ℤ := (⊥ : Ideal k).under ℤ
  have hp : p.IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal (⊥ : Ideal k)
  have : Finite (ℤ ⧸ p) := Ring.HasFiniteQuotients.finiteQuotient
    (Ring.ne_bot_of_isMaximal_of_not_isField hp Int.not_isField)
  have : Module.Finite (ℤ ⧸ p) (k ⧸ (⊥ : Ideal k)) :=
    Module.Finite.of_restrictScalars_finite ℤ _ _
  have : Finite (k ⧸ (⊥ : Ideal k)) := Module.finite_of_finite (ℤ ⧸ p)
  exact Finite.of_equiv _ (RingEquiv.quotientBot k).toEquiv

namespace Rectangle

theorem finiteTypeWeighted {R : Type u} {K : Type v} [CommRing R] [Field K]
    (φ : R →+* K) {i j k r : ℕ} (w : Fin i → Fin j → Fin k → R)
    (h : WeightedRankLE (fun a b c => φ (w a b c)) r) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra R L) (_ : Algebra.FiniteType R L),
      WeightedRankLE (fun a b c => algebraMap R L (w a b c)) r := by
  classical
  obtain ⟨a, b, c, habc⟩ := h
  let S := MvPolynomial (Fin r × (Pos i k ⊕ Pos k j ⊕ Pos i j)) R
  let X (l : Fin r) (x : Pos i k) : S := MvPolynomial.X (l, .inl x)
  let Y (l : Fin r) (y : Pos k j) : S := MvPolynomial.X (l, .inr (.inl y))
  let Z (l : Fin r) (z : Pos i j) : S := MvPolynomial.X (l, .inr (.inr z))
  let f : S →+* K := MvPolynomial.eval₂Hom φ
    (fun u ↦ Sum.elim (a u.1) (Sum.elim (b u.1) (c u.1)) u.2)
  obtain ⟨m, hm, hker⟩ := Ideal.exists_le_maximal (RingHom.ker f) (RingHom.ker_ne_top f)
  let : Field (S ⧸ m) := Ideal.Quotient.field m
  let g := Ideal.Quotient.mk m
  refine ⟨S ⧸ m, inferInstance, inferInstance, inferInstance,
    fun l x ↦ g (X l x), fun l y ↦ g (Y l y), fun l z ↦ g (Z l z), ?_⟩
  intro x y z
  let t : S := ∑ l : Fin r, X l x * Y l y * Z l z
  let d : S := if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then MvPolynomial.C (w x.1 y.2 x.2) else 0
  have hf : f t = f d := by
    simpa [t, d, apply_ite f, f, X, Y, Z, S] using habc x y z
  have hg : g t = g d := Ideal.Quotient.eq.mpr (hker (by
    change f (t - d) = 0
    rw [map_sub, hf, sub_self]))
  have hc (a : R) : g (MvPolynomial.C a) = algebraMap R (S ⧸ m) a := rfl
  simpa only [t, d, map_sum, map_mul, apply_ite g, hc, map_zero] using hg

theorem finiteTypeRank {R : Type u} {K : Type v} [CommRing R] [Field K]
    (φ : R →+* K) {i j k r : ℕ} (h : RankLE K i j k r) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra R L) (_ : Algebra.FiniteType R L),
      RankLE L i j k r := by
  obtain ⟨L, _, _, _, hL⟩ := finiteTypeWeighted φ (fun _ _ _ => 1) (by
    simpa only [map_one, WeightedRankLE, RankLE] using h)
  exact ⟨L, inferInstance, inferInstance, inferInstance, by
    simpa only [map_one, WeightedRankLE, RankLE] using hL⟩

theorem specializeRank {F : Type*} [Field F] {i j k r : ℕ} (h : RankLE F i j k r) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K), RankLE K i j k r := by
  obtain ⟨K, _, _, _, hK⟩ := finiteTypeRank (Int.castRingHom F) h
  exact ⟨K, inferInstance, finite_field_of_finiteType K, hK⟩

theorem finiteExtensionRank {F : Type u} {K : Type v} [Field F] [Field K] [Algebra F K]
    {i j k r : ℕ} (h : RankLE K i j k r) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra F L) (_ : Module.Finite F L), RankLE L i j k r := by
  obtain ⟨L, _, _, _, hL⟩ := finiteTypeRank (algebraMap F K) h
  exact ⟨L, inferInstance, inferInstance, finite_of_finite_type_of_isJacobsonRing F L, hL⟩

end Rectangle

theorem finiteTypeRank {R : Type u} {K : Type v} [CommRing R] [Field K]
    (φ : R →+* K) {n r : ℕ} (h : RankLE K n r) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra R L) (_ : Algebra.FiniteType R L),
      RankLE L n r :=
  Rectangle.finiteTypeRank φ h

theorem specializeRank {F : Type*} [Field F] {n r : ℕ} (h : RankLE F n r) :
    ∃ (k : Type) (_ : Field k) (_ : Finite k), RankLE k n r :=
  Rectangle.specializeRank h

theorem finiteExtensionRank {F : Type u} {K : Type v} [Field F] [Field K] [Algebra F K]
    {n r : ℕ} (h : RankLE K n r) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra F L) (_ : Module.Finite F L), RankLE L n r :=
  Rectangle.finiteExtensionRank h

end OAI.LinearAlgebra.MatrixExponent
end

section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle

theorem descendWeighted {F : Type*} {L : Type*} [Field F] [Field L] [Algebra F L] [Module.Finite F L]
    {i j k r : ℕ} {W : Fin i → Fin j → Fin k → F}
    (h : WeightedRankLE (fun x y z => algebraMap F L (W x y z)) r) :
    WeightedRankLE W (r * Module.finrank F L ^ 2) := by
  classical
  obtain ⟨a, b, c, habc⟩ := h
  obtain ⟨π, hπ⟩ := Module.Projective.exists_dual_eq_one F (one_ne_zero : (1 : L) ≠ 0)
  let d := Module.finrank F L
  let B := Module.finBasis F L
  have expand (u v w : L) :
      ∑ l : Fin d, ∑ m : Fin d, B.repr u l * B.repr v m * π (B l * B m * w) =
        π (u * v * w) := by
    conv_rhs =>
      rw [← B.sum_repr u, Finset.sum_mul, Finset.sum_mul, map_sum]
    apply Finset.sum_congr rfl
    intro l _
    conv_rhs =>
      rw [← B.sum_repr v, Finset.mul_sum, Finset.sum_mul, map_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, mul_assoc]
  rw [pow_two]
  let e : Fin r × Fin d × Fin d ≃ Fin (r * (d * d)) :=
    ((Equiv.refl (Fin r)).prodCongr finProdFinEquiv).trans finProdFinEquiv
  refine ⟨fun l x => B.repr (a (e.symm l).1 x) (e.symm l).2.1,
    fun l y => B.repr (b (e.symm l).1 y) (e.symm l).2.2,
    fun l z => π (B (e.symm l).2.1 * B (e.symm l).2.2 * c (e.symm l).1 z), ?_⟩
  intro x y z
  rw [← e.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, expand, ← map_sum, habc]
  split_ifs <;> simp [Algebra.algebraMap_eq_smul_one, hπ]

theorem descendRank {F : Type*} {L : Type*} [Field F] [Field L] [Algebra F L] [Module.Finite F L]
    {i j k r : ℕ} (h : RankLE L i j k r) : RankLE F i j k (r * Module.finrank F L ^ 2) := by
  have h' : WeightedRankLE (fun (_ : Fin i) (_ : Fin j) (_ : Fin k) => algebraMap F L 1) r := by
    simpa only [map_one, WeightedRankLE, RankLE] using h
  exact descendWeighted (F := F) (W := fun _ _ _ => 1) h'

end OAI.LinearAlgebra.MatrixExponent.Rectangle

namespace OAI.LinearAlgebra.MatrixExponent

theorem descendRank {F : Type*} {L : Type*} [Field F] [Field L] [Algebra F L] [Module.Finite F L]
    {n r : ℕ} (h : RankLE L n r) : RankLE F n (r * Module.finrank F L ^ 2) :=
  Rectangle.descendRank h

end OAI.LinearAlgebra.MatrixExponent
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Sparse

abbrev Cell (i j k : ℕ) := Fin i × Fin j × Fin k
variable {F : Type*} [Field F] {i j k : ℕ}

open Classical in
def support (w : Fin i → Fin j → Fin k → F) : Finset (Cell i j k) :=
  Finset.univ.filter fun t => w t.1 t.2.1 t.2.2 ≠ 0

def rows (S : Finset (Cell i j k)) (t : Cell i j k) :=
  Finset.univ.filter fun x : Fin i => (x, t.2.1, t.2.2) ∈ S

def cols (S : Finset (Cell i j k)) (t : Cell i j k) :=
  Finset.univ.filter fun y : Fin j => (t.1, y, t.2.2) ∈ S

def inner (S : Finset (Cell i j k)) (t : Cell i j k) :=
  Finset.univ.filter fun z : Fin k => (t.1, t.2.1, z) ∈ S

def conditional (S : Finset (Cell i j k)) : ℝ :=
  (∑ t ∈ S, (Real.log (rows S t).card + Real.log (cols S t).card +
    Real.log (inner S t).card)) / S.card

def premium (S : Finset (Cell i j k)) : ℝ :=
  (Real.log S.card - conditional S) / Real.log 2

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Sparse
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle

variable {F : Type*} [Field F] {i j k : ℕ}

def ZClosure {ι : Type} (s : Set (ι → F)) (x : ι → F) : Prop :=
  ∀ p : MvPolynomial ι F,
    (∀ y ∈ s, MvPolynomial.eval y p = 0) → MvPolynomial.eval x p = 0

abbrev Coordinates (i j k : ℕ) := Pos i k × Pos k j × Pos i j

def coefficients (w : Fin i → Fin j → Fin k → F) : Coordinates i j k → F :=
  fun (x, y, z) => if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then w x.1 y.2 x.2 else 0

def rankSet (F : Type*) [Field F] (i j k r : ℕ) : Set (Coordinates i j k → F) :=
  {v | ∃ (a : Fin r → Pos i k → F) (b : Fin r → Pos k j → F) (c : Fin r → Pos i j → F),
    ∀ x y z, ∑ l : Fin r, a l x * b l y * c l z = v (x, y, z)}

def BorderRankLE (w : Fin i → Fin j → Fin k → F) (r : ℕ) : Prop :=
  ZClosure (rankSet (AlgebraicClosure F) i j k r)
    (coefficients (fun x y z => algebraMap F (AlgebraicClosure F) (w x y z)))

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end
end
