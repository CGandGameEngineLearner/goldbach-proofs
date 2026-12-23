import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book000
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book001
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book002
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.NatInt
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.Congruence.Defs
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Tactic.Abel
import Mathlib.Topology.Instances.NNReal.Lemmas
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section

open scoped BigOperators

namespace OAI.LinearAlgebra.TensorSpectrum.AdditiveCone

universe u

section Evaluation

variable {G : Type*} [AddCommGroup G] {n : ℕ}

def evaluate (v : Fin n → G) (z : Fin n → ℤ) : G := ∑ k, z k • v k

theorem evaluate_add (v : Fin n → G) (a b : Fin n → ℤ) :
    evaluate v (fun k => a k + b k) = evaluate v a + evaluate v b := by
  simp [evaluate, add_zsmul, Finset.sum_add_distrib]

theorem evaluate_scalar (v : Fin n → G) (c : ℤ) (a : Fin n → ℤ) :
    evaluate v (fun k => c * a k) = c • evaluate v a := by
  simp [evaluate, mul_smul, Finset.smul_sum]

theorem evaluate_sum {ι : Type*} [Fintype ι]
    (v : Fin n → G) (a : ι → Fin n → ℤ) :
    evaluate v (fun k => ∑ i, a i k) = ∑ i, evaluate v (a i) := by
  simp only [evaluate, Finset.sum_smul]
  rw [Finset.sum_comm]

theorem evaluate_certificate {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : Fin n → G) (g : ι → Fin n → ℤ) (r : κ → Fin n → ℤ)
    (unit : Fin n → ℤ) (m : ℤ) (c : ι → ℤ) (d : κ → ℤ)
    (h : ∀ k, -m * unit k = (∑ i, c i * g i k) + ∑ j, d j * r j k) :
    (-m) • evaluate v unit =
      (∑ i, c i • evaluate v (g i)) + ∑ j, d j • evaluate v (r j) := by
  have h' := congrArg (evaluate v) (funext h)
  simpa only [evaluate_scalar, evaluate_add, evaluate_sum] using h'

end Evaluation

section Stable

open OAI.LinearAlgebra.TensorSpectrum

variable {S : Type*} [CommSemiring S] [PartialOrder S]

private theorem nsmul_le_nsmul_of_add
    (hadd : ∀ a b c : S, a ≤ b → a + c ≤ b + c)
    {a b : S} (h : a ≤ b) (n : ℕ) : n • a ≤ n • b := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [succ_nsmul]
      exact (hadd _ _ _ ih).trans (by
        simpa only [add_comm] using hadd _ _ (n • b) h)

private theorem sum_le_sum_of_add {ι : Type*}
    (hadd : ∀ a b c : S, a ≤ b → a + c ≤ b + c)
    (F : Finset ι) (a b : ι → S) (h : ∀ i ∈ F, a i ≤ b i) :
    ∑ i ∈ F, a i ≤ ∑ i ∈ F, b i := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F hi ih =>
      simp only [Finset.sum_insert hi]
      apply (hadd _ _ _ (h i (Finset.mem_insert_self _ _))).trans
      have hF := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      simpa only [add_comm] using hadd _ _ (b i) hF

omit [PartialOrder S] in
private theorem embed_natCast (m : ℕ) :
    StableGroup.embed (S := S) (m : S) = m • StableGroup.embed (S := S) 1 := by
  have h := (StableGroup.embed (S := S)).map_nsmul m 1
  simpa only [nsmul_eq_mul, mul_one] using h

omit [PartialOrder S] in

theorem stable_of_group_balance (m k : ℕ) (T s x y : S)
    (h : (-((m : ℕ) : ℤ)) • StableGroup.embed (S := S) 1 =
      (StableGroup.embed y - StableGroup.embed x) +
        (StableGroup.embed (T * s) - StableGroup.embed ((k : S) * s))) :
    StableEquality ((m : S) + y + T * s) (x + (k : S) * s) := by
  apply (StableGroup.embed_eq_embed_iff _ _).mp
  rw [(StableGroup.embed (S := S)).map_add ((m : S) + y) (T * s),
    (StableGroup.embed (S := S)).map_add (m : S) y,
    (StableGroup.embed (S := S)).map_add x ((k : S) * s)]
  have hm : (-((m : ℕ) : ℤ)) • StableGroup.embed (S := S) 1 =
      -StableGroup.embed (S := S) (m : S) := by
    rw [neg_smul, natCast_zsmul, ← embed_natCast]
  rw [hm] at h
  have h' := congrArg (fun z => StableGroup.embed (S := S) (m : S) +
    StableGroup.embed x + StableGroup.embed ((k : S) * s) + z) h
  have heq : StableGroup.embed x + StableGroup.embed ((k : S) * s) =
      StableGroup.embed (S := S) (m : S) + StableGroup.embed y +
        StableGroup.embed (T * s) := by
    convert h' using 1 <;> abel
  exact heq.symm

theorem stable_certificate_of_integer_cone
    {ι κ : Type u} [Fintype ι] [Fintype κ] {n : ℕ}
    (hadd : ∀ a b c : S, a ≤ b → a + c ≤ b + c)
    (v : Fin n → S) (g : ι → Fin n → ℤ) (r : κ → Fin n → ℤ)
    (unit : Fin n → ℤ) (m k : ℕ) (T : S)
    (c : ι → ℤ) (d : κ → ℤ) (hc : ∀ i, 0 ≤ c i)
    (x y s : ι → S) (hxy : ∀ i, x i ≤ y i)
    (hunit : evaluate (fun j => StableGroup.embed (v j)) unit = StableGroup.embed 1)
    (hg : ∀ i, evaluate (fun j => StableGroup.embed (v j)) (g i) =
      (StableGroup.embed (y i) - StableGroup.embed (x i)) +
      (StableGroup.embed (T * s i) - StableGroup.embed ((k : S) * s i)))
    (hr : ∀ j, evaluate (fun j => StableGroup.embed (v j)) (r j) = 0)
    (hcertificate : ∀ j, -((m : ℕ) : ℤ) * unit j =
      (∑ i, c i * g i j) + ∑ q, d q * r q j) :
    ∃ X Y s' : S, X ≤ Y ∧
      StableEquality ((m : S) + Y + T * s') (X + (k : S) * s') := by
  classical
  let cN : ι → ℕ := fun i => (c i).toNat
  have hcN (i : ι) : (cN i : ℤ) = c i := Int.toNat_of_nonneg (hc i)
  let X : S := ∑ i, cN i • x i
  let Y : S := ∑ i, cN i • y i
  let s' : S := ∑ i, cN i • s i
  refine ⟨X, Y, s', ?_, ?_⟩
  · exact sum_le_sum_of_add hadd Finset.univ _ _
      (fun i hi => nsmul_le_nsmul_of_add hadd (hxy i) (cN i))
  · apply stable_of_group_balance m k T s' X Y
    have heq := evaluate_certificate (fun j => StableGroup.embed (v j))
      g r unit (m : ℤ) c d hcertificate
    simp only [hunit, hr, smul_zero, Finset.sum_const_zero, add_zero] at heq
    rw [heq]
    simp_rw [hg]
    have hscale (i : ι) (z : StableGroup S) : c i • z = cN i • z := by
      rw [← hcN i, natCast_zsmul]
    simp_rw [hscale, smul_add, smul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    have hsum (a : ι → S) : (∑ i, cN i • StableGroup.embed (a i)) =
        StableGroup.embed (∑ i, cN i • a i) := by
      simp only [map_sum, map_nsmul]
    rw [hsum y, hsum x, hsum (fun i => T * s i), hsum (fun i => (k : S) * s i)]
    have hmul (a : S) : (∑ i, cN i • (a * s i)) = a * s' := by
      dsimp [s']
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [nsmul_eq_mul]
      ring
    rw [hmul T, hmul (k : S)]

end Stable

end OAI.LinearAlgebra.TensorSpectrum.AdditiveCone
end

section

open scoped BigOperators

namespace OAI.LinearAlgebra.TensorSpectrum

open OAI.LinearAlgebra.TensorSpectrum.AdditiveCone

namespace FiniteStateEncoding

variable {S : Type*} [CommSemiring S] [PartialOrder S]

noncomputable def coordinateEquiv (U : Finset S) :=
  Fintype.equivFin {s : S // s ∈ U}

noncomputable def coordinate (U : Finset S)
    (j : Fin (Fintype.card {s : S // s ∈ U})) : S :=
  ((coordinateEquiv U).symm j).val

noncomputable def basis (U : Finset S) (s : S) :
    Fin (Fintype.card {s : S // s ∈ U}) → ℤ := by
  classical
  exact if hs : s ∈ U then Pi.single (coordinateEquiv U ⟨s, hs⟩) 1 else 0

def realEvaluate {n : ℕ} (L : Fin n → ℝ) (z : Fin n → ℤ) : ℝ :=
  ∑ j, (z j : ℝ) * L j

theorem realEvaluate_sub {n : ℕ} (L : Fin n → ℝ) (a b : Fin n → ℤ) :
    realEvaluate L (fun j => a j - b j) = realEvaluate L a - realEvaluate L b := by
  simp [realEvaluate, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

theorem realEvaluate_scalar {n : ℕ} (L : Fin n → ℝ) (c : ℤ) (a : Fin n → ℤ) :
    realEvaluate L (fun j => c * a j) = (c : ℝ) * realEvaluate L a := by
  simp [realEvaluate, Int.cast_mul, mul_assoc, Finset.mul_sum]

theorem evaluate_sub {G : Type*} [AddCommGroup G] {n : ℕ}
    (v : Fin n → G) (a b : Fin n → ℤ) :
    evaluate v (fun j => a j - b j) = evaluate v a - evaluate v b := by
  simp only [evaluate, sub_eq_add_neg, add_zsmul, neg_zsmul,
    Finset.sum_add_distrib, Finset.sum_neg_distrib]

omit [CommSemiring S] [PartialOrder S] in
theorem evaluate_basis_index {G : Type*} [AddCommGroup G]
    (U : Finset S) (v : Fin (Fintype.card {s : S // s ∈ U}) → G)
    (s : S) (hs : s ∈ U) :
    evaluate v (basis U s) = v (coordinateEquiv U ⟨s, hs⟩) := by
  classical
  rw [basis, dite_eq_left hs]
  unfold evaluate
  rw [Fintype.sum_eq_single (coordinateEquiv U ⟨s, hs⟩),
    Pi.single_eq_same, one_zsmul]
  intro j hj
  rw [Pi.single_eq_of_ne hj, zero_zsmul]

omit [PartialOrder S] in
theorem evaluate_basis (U : Finset S) (s : S) (hs : s ∈ U) :
    evaluate (fun j => StableGroup.embed (coordinate U j)) (basis U s) =
      StableGroup.embed s := by
  rw [evaluate_basis_index U _ s hs]
  simp [coordinate]

omit [PartialOrder S] in
theorem embed_nat_mul (n : ℕ) (s : S) :
    (n : ℤ) • StableGroup.embed s = StableGroup.embed ((n : S) * s) := by
  rw [natCast_zsmul]
  simpa only [nsmul_eq_mul] using ((StableGroup.embed (S := S)).map_nsmul n s).symm

abbrev InequalityIndex (U : Finset S) (F : Finset (StateConstraint S)) :=
  {s : S // s ∈ U} ⊕ ({s : S // s ∈ U} ⊕ {c : StateConstraint S // c ∈ F})

noncomputable def inequality (T : S) (k : ℕ) (R : S → ℕ)
    (U : Finset S) (F : Finset (StateConstraint S)) :
    InequalityIndex U F → Fin (Fintype.card {s : S // s ∈ U}) → ℤ
  | .inl s => basis U s.val
  | .inr (.inl s) => fun j => (R s.val : ℤ) * basis U 1 j - basis U s.val j
  | .inr (.inr c) => match c.val with
    | .order x y _ => fun j => basis U y j - basis U x j
    | .detect s => fun j => basis U (T * s) j - (k : ℤ) * basis U s j
    | _ => 0

noncomputable def relation (U : Finset S) (F : Finset (StateConstraint S)) :
    {c : StateConstraint S // c ∈ F} → Fin (Fintype.card {s : S // s ∈ U}) → ℤ
  | ⟨.zero, _⟩ => basis U 0
  | ⟨.add x y, _⟩ => fun j => basis U (x + y) j - basis U x j - basis U y j
  | _ => 0

def leftElement (U : Finset S) (F : Finset (StateConstraint S)) :
    InequalityIndex U F → S
  | .inl _ => 0
  | .inr (.inl s) => s.val
  | .inr (.inr c) => match c.val with
    | .order x _ _ => x
    | _ => 0

def rightElement (R : S → ℕ) (U : Finset S) (F : Finset (StateConstraint S)) :
    InequalityIndex U F → S
  | .inl s => s.val
  | .inr (.inl s) => (R s.val : S)
  | .inr (.inr c) => match c.val with
    | .order _ y _ => y
    | _ => 0

def detectionElement (U : Finset S) (F : Finset (StateConstraint S)) :
    InequalityIndex U F → S
  | .inr (.inr ⟨.detect s, _⟩) => s
  | _ => 0

theorem left_le_right (R : S → ℕ) (U : Finset S) (F : Finset (StateConstraint S))
    (hzero : ∀ s : S, 0 ≤ s) (hR : ∀ s : S, s ≤ (R s : S)) :
    ∀ i, leftElement U F i ≤ rightElement R U F i := by
  rintro (s | (s | ⟨c, hc⟩))
  · exact hzero s.val
  · exact hR s.val
  · cases c <;> simp only [leftElement, rightElement, le_refl]
    assumption

theorem inequality_evaluate (T : S) (k : ℕ) (R : S → ℕ)
    (U : Finset S) (F : Finset (StateConstraint S)) (h1 : 1 ∈ U)
    (hcoords : ∀ c ∈ F, c.coordinates T ⊆ U) :
    ∀ i, evaluate (fun j => StableGroup.embed (coordinate U j))
        (inequality T k R U F i) =
      (StableGroup.embed (rightElement R U F i) -
        StableGroup.embed (leftElement U F i)) +
      (StableGroup.embed (T * detectionElement U F i) -
        StableGroup.embed ((k : S) * detectionElement U F i)) := by
  rintro (s | (s | ⟨c, hc⟩))
  · simpa only [inequality, rightElement, leftElement, detectionElement,
      mul_zero, map_zero, sub_zero, sub_self, add_zero] using evaluate_basis U s.val s.property
  · simp only [inequality, rightElement, leftElement, detectionElement,
      evaluate_sub, evaluate_scalar, evaluate_basis U 1 h1,
      evaluate_basis U s.val s.property, embed_nat_mul, mul_one,
      mul_zero, map_zero, sub_self, add_zero]
  · cases c with
    | zero => simp [inequality, rightElement, leftElement, detectionElement, evaluate]
    | one => simp [inequality, rightElement, leftElement, detectionElement, evaluate]
    | add x y => simp [inequality, rightElement, leftElement, detectionElement, evaluate]
    | order x y hxy =>
      have hx : x ∈ U := hcoords (.order x y hxy) hc (by simp [StateConstraint.coordinates])
      have hy : y ∈ U := hcoords (.order x y hxy) hc (by simp [StateConstraint.coordinates])
      simp only [inequality, rightElement, leftElement, detectionElement,
        evaluate_sub, evaluate_basis U x hx, evaluate_basis U y hy,
        mul_zero, map_zero, sub_self, add_zero]
    | detect s =>
      have hs : s ∈ U := hcoords (.detect s) hc (by simp [StateConstraint.coordinates])
      have hTs : T * s ∈ U := hcoords (.detect s) hc (by simp [StateConstraint.coordinates])
      simp only [inequality, rightElement, leftElement, detectionElement,
        evaluate_sub, evaluate_scalar, evaluate_basis U s hs,
        evaluate_basis U (T * s) hTs, embed_nat_mul, map_zero, sub_self, zero_add]

theorem relation_evaluate (T : S) (U : Finset S) (F : Finset (StateConstraint S))
    (h0 : 0 ∈ U) (hcoords : ∀ c ∈ F, c.coordinates T ⊆ U) :
    ∀ c, evaluate (fun j => StableGroup.embed (coordinate U j)) (relation U F c) = 0 := by
  rintro ⟨c, hc⟩
  cases c with
  | zero => simpa only [relation, map_zero] using evaluate_basis U 0 h0
  | one => simp [relation, evaluate]
  | add x y =>
    have hx : x ∈ U := hcoords (.add x y) hc (by simp [StateConstraint.coordinates])
    have hy : y ∈ U := hcoords (.add x y) hc (by simp [StateConstraint.coordinates])
    have hxy : x + y ∈ U := hcoords (.add x y) hc (by simp [StateConstraint.coordinates])
    simp only [relation, evaluate_sub, evaluate_basis U x hx,
      evaluate_basis U y hy, evaluate_basis U (x + y) hxy]
    rw [(StableGroup.embed (S := S)).map_add x y]
    abel
  | order x y hxy => simp [relation, evaluate]
  | detect s => simp [relation, evaluate]

theorem no_normalized_functional (T : S) (k : ℕ) (R : S → ℕ)
    (U : Finset S) (F : Finset (StateConstraint S))
    (hinconsistent : ¬ ∃ f : S → ℝ,
      (∀ s ∈ U, f s ∈ Set.Icc 0 (R s : ℝ)) ∧ ∀ c ∈ F, c.Holds T k f) :
    ¬ ∃ L : Fin (Fintype.card {s : S // s ∈ U}) → ℝ,
      realEvaluate L (basis U 1) = 1 ∧
      (∀ i, 0 ≤ realEvaluate L (inequality T k R U F i)) ∧
      (∀ c, realEvaluate L (relation U F c) = 0) := by
  rintro ⟨L, hunit, hineq, hrel⟩
  let f : S → ℝ := fun s => realEvaluate L (basis U s)
  apply hinconsistent
  refine ⟨f, ?_, ?_⟩
  · intro s hs
    have hlo := hineq (.inl ⟨s, hs⟩)
    have hhi := hineq (.inr (.inl ⟨s, hs⟩))
    change 0 ≤ f s at hlo
    change 0 ≤ realEvaluate L (fun j => (R s : ℤ) * basis U 1 j - basis U s j) at hhi
    rw [realEvaluate_sub, realEvaluate_scalar, hunit] at hhi
    simp only [Int.cast_natCast, mul_one] at hhi
    exact ⟨hlo, by change f s ≤ (R s : ℝ); change 0 ≤ (R s : ℝ) - f s at hhi; linarith⟩
  · intro c hc
    cases c with
    | zero => exact hrel ⟨.zero, hc⟩
    | one => exact hunit
    | add x y =>
      have h := hrel ⟨.add x y, hc⟩
      change realEvaluate L (fun j => basis U (x + y) j - basis U x j - basis U y j) = 0 at h
      rw [realEvaluate_sub, realEvaluate_sub] at h
      change f (x + y) - f x - f y = 0 at h
      change f (x + y) = f x + f y
      linarith
    | order x y hxy =>
      have h := hineq (.inr (.inr ⟨.order x y hxy, hc⟩))
      change 0 ≤ realEvaluate L (fun j => basis U y j - basis U x j) at h
      rw [realEvaluate_sub] at h
      change 0 ≤ f y - f x at h
      change f x ≤ f y
      linarith
    | detect s =>
      have h := hineq (.inr (.inr ⟨.detect s, hc⟩))
      change 0 ≤ realEvaluate L (fun j => basis U (T * s) j - (k : ℤ) * basis U s j) at h
      rw [realEvaluate_sub, realEvaluate_scalar] at h
      simp only [Int.cast_natCast] at h
      change 0 ≤ f (T * s) - (k : ℝ) * f s at h
      change (k : ℝ) * f s ≤ f (T * s)
      linarith

end FiniteStateEncoding

variable {S : Type*} [CommSemiring S] [PartialOrder S]

theorem catalyst_of_no_state (T : S) (k : ℕ) (R : S → ℕ)
    (hadd : ∀ a b c : S, a ≤ b → a + c ≤ b + c)
    (hzero : ∀ s : S, 0 ≤ s) (hR : ∀ s : S, s ≤ (R s : S))
    (hnone : stateSet T k = ∅) :
    ∃ m : ℕ, 0 < m ∧ ∃ D s : S, D + (m : S) + T * s ≤ D + (k : S) * s := by
  classical
  obtain ⟨F, U, h0, h1, hcoords, hbad⟩ := finite_coordinate_obstruction T k R hnone
  let g := FiniteStateEncoding.inequality T k R U F
  let r := FiniteStateEncoding.relation U F
  let unit := FiniteStateEncoding.basis U (1 : S)
  obtain ⟨m, hm, c, d, hc, hcertificate⟩ :=
    integer_cone_certificate_of_no_state g r unit
      (FiniteStateEncoding.no_normalized_functional T k R U F hbad)
  have hmNat : 0 < m.toNat := by omega
  have hmCast : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (le_of_lt hm)
  obtain ⟨X, Y, s, hXY, hstable⟩ := stable_certificate_of_integer_cone hadd
    (FiniteStateEncoding.coordinate U) g r unit m.toNat k T c d hc
    (FiniteStateEncoding.leftElement U F) (FiniteStateEncoding.rightElement R U F)
    (FiniteStateEncoding.detectionElement U F)
    (FiniteStateEncoding.left_le_right R U F hzero hR)
    (FiniteStateEncoding.evaluate_basis U 1 h1)
    (FiniteStateEncoding.inequality_evaluate T k R U F h1 hcoords)
    (FiniteStateEncoding.relation_evaluate T U F h0 hcoords)
    (by simpa only [hmCast] using hcertificate)
  obtain ⟨D, hD⟩ := stable_certificate_to_catalyst hadd hXY hstable
  exact ⟨m.toNat, hmNat, D, s, hD⟩

end OAI.LinearAlgebra.TensorSpectrum
end

section
section

open scoped NNReal
open Set

namespace OAI.LinearAlgebra.MatrixExponent.Spectrum

def points (T : Type*) [CommSemiring T] [PartialOrder T] : Set (T → ℝ≥0) :=
  {v | ∃ g : T →+* ℝ≥0, Monotone g ∧ ⇑g = v}

variable {S T : Type*} [CommSemiring T] [PartialOrder T]

private theorem closed_points : IsClosed (points T) := by
  have heq : points T =
      {v | v 0 = 0 ∧ v 1 = 1 ∧ (∀ x y, v (x + y) = v x + v y) ∧
        (∀ x y, v (x * y) = v x * v y) ∧ Monotone v} := by
    ext v
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨map_zero g, map_one g, map_add g, map_mul g, hg⟩
    · rintro ⟨hz, ho, ha, hm, hv⟩
      exact ⟨{toFun := v, map_zero' := hz, map_one' := ho, map_add' := ha, map_mul' := hm},
        hv, rfl⟩
  rw [heq]
  simp only [ofPred_and, ofPred_forall]
  refine (isClosed_eq (continuous_apply 0) continuous_const).inter <|
    (isClosed_eq (continuous_apply 1) continuous_const).inter <|
    IsClosed.inter ?_ (IsClosed.inter ?_ isClosed_monotone)
  · exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (continuous_apply _) ((continuous_apply x).add (continuous_apply y))
  · exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (continuous_apply _) ((continuous_apply x).mul (continuous_apply y))

theorem compact_points (hbound : ∀ a : T, ∃ n : ℕ, a ≤ (n : T)) :
    IsCompact (points T) := by
  choose R hR using hbound
  have box : IsCompact {v : T → ℝ≥0 | ∀ a, v a ∈ Icc 0 (R a : ℝ≥0)} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  refine box.of_isClosed_subset closed_points ?_
  rintro _ ⟨g, hg, rfl⟩ a
  exact ⟨zero_le, by simpa only [map_natCast] using hg (hR a)⟩

theorem separated (hbound : ∀ a : T, ∃ n : ℕ, a ≤ (n : T)) (i : S → T) (f : S → ℝ≥0)
    (h : ¬ ∃ g : T →+* ℝ≥0, Monotone g ∧ ∀ a, g (i a) = f a) :
    ∃ (U : Finset S) (ε : ℝ), 0 < ε ∧ ∀ g : T →+* ℝ≥0, Monotone g →
      ε ≤ ∑ a ∈ U, ((g (i a) : ℝ) - f a) ^ 2 := by
  classical
  by_cases hn : (points T).Nonempty
  swap
  · exact ⟨∅, 1, zero_lt_one, fun g hg => (hn ⟨g, g, hg, rfl⟩).elim⟩
  have hc := compact_points hbound
  let V (a : S) := {v : T → ℝ≥0 | v (i a) ≠ f a}
  have hopen (a : S) : IsOpen (V a) := isOpen_ne_fun (continuous_apply _) continuous_const
  have hcover : points T ⊆ ⋃ a, V a := by
    rintro _ ⟨g, hg, rfl⟩
    apply mem_iUnion.mpr
    exact not_forall.mp (fun heq => h ⟨g, hg, heq⟩)
  obtain ⟨U, hU⟩ := hc.elim_finite_subcover V hopen hcover
  let d (v : T → ℝ≥0) := ∑ a ∈ U, ((v (i a) : ℝ) - f a) ^ 2
  have hd : Continuous d := by unfold d; fun_prop
  obtain ⟨v, hv, hmin⟩ := hc.exists_isMinOn hn hd.continuousOn
  refine ⟨U, d v, ?_, fun g hg => hmin ⟨g, hg, rfl⟩⟩
  obtain ⟨a, ha, hne⟩ := mem_iUnion₂.mp (hU hv)
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨a, ha,
    sq_pos_of_ne_zero (sub_ne_zero.mpr (fun heq => hne (Subtype.ext heq)))⟩

end OAI.LinearAlgebra.MatrixExponent.Spectrum
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Spectrum

variable {S : Type*} [CommSemiring S] [PartialOrder S]

theorem absorb
    (hadd : ∀ a b c : S, a ≤ b → a + c ≤ b + c)
    (hmul : ∀ a b c : S, a ≤ b → c * a ≤ c * b)
    (hzero : ∀ a : S, 0 ≤ a)
    (hbound : ∀ a : S, ∃ n : ℕ, a ≤ (n : S))
    {x y D s : S} (hy : 1 ≤ y) (h : D + 1 + x * s ≤ D + y * s) :
    ∃ C : ℕ, ∀ r : ℕ, x ^ r ≤ (C : S) * y ^ r := by
  have iterate (n : ℕ) : D + (n : S) + x * ((n : S) * s) ≤ D + y * ((n : S) * s) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      calc
        _ = (D + (n : S) + x * ((n : S) * s)) + (1 + x * s) := by ring
        _ ≤ (D + y * ((n : S) * s)) + (1 + x * s) := hadd _ _ _ ih
        _ = (D + 1 + x * s) + y * ((n : S) * s) := by ring
        _ ≤ (D + y * s) + y * ((n : S) * s) := hadd _ _ _ h
        _ = _ := by ring
  have le_sum (a b : S) : a ≤ b + a := by
    simpa only [zero_add] using hadd _ _ a (hzero b)
  obtain ⟨n, hn⟩ := hbound (x * (D + 1))
  let t := (n : S) * s + (D + 1)
  have ht : 1 ≤ t := (le_sum 1 D).trans (le_sum _ _)
  have hD : D ≤ y * (D + 1) := calc
    D ≤ 1 + D := le_sum D 1
    _ = (D + 1) * 1 := by ring
    _ ≤ (D + 1) * y := hmul _ _ _ hy
    _ = y * (D + 1) := mul_comm _ _
  have hcat : x * t ≤ y * t := calc
    x * t = x * (D + 1) + x * ((n : S) * s) := by unfold t; ring
    _ ≤ D + (n : S) + x * ((n : S) * s) := hadd _ _ _ (hn.trans (le_sum _ _))
    _ ≤ D + y * ((n : S) * s) := iterate n
    _ ≤ y * (D + 1) + y * ((n : S) * s) := hadd _ _ _ hD
    _ = y * t := by unfold t; ring
  obtain ⟨C, hC⟩ := hbound t
  refine ⟨C, fun r => ?_⟩
  calc
    x ^ r = x ^ r * 1 := (mul_one _).symm
    _ ≤ x ^ r * t := hmul _ _ _ ht
    _ ≤ y ^ r * t := TensorSpectrum.catalytic_power_iteration hmul hcat r
    _ ≤ y ^ r * (C : S) := hmul _ _ _ hC
    _ = (C : S) * y ^ r := mul_comm _ _

end OAI.LinearAlgebra.MatrixExponent.Spectrum
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Spectrum

open scoped NNReal

variable {S : Type*} [CommSemiring S] [PartialOrder S]
variable (hadd : ∀ a b c : S, a ≤ b → a + c ≤ b + c)
variable (hmul : ∀ a b c : S, a ≤ b → c * a ≤ c * b)
variable {x y : S}

private def extended (x y a b : S) : Prop :=
  ∃ t : S, a + x * t ≤ b + y * t

private theorem extend {a b : S} (h : a ≤ b) : extended x y a b :=
  ⟨0, by simpa using h⟩

include hadd in
private theorem chain {a b c : S} (h : extended x y a b) (k : extended x y b c) :
    extended x y a c := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨t, ht⟩ := k
  refine ⟨s + t, ?_⟩
  calc
    a + x * (s + t) = (a + x * s) + x * t := by ring
    _ ≤ (b + y * s) + x * t := hadd _ _ _ hs
    _ = (b + x * t) + y * s := by ring
    _ ≤ (c + y * t) + y * s := hadd _ _ _ ht
    _ = c + y * (s + t) := by ring

include hadd in
private theorem extAdd {a b : S} (c : S) (h : extended x y a b) :
    extended x y (a + c) (b + c) := by
  obtain ⟨s, hs⟩ := h
  exact ⟨s, by simpa only [add_right_comm _ c] using hadd _ _ c hs⟩

include hmul in
private theorem extMul {a b : S} (c : S) (h : extended x y a b) :
    extended x y (c * a) (c * b) := by
  obtain ⟨s, hs⟩ := h
  exact ⟨c * s, by simpa only [mul_add, mul_left_comm c] using hmul _ _ c hs⟩

private def con (x y : S) : RingCon S where
  r a b := extended x y a b ∧ extended x y b a
  iseqv := ⟨fun _ => ⟨extend le_rfl, extend le_rfl⟩, fun h => h.symm,
    fun h k => ⟨chain hadd h.1 k.1, chain hadd k.2 h.2⟩⟩
  add' := by
    have f {a b c d : S} (h : extended x y a b) (k : extended x y c d) :
        extended x y (a + c) (b + d) :=
      chain hadd (extAdd hadd c h) (by simpa only [add_comm _ b] using extAdd hadd b k)
    exact fun _ _ _ _ h k => ⟨f h.1 k.1, f h.2 k.2⟩
  mul' := by
    have f {a b c d : S} (h : extended x y a b) (k : extended x y c d) :
        extended x y (a * c) (b * d) :=
      chain hadd (extMul hmul a k) (by simpa only [mul_comm d] using extMul hmul d h)
    exact fun _ _ _ _ h k => ⟨f h.1 k.1, f h.2 k.2⟩

private abbrev quotientOrder (x y : S) : PartialOrder (con hadd hmul x y).Quotient where
  le := Quotient.lift₂ (extended x y) fun _ _ _ _ h k => propext
    ⟨fun t => chain hadd h.2 (chain hadd t k.1),
     fun t => chain hadd h.1 (chain hadd t k.2)⟩
  le_refl a := Quotient.inductionOn a fun _ => extend le_rfl
  le_trans a b c := Quotient.inductionOn₃ a b c fun _ _ _ => chain hadd
  le_antisymm a b := Quotient.inductionOn₂ a b fun _ _ h k => Quotient.sound ⟨h, k⟩

include hadd hmul in

theorem strictComparison
    (hzero : ∀ a : S, 0 ≤ a) (hunit : ∀ a : S, a ≠ 0 → 1 ≤ a)
    (hbound : ∀ a : S, ∃ n : ℕ, a ≤ (n : S)) (hy : y ≠ 0)
    (h : ∀ f : S →+* ℝ≥0, Monotone f → f x < f y) :
    ∃ C : ℕ, ∀ r : ℕ, x ^ r ≤ (C : S) * y ^ r := by
  let q := con hadd hmul x y
  let : PartialOrder q.Quotient := quotientOrder hadd hmul x y
  have mono : Monotone q.mk' := fun _ _ h => extend h
  have rev : q.mk' y ≤ q.mk' x := ⟨1, by simp [add_comm]⟩
  have add' : ∀ a b c : q.Quotient, a ≤ b → a + c ≤ b + c :=
    fun a b c => Quotient.inductionOn₃ a b c fun _ _ c => extAdd hadd c
  have mul' : ∀ c : q.Quotient, Monotone (fun a => c * a) :=
    fun c a b => Quotient.inductionOn₃ a b c fun _ _ c => extMul hmul c
  have zero' : ∀ a : q.Quotient, 0 ≤ a :=
    fun a => Quotient.inductionOn a fun a => mono (hzero a)
  have unit' : ∀ a : q.Quotient, a ≠ 0 → 1 ≤ a := by
    rintro a ha
    obtain ⟨a, rfl⟩ := q.mk'_surjective a
    exact mono (hunit a (fun e => ha (by simp [e])))
  have bound' : ∀ a : q.Quotient, ∃ n : ℕ, a ≤ (n : q.Quotient) := by
    intro a
    obtain ⟨a, rfl⟩ := q.mk'_surjective a
    obtain ⟨n, hn⟩ := hbound a
    exact ⟨n, by simpa using mono hn⟩
  choose R hR using bound'
  have hempty : TensorSpectrum.stateSet (0 : q.Quotient) 0 = ∅ := by
    apply Set.not_nonempty_iff_eq_empty.mp
    intro hne
    obtain ⟨f, hf, _⟩ := TensorSpectrum.exists_nnreal_character_of_nonempty_stateSet
      0 0 R zero' unit' hR mul' hne
    exact (h (f.comp q.mk') (hf.comp mono)).not_ge (hf rev)
  obtain ⟨m, hm, D, _, hg⟩ := TensorSpectrum.catalyst_of_no_state
    0 0 R add' zero' hR hempty
  simp only [Nat.cast_zero, zero_mul, add_zero] at hg
  obtain ⟨d, rfl⟩ := q.mk'_surjective D
  have h1 : (1 : S) ≤ (m : S) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    simpa [Nat.cast_succ] using hadd _ _ 1 (hzero (n : S))
  have step : q.mk' (d + 1) ≤ q.mk' d := by
    refine le_trans ?_ hg
    simpa [add_comm] using mono (hadd _ _ d h1)
  obtain ⟨s, hs⟩ := step
  exact absorb hadd hmul hzero hbound (hunit y hy) hs

end OAI.LinearAlgebra.MatrixExponent.Spectrum
end
end

section
section

open scoped NNReal
open Set

namespace OAI.LinearAlgebra.MatrixExponent.Spectrum

private theorem amplify {x y z : ℝ≥0} (h : x < y) (hz : 0 < z) :
    ∃ m : ℕ, x ^ m * z < y ^ m := by
  have hy : 0 < y := zero_le.trans_lt h
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hz) ((div_lt_one hy).mpr h)
  rw [div_pow, div_lt_div_iff₀ (pow_pos hy m) hz, one_mul] at hm
  exact ⟨m, hm⟩

private theorem extend_gain {x y z : ℝ≥0} {m n : ℕ} (h : x < y)
    (hm : x ^ m * z < y ^ m) (hmn : m ≤ n) : x ^ n * z < y ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [pow_add, pow_add, mul_right_comm]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le h.le k) zero_le).trans_lt
    (mul_lt_mul_of_pos_right hm (pow_pos (zero_le.trans_lt h) k))

theorem uniform_margin {S I : Type*} [CommSemiring S] [PartialOrder S]
    (hbound : ∀ a : S, ∃ n : ℕ, a ≤ (n : S)) (D : S) (W : I → S) (d : ℕ) (hd : 0 < d)
    (hW : ∀ i, (1 : S) ≤ W i)
    (hgap : ∀ g : S →+* ℝ≥0, Monotone g → ∃ i, g D < g (W i) ^ d) (L : ℕ) :
    ∃ n p : ℕ, 0 < n ∧ p + L < d * n ∧ ∀ g : S →+* ℝ≥0, Monotone g →
      ∃ i, g D ^ n < g (W i) ^ p := by
  classical
  let V (j : I × ℕ) := {v : S → ℝ≥0 | v D < v (W j.1) ^ d ∧
    v D ^ j.2 * v (W j.1) ^ (L + 1) < (v (W j.1) ^ d) ^ j.2}
  have hopen (j : I × ℕ) : IsOpen (V j) := by
    unfold V
    rw [ofPred_and]
    exact (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))
  have hcover : points S ⊆ ⋃ j, V j := by
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨i, hi⟩ := hgap g hg
    have hw : 1 ≤ g (W i) := by simpa only [map_one] using hg (hW i)
    obtain ⟨m, hm⟩ := amplify hi (pow_pos (zero_lt_one.trans_le hw) (L + 1))
    exact mem_iUnion.mpr ⟨(i, m), hi, hm⟩
  obtain ⟨U, hU⟩ := (compact_points hbound).elim_finite_subcover V hopen hcover
  let n := U.sup Prod.snd + L + 1
  have hn : L + 1 ≤ n := by unfold n; omega
  have hdn := hn.trans (Nat.le_mul_of_pos_left n hd)
  refine ⟨n, d * n - (L + 1), by omega, by omega, ?_⟩
  intro g hg
  obtain ⟨⟨i, m⟩, hj, hi, hm⟩ := mem_iUnion₂.mp (hU ⟨g, hg, rfl⟩)
  have hmn : m ≤ U.sup Prod.snd := Finset.le_sup (f := Prod.snd) hj
  have h := extend_gain hi hm (show m ≤ n by unfold n; omega)
  refine ⟨i, lt_of_mul_lt_mul_right (a := g (W i) ^ (L + 1)) ?_ zero_le⟩
  rw [pow_sub_mul_pow _ hdn, pow_mul]
  exact h

end OAI.LinearAlgebra.MatrixExponent.Spectrum
end

section

open scoped NNReal
open Finset

namespace OAI.LinearAlgebra.MatrixExponent.Spectrum

variable {S I : Type*} [CommSemiring S] [PartialOrder S] [Fintype I]

private theorem profile_bound [AddLeftMono S] [MulLeftMono S]
    (hzero : ∀ a : S, 0 ≤ a) (W : I → S) (hW : ∀ i, (1 : S) ≤ W i)
    (hconn : (2 : S) ≤ ∏ i, W i) (p : ℕ) :
    ∃ H : Finset (I → ℕ), (∀ h ∈ H, ∑ i, h i ≤ p + Fintype.card I * (Fintype.card I + 1)) ∧
      ∀ z : ℕ, 0 < z → (∑ i, W i ^ p) ^ z ≤ ∑ h ∈ H, ∏ i, W i ^ (h i * z) := by
  classical
  let k := Fintype.card I
  let B := p + k * (k + 1)
  let H := (Fintype.piFinset (fun _ : I => range (B + 1))).filter
    (fun h => (∀ i, k ≤ h i) ∧ ∑ i, h i ≤ B)
  refine ⟨H, fun _ hh => (mem_filter.mp hh).2.2, fun z hz => ?_⟩
  let A := ∑ h ∈ H, ∏ i, W i ^ ((h i - k) * z)
  have term (f : Fin z → I) : (∏ j, W (f j) ^ p) ≤ A := by
    let count (i : I) := (univ.filter (fun j => f j = i)).card
    have hc : ∑ i, count i = z := by
      simpa only [card_univ, Fintype.card_fin] using
        (card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := f) (by simp)).symm
    let h (i : I) := p * count i / z + (k + 1)
    have hform (i : I) : h i = k + (p * count i / z + 1) :=
      Nat.add_left_comm _ _ _
    have hs : ∑ i, h i ≤ B := by
      have hh : ∑ i, p * count i / z ≤ p := by
        apply Nat.le_of_mul_le_mul_right _ hz
        rw [sum_mul]
        calc
          _ ≤ ∑ i, p * count i := sum_le_sum fun _ _ => Nat.div_mul_le_self _ _
          _ = _ := by rw [← mul_sum, hc]
      simpa only [h, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, ← mul_add]
        using Nat.add_le_add_right hh (k * (k + 1))
    have hh : h ∈ H := by
      have hk (i : I) : k ≤ h i := by rw [hform]; exact Nat.le_add_right _ _
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, hk, hs⟩
      intro i
      exact mem_range.mpr (Nat.lt_succ_of_le ((single_le_sum (fun _ _ => Nat.zero_le _)
        (mem_univ i)).trans hs))
    calc
      _ = ∏ i, W i ^ (p * count i) := by
        rw [← prod_fiberwise' univ f (fun i => W i ^ p)]
        simp only [prod_const, pow_mul, count]
      _ ≤ ∏ i, W i ^ ((h i - k) * z) := by
        apply prod_le_prod
        intro i _
        apply pow_le_pow_right' (hW i)
        rw [hform, Nat.add_sub_cancel_left, mul_comm _ z]
        exact (Nat.lt_mul_div_succ _ hz).le
      _ ≤ A := single_le_sum (f := fun h => ∏ i, W i ^ ((h i - k) * z))
        (fun _ _ => hzero _) hh
  have hk : (k : S) ≤ (∏ i, W i) ^ k := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (Nat.lt_two_pow_self (n := k)).le
    calc
      (k : S) ≤ (k : S) + (t : S) := by simpa using add_le_add_right (hzero (t : S)) (k : S)
      _ = (2 : S) ^ k := by rw [← Nat.cast_add, ← ht, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ _ := pow_le_pow_left' hconn k
  calc
    _ = ∑ f : Fin z → I, ∏ j, W (f j) ^ p := Fintype.sum_pow _ _
    _ ≤ ∑ _f : Fin z → I, A := sum_le_sum fun f _ => term f
    _ = (k : S) ^ z * A := by simp [k, nsmul_eq_mul]
    _ ≤ ((∏ i, W i) ^ k) ^ z * A := mul_le_mul_left (pow_le_pow_left' hk z) A
    _ = _ := by
      unfold A
      rw [← pow_mul, ← prod_pow, mul_sum]
      apply sum_congr rfl
      intro h hh
      rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      rw [← pow_add, ← Nat.add_mul, Nat.add_sub_of_le ((mem_filter.mp hh).2.1 i)]

theorem powered_gadget [Nontrivial S] [Nonempty I]
    (hadd : ∀ a b c : S, a ≤ b → a + c ≤ b + c)
    (hmul : ∀ a b c : S, a ≤ b → c * a ≤ c * b)
    (hzero : ∀ a : S, 0 ≤ a) (hunit : ∀ a : S, a ≠ 0 → 1 ≤ a)
    (hbound : ∀ a : S, ∃ n : ℕ, a ≤ (n : S)) (D : S) (W : I → S) (d : ℕ) (hd : 0 < d)
    (hW : ∀ i, (1 : S) ≤ W i)
    (hgap : ∀ g : S →+* ℝ≥0, Monotone g → ∃ i, g D < g (W i) ^ d)
    (hconn : (2 : S) ≤ ∏ i, W i) :
    ∃ (b C : ℕ) (H : Finset (I → ℕ)), 0 < b ∧ (∀ h ∈ H, ∑ i, h i < d * b) ∧
      ∀ z : ℕ, 0 < z → D ^ (b * z) ≤ (C : S) * ∑ h ∈ H, ∏ i, W i ^ (h i * z) := by
  let : AddLeftMono S := ⟨fun c a b h => by simpa only [add_comm] using hadd a b c h⟩
  let : MulLeftMono S := ⟨fun c a b h => hmul a b c h⟩
  obtain ⟨b, p, hb, hp, hprice⟩ :=
    uniform_margin hbound D W d hd hW hgap (Fintype.card I * (Fintype.card I + 1))
  have hy : (∑ i, W i ^ p) ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty I›
    have h : (1 : S) ≤ W i ^ p := by simpa using pow_le_pow_left' (hW i) p
    exact ne_of_gt ((lt_of_le_of_ne (hzero 1) zero_ne_one).trans_le
      (h.trans (single_le_sum (f := fun i => W i ^ p) (fun _ _ => hzero _) (mem_univ i))))
  obtain ⟨C, hC⟩ := strictComparison hadd hmul (x := D ^ b) hzero hunit hbound hy (by
    intro g hg
    obtain ⟨i, hi⟩ := hprice g hg
    simp only [map_pow, map_sum]
    exact hi.trans_le (single_le_sum (f := fun i => g (W i) ^ p) (fun _ _ => zero_le) (mem_univ i)))
  obtain ⟨H, hs, he⟩ := profile_bound hzero W hW hconn p
  refine ⟨b, C, H, hb, fun h hh => (hs h hh).trans_lt hp, fun z hz => ?_⟩
  rw [pow_mul]
  exact (hC z).trans (hmul _ _ _ (he z hz))

end OAI.LinearAlgebra.MatrixExponent.Spectrum
end
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Spectrum

open scoped NNReal

theorem le_of_powers_le {x y : ℝ≥0} {C : ℕ}
    (h : ∀ r : ℕ, x ^ r ≤ (C : ℝ≥0) * y ^ r) : x ≤ y := by
  by_cases hy : y = 0
  · simpa [hy] using h 1
  by_contra! hxy
  have hy' : 0 < y := pos_iff_ne_zero.mpr hy
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (C : ℝ≥0) ((one_lt_div hy').mpr hxy)
  rw [div_pow, lt_div_iff₀ (pow_pos hy' _)] at hr
  exact hr.not_ge (h r)

variable {S T : Type*} [CommSemiring S] [CommSemiring T] [PartialOrder T]

private theorem separate_by_elements (f : S →+* ℝ≥0) (U : Finset S) {ε : ℝ} (he : 0 < ε) :
    ∃ x y : S, f y < f x ∧ ∀ g : S →+* ℝ≥0,
      ε ≤ ∑ a ∈ U, ((g a : ℝ) - f a) ^ 2 → g x < g y := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 ((4 * (U.card : ℝ) + 2) / ε))
  have hn1 := (le_max_left _ _).trans_lt hn
  have hn2 := (div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt hn)
  have hn3 : 4 * (U.card : ℝ) + 2 < (n : ℝ) ^ 2 * ε :=
    hn2.trans_le (mul_le_mul_of_nonneg_right (by nlinarith) he.le)
  let p (a : S) := ⌊(n : ℝ) * (f a : ℝ)⌋₊
  let E (g : S →+* ℝ≥0) := ∑ a ∈ U, ((n : ℝ) * (g a : ℝ) - p a) ^ 2
  have small : E f ≤ U.card := by
    calc
      E f ≤ ∑ _ ∈ U, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro a _
        have hl : (p a : ℝ) ≤ (n : ℝ) * f a := Nat.floor_le (by positivity)
        have hr : (n : ℝ) * f a < (p a : ℝ) + 1 := Nat.lt_floor_add_one _
        nlinarith
      _ = U.card := by simp
  let x := (U.card : S) + 1 + ∑ a ∈ U, 2 * (p a : S) * (n : S) * a
  let y := ∑ a ∈ U, (((n : S) * a) ^ 2 + (p a : S) ^ 2)
  have price (g : S →+* ℝ≥0) : (g y : ℝ) - g x = E g - (U.card + 1) := by
    simp only [x, y, E, map_add, map_sum, map_one, map_mul, map_natCast, map_pow, map_ofNat,
      NNReal.coe_add, NNReal.coe_sum, NNReal.coe_one, NNReal.coe_mul, NNReal.coe_natCast,
      NNReal.coe_pow, NNReal.coe_ofNat]
    rw [sub_add_eq_sub_sub_swap, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by ring
  refine ⟨x, y, NNReal.coe_lt_coe.mp (by linarith [price f]), ?_⟩
  intro g hg
  have large : (n : ℝ) ^ 2 * ε ≤ 2 * E g + 2 * E f := by
    refine (mul_le_mul_of_nonneg_left hg (sq_nonneg _)).trans ?_
    simp only [E, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro a _
    nlinarith only [sq_nonneg ((n : ℝ) * ((g a : ℝ) + f a) - 2 * (p a : ℝ))]
  exact NNReal.coe_lt_coe.mp (by linarith [price g])

theorem extension
    (hadd : ∀ a b c : T, a ≤ b → a + c ≤ b + c)
    (hmul : ∀ a b c : T, a ≤ b → c * a ≤ c * b)
    (hzero : ∀ a : T, 0 ≤ a) (hunit : ∀ a : T, a ≠ 0 → 1 ≤ a)
    (hbound : ∀ a : T, ∃ n : ℕ, a ≤ (n : T))
    (i : S →+* T) (f : S →+* ℝ≥0) (h : ∀ a b, i a ≤ i b → f a ≤ f b) :
    ∃ g : T →+* ℝ≥0, Monotone g ∧ ∀ a, g (i a) = f a := by
  by_contra hn
  obtain ⟨U, ε, he, hgap⟩ := separated hbound i f hn
  obtain ⟨x, y, hf, hg⟩ := separate_by_elements f U he
  have hy : i (y + 1) ≠ 0 := by
    intro e
    have := h (y + 1) 0 (by simp [e])
    simp at this
  have hl (g : T →+* ℝ≥0) (hm : Monotone g) : g (i (x + 1)) < g (i (y + 1)) := by
    have := hg (g.comp i) (hgap g hm)
    simpa only [map_add, map_one, add_lt_add_iff_right, RingHom.comp_apply] using this
  obtain ⟨C, hC⟩ := strictComparison hadd hmul hzero hunit hbound hy hl
  have hxy : f (x + 1) ≤ f (y + 1) := by
    apply le_of_powers_le (C := C)
    intro r
    simpa only [map_pow, map_mul, map_natCast] using
      h ((x + 1) ^ r) ((C : S) * (y + 1) ^ r) (by simpa only [map_pow, map_mul, map_natCast] using hC r)
  exact hf.not_ge (by simpa using hxy)

end OAI.LinearAlgebra.MatrixExponent.Spectrum
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Spectrum

open OAI.LinearAlgebra.TensorSpectrum Set

variable {S I : Type*} [CommSemiring S] [PartialOrder S]

theorem constrained_character
    (hmul : ∀ a b c : S, a ≤ b → c * a ≤ c * b) (hzero : ∀ a : S, 0 ≤ a)
    (A B : I → S) (c : I → ℝ) (fixed : Set I)
    (lower : ∀ x ≠ 0, ∃ i ∈ fixed, A i = 1 ∧ B i = x)
    (upper : ∀ x, ∃ i ∈ fixed, A i = x ∧ B i = 1)
    (hs : ∀ J : Finset I, ∃ f : S →+ ℝ, f 1 = 1 ∧ Monotone f ∧
      ∀ i, i ∈ fixed ∨ i ∈ J → ∀ U, f (A i * U) ≤ c i * f (B i * U)) :
    ∃ g : S →+* ℝ, Monotone g ∧ ∀ i, g (A i) ≤ c i * g (B i) := by
  choose R hR eR h1 using upper
  let C (i : I) : Set (S → ℝ) := {f | ∀ U, f (A i * U) ≤ c i * f (B i * U)}
  let K := stateSet (0 : S) 0 ∩ ⋂ i, C i
  let V := stateSet (0 : S) 0 ∩ ⋂ i ∈ fixed, C i
  have incl : K ⊆ V := fun _ hf => ⟨hf.1, mem_iInter₂.mpr fun i _ => mem_iInter.mp hf.2 i⟩
  have closed (i : I) : IsClosed (C i) := by
    unfold C
    rw [ofPred_forall]
    exact isClosed_iInter fun U =>
      isClosed_le (continuous_apply _) (continuous_const.mul (continuous_apply _))
  have bound (f : S → ℝ) (hf : f ∈ V) (x : S) : 0 ≤ f x ∧ f x ≤ c (R x) := by
    refine ⟨by rw [← hf.1.1]; exact hf.1.2.2.2.1 (hzero x), ?_⟩
    simpa only [eR, h1, mul_one, hf.1.2.1] using mem_iInter₂.mp hf.2 (R x) (hR x) 1
  have hc : IsCompact V := by
    have hb : IsCompact {f : S → ℝ | ∀ x, f x ∈ Icc 0 (c (R x))} :=
      isCompact_pi_infinite fun _ => isCompact_Icc
    exact hb.of_isClosed_subset
      ((stateSet_isClosed 0 0).inter (isClosed_iInter fun i => isClosed_iInter fun _ => closed i))
      bound
  have compact : IsCompact K :=
    hc.of_isClosed_subset ((stateSet_isClosed 0 0).inter (isClosed_iInter closed)) incl
  have ne : K.Nonempty := by
    have hh : (V ∩ ⋂ i, C i).Nonempty := by
      apply hc.inter_iInter_nonempty C closed
      intro J
      obtain ⟨f, h1, hf, hj⟩ := hs J
      exact ⟨f, ⟨⟨f.map_zero, h1, f.map_add, hf, by simp⟩,
        mem_iInter₂.mpr fun i hi => hj i (.inl hi)⟩, mem_iInter₂.mpr fun i hi => hj i (.inr hi)⟩
    obtain ⟨x,hx,hx'⟩ := hh
    exact ⟨x,hx.1,hx'⟩
  have convex : Convex ℝ K := by
    apply (stateSet_convex (0 : S) 0).inter
    apply convex_iInter
    intro i f hf g hg a b ha hb _ U
    change a * f (A i * U) + b * g (A i * U) ≤ c i * (a * f (B i * U) + b * g (B i * U))
    calc
      _ ≤ a * (c i * f (B i * U)) + b * (c i * g (B i * U)) := add_le_add (mul_le_mul_of_nonneg_left (hf U) ha) (mul_le_mul_of_nonneg_left (hg U) hb)
      _ = _ := by ring
  have nat (f : S → ℝ) (hf : f ∈ K) (n : ℕ) (z : S) : f (n * z) = n * f z := by
    let F : S →+ ℝ := { toFun := f, map_zero' := hf.1.1, map_add' := hf.1.2.2.1 }
    change F _ = _ * F _
    rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  have lo (z : S) (hz : z ≠ 0) : ∃ n : ℕ, 0 < n ∧ ∀ f ∈ K, 1 ≤ f (n * z) := by
    obtain ⟨i, _, ha, hb⟩ := lower z hz
    obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (c i))
    refine ⟨n, Nat.cast_pos.mp ((le_max_left _ _).trans_lt hn), fun f hf => ?_⟩
    rw [nat f hf]
    have hl := mem_iInter.mp hf.2 i 1
    simp only [mul_one, ha, hb, hf.1.2.1] at hl
    exact hl.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hn.le) (bound f (incl hf) z).1)
  have pos (f : S → ℝ) (hf : f ∈ K) (z : S) (hz : z ≠ 0) : 0 < f z := by
    obtain ⟨n, _, hn⟩ := lo z hz
    have h := zero_lt_one.trans_le (hn f hf)
    rw [nat f hf] at h
    exact pos_of_mul_pos_right h (Nat.cast_nonneg _)
  have invariant (z : S) (hz : z ≠ 0) : MapsTo (projective z) K K := by
    intro f hf
    have hp := pos f hf z hz
    refine ⟨⟨projective_zero z f hf.1.1, projective_one z f hp.ne', ?_, ?_, ?_⟩, ?_⟩
    · intro x y
      unfold projective
      rw [mul_add, hf.1.2.2.1, add_div]
    · exact fun x y h => div_le_div_of_nonneg_right (hf.1.2.2.2.1 (hmul _ _ _ h)) hp.le
    · simp [projective, hf.1.1]
    · refine mem_iInter.mpr fun i U => ?_
      change f (z * (A i * U)) / f z ≤ c i * (f (z * (B i * U)) / f z)
      rw [mul_left_comm z, mul_left_comm z, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mem_iInter.mp hf.2 i (z * U)) hp.le
  have point : ∃ f ∈ K, ∀ z x, f (z * x) = f z * f x := by
    apply multiplicative_of_finite_common_points K compact fun _ hf => hf.1.1
    apply finite_common_points_of_slice_fixedPoints K ne compact convex (fun _ hf => hf.1.2.1)
      (fun f hf z hz => (pos f hf z hz).ne') invariant
    intro L hL hn hc hv hi z hz
    obtain ⟨n, hn', hl⟩ := lo z hz
    have eq (f : S → ℝ) (hf : f ∈ L) : projective ((n : S) * z) f = projective z f := by
      funext x
      unfold projective
      rw [mul_assoc, nat f (hL hf), nat f (hL hf)]
      exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hn'.ne')
    obtain ⟨f, hf, he⟩ := projective_fixedPoint_of_compact_convex L ((n : S) * z) (c ∘ R)
      hn hc hv (fun f hf => (hL hf).1.2.1) (fun f hf => bound f (incl (hL hf)))
      (fun f hf => hl f (hL hf)) (fun f hf => by rw [eq f hf]; exact hi z hz hf)
    exact ⟨f, hf, (eq f hf).symm.trans he⟩
  obtain ⟨f, hf, hfmul⟩ := point
  let g : S →+* ℝ :=
    { toFun := f, map_zero' := hf.1.1, map_one' := hf.1.2.1,
      map_add' := hf.1.2.2.1, map_mul' := hfmul }
  refine ⟨g, hf.1.2.2.2.1, fun i => ?_⟩
  change f (A i) ≤ c i * f (B i)
  simpa only [mul_one] using mem_iInter.mp hf.2 i 1

end OAI.LinearAlgebra.MatrixExponent.Spectrum
end

section

namespace OAI.LinearAlgebra.MatrixExponent
open Filter

def PowerSize {F : Type} [Field F] {a b : Wire} (k : Val a → Val b → F) (d m : ℕ) : Prop :=
  ∃ v, Net F (copies a d) (copies b d) (power k d) v ∧ m = v + d * (wd a + wd b)

def Compresses (F : Type) [Field F] : Prop :=
  ∀ η : ℝ, 0 < η → ∃ γ : ℝ, 0 < γ ∧ ∀ κ : ℝ, 0 < κ →
    ∀ᶠ n : ℕ in atTop, ∀ (a b : Wire) (k : Val a → Val b → F) (v : ℕ),
      Net F a b k v →
      let e := wd a + wd b
      let m := v + e
      let h : ℝ := Nat.clog 2 n
      n ≤ e → (m : ℝ) ≤ (n : ℝ) ^ (21 / 20 : ℝ) →
      ∃ d m' : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ (n : ℝ) ^ κ ∧ PowerSize k d m' ∧
        (m' : ℝ) ≤ d * ((m : ℝ) * h ^ (-γ) + (e : ℝ) * h ^ η)

def Labeled {K : Type} [Field K] {a b : Wire} (k : Val a → Val b → K)
    (B s u : ℕ) : Prop :=
  ∃ L : Finset (Table K), L.card ≤ B ∧ Wide K u (↑L) a b k s

def ArityStep (K : Type) [Field K] (n B B' : ℕ) (b δ a ξ : ℝ) : Prop :=
  let h : ℝ := Nat.clog 2 n
  ∀ (x y : Wire) (k : Val x → Val y → K) (s u M : ℕ),
    Labeled k B s u → (u : ℝ) ≤ h ^ b →
    s ≤ M → n ≤ M → (M : ℝ) ≤ (n : ℝ) ^ (11 / 10 : ℝ) →
    ((wd x + wd y : ℕ) : ℝ) ≤ M * h ^ (-(2 * a)) →
    ∃ r s' u' : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ (n : ℝ) ^ ξ ∧
      Labeled (power k r) B' s' u' ∧
      (s' : ℝ) ≤ (M : ℝ) * r * h ^ (-((1 - δ) * a)) ∧
      (u' : ℝ) ≤ h ^ (b + (1 + δ) * a)

def ArityReduction (F : Type) [Field F] : Prop :=
  ∀ δ β : ℝ, 0 < δ → δ ≤ 1 / 10 → 0 < β → β ≤ 1 / 2 →
    ∃ α : ℝ, 0 < α ∧ ∀ (a : ℝ) (J : ℕ), 0 < a → a < α → 0 < J →
      β + (1 + δ) * a * J ≤ 1 / 2 → ∀ ξ : ℝ, 0 < ξ → ∃ C : ℝ, 0 < C ∧
        ∀ᶠ n : ℕ in atTop, ∃ (K : Type) (_ : Field K) (_ : Algebra F K)
          (_ : Module.Finite F K) (B : ℕ → ℕ),
          (Module.finrank F K : ℝ) ≤ C * Real.log (Nat.clog 2 n) ∧
          ∀ j : ℕ, j < J → ArityStep K n (B j) (B (j + 1)) (β + (1 + δ) * a * j) δ a ξ

end OAI.LinearAlgebra.MatrixExponent
end

section
section

open Filter

namespace OAI.LinearAlgebra.MatrixExponent.Shaving

theorem tendsto_height : Tendsto (fun n : ℕ => (Nat.clog 2 n : ℝ)) atTop atTop := by
  have h : Tendsto (Nat.clog 2) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_gt_atTop (2 ^ k)] with n hn
    exact ((Nat.lt_clog_iff_pow_lt (by decide)).2 hn).le
  exact tendsto_natCast_atTop_atTop.comp h

theorem batch_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ u : ℕ, (u : ℝ) ≤ (Nat.clog 2 n : ℝ) ^ (1 / 2 : ℝ) →
      (2 : ℝ) ^ u ≤ (n : ℝ) ^ ε := by
  filter_upwards [eventually_gt_atTop 1, tendsto_height.eventually_ge_atTop 2,
    (Real.tendsto_sqrt_atTop.comp tendsto_height).eventually_ge_atTop (2 / ε)]
    with n hn hh hs u hu
  let H := Nat.clog 2 n
  change 2 / ε ≤ Real.sqrt H at hs
  have hpred : (H.pred : ℝ) = (H : ℝ) - 1 := by
    rw [Nat.pred_eq_sub_one, Nat.cast_sub (Nat.clog_pos (by decide) hn), Nat.cast_one]
  have hstep : (u : ℝ) ≤ (H.pred : ℝ) * ε := by
    rw [hpred]
    calc
      (u : ℝ) ≤ Real.sqrt H := by simpa only [Real.sqrt_eq_rpow] using hu
      _ ≤ (H : ℝ) / 2 * ε := by
        have hx := mul_le_mul_of_nonneg_left ((div_le_iff₀ hε).1 hs) (Real.sqrt_nonneg H)
        rw [← mul_assoc, Real.mul_self_sqrt (by positivity)] at hx
        linarith
      _ ≤ ((H : ℝ) - 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
  calc
    (2 : ℝ) ^ u = (2 : ℝ) ^ (u : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (2 : ℝ) ^ ((H.pred : ℝ) * ε) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hstep
    _ = ((2 : ℝ) ^ H.pred) ^ ε := by rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    _ ≤ _ := by
      apply Real.rpow_le_rpow (by positivity) _ hε.le
      exact_mod_cast (Nat.pow_pred_clog_lt_self 2 hn).le

theorem cost_le (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h : ℝ in atTop, C * (Real.log h) ^ 2 ≤ h ^ ε := by
  have hl := (isLittleO_log_rpow_rpow_atTop 2 hε).const_mul_left C
  filter_upwards [eventually_ge_atTop 0, hl.eventuallyLE] with h hh hle
  rw [Real.rpow_two, Real.norm_of_nonneg (Real.rpow_nonneg hh ε)] at hle
  exact (le_abs_self _).trans hle

end OAI.LinearAlgebra.MatrixExponent.Shaving
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Shaving
open Filter

theorem extension (F L : Type) [Field F] [Field L] [Finite L] [Algebra F L] (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h : ℕ in atTop,
      ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra L K) (_ : Algebra F K)
        (_ : IsScalarTower F L K) (_ : Module.Finite F K),
        A * (1 + h ^ 4) ^ A ≤ Fintype.card K ∧ Fintype.card K ≤ h ^ (5 * A + 2) ∧
        (Module.finrank F K : ℝ) ≤ C * Real.log h := by
  let Q := Nat.card L
  have hQ : 1 < Q := Finite.one_lt_card
  let B := 5 * A + 1
  let C := (Module.finrank F L : ℝ) * (B + 1) / Real.log Q
  have hlog : 0 < Real.log (Q : ℝ) := Real.log_pos (by exact_mod_cast hQ)
  have : Module.Finite F L := Module.Finite.of_finite
  have hdim : 0 < Module.finrank F L := Module.finrank_pos
  refine ⟨C, by unfold C; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop Q] with h hA hq
  have hh : 1 < h := hQ.trans_le hq
  have hb : 0 < B := by dsimp [B]; omega
  have hl : 1 < h ^ B := Nat.one_lt_pow hb.ne' hh
  let n := Nat.clog Q (h ^ B)
  have hn : 0 < n := Nat.clog_pos hQ hl
  have : NeZero n := ⟨hn.ne'⟩
  let p := ringChar L
  have : Fact p.Prime := ⟨CharP.char_is_prime L p⟩
  let K := FiniteField.Extension L p n
  let : Fintype K := Fintype.ofFinite _
  let : Algebra F K := Algebra.compHom K (algebraMap F L)
  have : IsScalarTower F L K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hc : Fintype.card K = Q ^ n := by
    rw [← Nat.card_eq_fintype_card]
    exact FiniteField.natCard_extension L p n
  have hlo : h ^ B ≤ Q ^ n := Nat.le_pow_clog hQ _
  have hhi : Q ^ n ≤ h ^ (B + 1) := by
    rw [show n = n.pred + 1 from (Nat.succ_pred_eq_of_pos hn).symm, pow_succ, pow_succ]
    exact Nat.mul_le_mul (Nat.pow_pred_clog_lt_self Q hl).le hq
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Module.Finite.of_finite, ?_, by rwa [hc], ?_⟩
  · rw [hc]
    have hp : 1 + h ^ 4 ≤ h ^ 5 := by
      rw [show h ^ 5 = h * h ^ 4 by ring]
      have := Nat.mul_le_mul_right (h ^ 4) hh
      have := Nat.one_le_pow 4 h (by omega)
      omega
    calc
      _ ≤ h * (h ^ 5) ^ A := Nat.mul_le_mul hA (Nat.pow_le_pow_left hp A)
      _ = h ^ B := by unfold B; rw [pow_succ' h (5 * A), pow_mul]
      _ ≤ _ := hlo
  · have he : (Q : ℝ) ^ n ≤ (h : ℝ) ^ (B + 1 : ℕ) := by exact_mod_cast hhi
    have hd := Real.log_le_log (by positivity) he
    rw [Real.log_pow, Real.log_pow, Nat.cast_add, Nat.cast_one] at hd
    rw [← Module.finrank_mul_finrank F L K, Nat.cast_mul,
      show Module.finrank L K = n from FiniteField.finrank_extension L p n]
    calc
      _ ≤ (Module.finrank F L : ℝ) * ((B + 1) * Real.log h / Real.log Q) :=
        mul_le_mul_of_nonneg_left ((le_div_iff₀ hlog).mpr hd) (by positivity)
      _ = _ := by unfold C; ring

end OAI.LinearAlgebra.MatrixExponent.Shaving
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Shaving
open Filter

def dictionary (n : ℕ) := 2 ^ ((Nat.clog 2 (Nat.clog 2 n)) ^ 2)

def UniformStage (F : Type) [Field F] : Prop :=
  ∀ δ β : ℝ, 0 < δ → δ ≤ 1 / 10 → 0 < β → β ≤ 1 / 2 →
    ∃ (α : ℝ) (A : ℕ) (L : Type) (_ : Field L) (_ : Finite L) (_ : Algebra F L),
      0 < α ∧ ∀ a b ξ : ℝ, 0 < a → a < α → β ≤ b → b ≤ 1 / 2 → 0 < ξ →
        ∀ᶠ n : ℕ in atTop, ∀ (K : Type) [Field K] [Fintype K] [Algebra L K]
          [Algebra F K] [IsScalarTower F L K], let h := Nat.clog 2 n
          A * (1 + h ^ 4) ^ A ≤ Fintype.card K → Fintype.card K ≤ h ^ (5 * A + 2) →
          ArityStep K n (dictionary n) (dictionary n) b δ a ξ

theorem UniformStage.reduction {F : Type} [Field F] (step : UniformStage F) :
    ArityReduction F := by
  intro δ β hd hd' hb hb'
  obtain ⟨α, A, L, _, _, _, hα, hs⟩ := step δ β hd hd' hb hb'
  refine ⟨α, hα, ?_⟩
  intro a J ha ha' _ hJ ξ hx
  have hs' (j : Fin J) := hs a (β + (1 + δ) * a * j.val) ξ ha ha'
    (le_add_of_nonneg_right (by positivity)) (le_trans (by gcongr; exact j.isLt.le) hJ) hx
  obtain ⟨C, hC, he⟩ := extension F L A
  have ht : Tendsto (Nat.clog 2) atTop atTop := by
    apply tendsto_atTop.2
    intro B
    filter_upwards [tendsto_height.eventually_ge_atTop (B : ℝ)] with n hn
    exact_mod_cast hn
  refine ⟨C, hC, ?_⟩
  filter_upwards [ht.eventually he, eventually_all.mpr hs'] with n hf hu
  obtain ⟨K, _, _, _, _, _, _, hlo, hhi, hdeg⟩ := hf
  exact ⟨K, inferInstance, inferInstance, inferInstance, fun _ => dictionary n, hdeg,
    fun j hj => hu ⟨j, hj⟩ K hlo hhi⟩

end OAI.LinearAlgebra.MatrixExponent.Shaving
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Shaving
open Filter

private theorem round_up (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    (2 : ℝ) ^ (x * k) ≤ (2 : ℝ) ^ (k*⌈x⌉₊) ∧ (2 : ℝ) ^ (k*⌈x⌉₊) ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ (x * k) := by
  rw [← Real.rpow_natCast 2 (k*⌈x⌉₊), Nat.cast_mul, ← Real.rpow_natCast 2 k,
    ← Real.rpow_add (by norm_num)]
  have lo := mul_le_mul_of_nonneg_right (Nat.le_ceil x) (Nat.cast_nonneg k)
  have hi := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hx).le (Nat.cast_nonneg k)
  constructor <;> exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

theorem stage_parameters (g p c s M : ℕ) (hg : 0 < g) (a b δ ξ : ℝ)
    (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) (hb' : b ≤ 1)
    (hp : (p : ℝ) ≤ g * (1 + δ / 3)) (hξ : 0 < ξ) :
    ∀ᶠ n : ℕ in atTop,
      let h : ℝ := Nat.clog 2 n
      ∃ j t l : ℕ, 0 < j ∧ h ≤ (2 : ℝ) ^ l ∧ (2 : ℝ) ^ l ≤ 2 * h ∧
        h ^ b ≤ (2 : ℝ) ^ t ∧ (2 : ℝ) ^ t ≤ 2 * h ^ b ∧
        h ^ a ≤ (2 : ℝ) ^ (g * j) ∧ (2 : ℝ) ^ (g * j) ≤ (2 : ℝ) ^ g * h ^ a ∧
        (2 : ℝ) ^ (p * j) ≤ (2 : ℝ) ^ p * h ^ ((1 + δ / 3) * a) ∧
        (2 : ℝ) ^ (c * (j + 1)) ≤ (2 : ℝ) ^ (2 * c) * h ^ (c * a) ∧
        (2 : ℝ) ^ (t + M * l + c * (j + 1) * (s * j)) ≤ (n : ℝ) ^ ξ := by
  let K := 2 + 1 / Real.log 2
  let C := (1 + M + c * s : ℝ) * K ^ 2
  have hlog : 0 < Real.log 2 := by positivity
  have hk : 1 ≤ K := by unfold K; linarith [one_div_pos.mpr hlog]
  filter_upwards [tendsto_height.eventually_gt_atTop 1,
    (Real.tendsto_log_atTop.comp tendsto_height).eventually_ge_atTop 1,
    tendsto_height.eventually (cost_le C (by norm_num : (0 : ℝ) < 1 / 2)),
    batch_le hξ] with n hh hl hpoly hbatch
  let h : ℝ := Nat.clog 2 n
  change 1 < h at hh
  change 1 ≤ Real.log h at hl
  let x := Real.log h / Real.log 2
  have hx : 0 < x := div_pos (by linarith) hlog
  have he : (2 : ℝ) ^ x = h := by
    unfold x
    rw [Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ hlog.ne', Real.exp_log (by linarith)]
  have bound (u : ℝ) (hu : 0 ≤ u) (k : ℕ) :
      h ^ (u * k) ≤ (2 : ℝ) ^ (k*⌈x * u⌉₊) ∧ (2 : ℝ) ^ (k*⌈x * u⌉₊) ≤ (2 : ℝ) ^ k * h ^ (u * k) := by
    rw [← he, ← Real.rpow_mul (by norm_num), ← mul_assoc]
    exact round_up _ (mul_nonneg hx.le hu) k
  let v := a / g
  have hgr : (0 : ℝ) < g := Nat.cast_pos.mpr hg
  have hv : 0 < v := div_pos ha hgr
  have hva : v ≤ a := div_le_self ha.le (by exact_mod_cast hg)
  have hvg : v * g = a := div_mul_cancel₀ _ hgr.ne'
  let l := ⌈x * 1⌉₊
  let t := ⌈x * b⌉₊
  let j := ⌈x * v⌉₊
  have hj : 0 < j := Nat.ceil_pos.mpr (mul_pos hx hv)
  have hL : h ≤ (2 : ℝ) ^ l ∧ (2 : ℝ) ^ l ≤ 2 * h := by simpa [l] using bound 1 zero_le_one 1
  have hT : h ^ b ≤ (2 : ℝ) ^ t ∧ (2 : ℝ) ^ t ≤ 2 * h ^ b := by simpa [t] using bound b hb.le 1
  have hG := bound v hv.le g
  rw [hvg] at hG
  refine ⟨j, t, l, hj, hL.1, hL.2, hT.1, hT.2, hG.1, hG.2, ?_, ?_, ?_⟩
  · refine (bound v hv.le p).2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hh.le ?_) (by positivity))
    have := mul_le_mul_of_nonneg_left hp hv.le
    rwa [← mul_assoc, hvg, mul_comm a] at this
  · have hc : v * c ≤ (c : ℝ) * a := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hva (Nat.cast_nonneg _)
    calc
      _ = (2 : ℝ) ^ c * (2 : ℝ) ^ (c * j) := by rw [← pow_add]; congr 1; ring
      _ ≤ (2 : ℝ) ^ c * ((2 : ℝ) ^ c * h ^ ((c : ℝ) * a)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (bound v hv.le c).2.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hh.le hc) (by positivity))
      _ = _ := by rw [← mul_assoc, ← pow_add, ← two_mul]
  · let H := K * Real.log h
    have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le hk hl
    have small (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) : (⌈x * u⌉₊:ℝ) + 1 ≤ H := by
      have := Nat.ceil_lt_add_one (mul_nonneg hx.le hu)
      have hxu := mul_le_mul_of_nonneg_left hu' hx.le
      have hH' : H = 2 * Real.log h + x := by unfold H K x; ring
      linarith
    have hsq : H ≤ H ^ 2 := by nlinarith
    have ht' : (t : ℝ) ≤ H ^ 2 := by linarith [small b hb.le hb']
    have hl' : (l : ℝ) ≤ H ^ 2 := by linarith [small 1 zero_le_one le_rfl]
    have hj' : (j : ℝ) + 1 ≤ H := small v hv.le (hva.trans ha')
    apply hbatch
    refine le_trans ?_ hpoly
    push_cast
    change (t : ℝ) + M * l + c * (j + 1) * (s * j) ≤ C * (Real.log h) ^ 2
    calc
      _ ≤ H ^ 2 + M * H ^ 2 + c * H * (s * H) := by gcongr; linarith
      _ = _ := by unfold C H; ring

theorem group_exponent (C G q ε : ℝ) (hC : 1 ≤ C) (hG : 1 ≤ G) (hq : 1 ≤ q)
    (hε : 0 < ε) (r₀ : ℝ) :
    ∃ c : ℕ, ∀ i j : ℕ, i ≤ j →
      r₀ ≤ (2 : ℝ) ^ (c * (j + 1)) ∧ C ^ (j + 1) * (q * G) ^ i ≤ ε * (2 : ℝ) ^ (c * (j + 1)) := by
  let B := C * (q * G)
  have hqG := one_le_mul_of_one_le_of_one_le hq hG
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hC hqG
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  obtain ⟨c, hc, hr, hd⟩ := ((ht.eventually_ge_atTop B).and
    ((ht.eventually_ge_atTop r₀).and (ht.eventually_ge_atTop (B / ε)))).exists
  refine ⟨c, fun i j hij => ?_⟩
  rw [pow_mul]
  have hb := hB.trans hc
  constructor
  · exact hr.trans (by simpa using pow_le_pow_right₀ hb (by omega : 1 ≤ j + 1))
  · calc
      _ ≤ B ^ (j + 1) := by
        rw [show B = C * (q * G) by rfl, mul_pow C]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hqG (hij.trans (Nat.le_succ _))) (by positivity)
      _ = B ^ j * B := pow_succ _ _
      _ ≤ ((2 : ℝ) ^ c) ^ j * ((2 : ℝ) ^ c * ε) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hc j)
          ((div_le_iff₀ hε).mp hd) (by positivity) (by positivity)
      _ = _ := by rw [pow_succ]; ring

theorem iteration_slack {D G q C L T A m d h a e ε r : ℝ} {i j : ℕ}
    (hD : 0 < D) (hG : 1 ≤ G) (hq : 1 ≤ q) (hh : 0 < h)
    (dr : 0 < r) (hm : 0 ≤ m) (hd : 0 ≤ d) (hij : i ≤ j)
    (initial : m * d ≤ L) (allocated : A * T ≤ C ^ (j + 1) * L)
    (steps : G ^ j ≤ G * h ^ a) (height : D * G ≤ h ^ a)
    (group : C ^ (j + 1) * (q * G) ^ i ≤ ε * r) (exterior : e ≤ m * h ^ (-(2 * a))) :
    A * (T * q ^ i) / r ≤ ε * (L / G ^ i) ∧ e * d ≤ (L / G ^ i) / D := by
  have hL : 0 ≤ L := (mul_nonneg hm hd).trans initial
  have hg : 0 < G ^ i := pow_pos (zero_lt_one.trans_le hG) _
  constructor
  · rw [← mul_div_assoc, div_le_div_iff₀ dr hg]
    calc
      _ = (A * T) * (q * G) ^ i := by rw [mul_pow]; ring
      _ ≤ (C ^ (j + 1) * L) * (q * G) ^ i := mul_le_mul_of_nonneg_right allocated (by positivity)
      _ = L * (C ^ (j + 1) * (q * G) ^ i) := by ring
      _ ≤ L * (ε * r) := mul_le_mul_of_nonneg_left group hL
      _ = _ := by ring
  · rw [le_div_iff₀ hD, le_div_iff₀ hg]
    have hcap : D * G ^ i ≤ h ^ (2 * a) := calc
      _ ≤ D * (G * h ^ a) := mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hG hij).trans steps) hD.le
      _ ≤ h ^ a * h ^ a := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right height (by positivity)
      _ = _ := by rw [← Real.rpow_add hh, ← two_mul]
    calc
      _ = (e * d) * (D * G ^ i) := by ring
      _ ≤ (m * h ^ (-(2 * a)) * d) * h ^ (2 * a) :=
        mul_le_mul (mul_le_mul_of_nonneg_right exterior hd) hcap (by positivity) (by positivity)
      _ = m * d := by rw [mul_right_comm m, mul_assoc, ← Real.rpow_add hh]; simp
      _ ≤ _ := initial

end OAI.LinearAlgebra.MatrixExponent.Shaving
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Shaving
open Filter

theorem polylog_le (C : ℝ) (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h : ℝ in atTop, C * (Real.log h) ^ r ≤ h ^ ε := by
  have hl := (isLittleO_log_rpow_rpow_atTop r hε).const_mul_left C
  filter_upwards [eventually_ge_atTop 0, hl.eventuallyLE] with h hh ht
  rw [Real.rpow_natCast, Real.norm_of_nonneg (Real.rpow_nonneg hh ε)] at ht
  exact (le_abs_self _).trans ht

theorem assembly_remainder (C : ℝ) (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, let h : ℝ := Nat.clog 2 n
      (2 : ℝ) ^ (C * (Real.log h) ^ r) * h ≤ n := by
  filter_upwards [tendsto_height.eventually_gt_atTop 1,
    tendsto_height.eventually (polylog_le (3*|C|) r (by norm_num : (0 : ℝ) < 1 / 2)),
    tendsto_height.eventually (polylog_le (3 / Real.log 2) 1 (by norm_num : (0 : ℝ) < 1 / 2)),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.comp tendsto_height).eventually_ge_atTop 3,
    batch_le (by norm_num : (0 : ℝ) < 1)] with n hh h₁ h₂ h₃ hb
  let h : ℝ := Nat.clog 2 n
  change 1 < h at hh
  change 3*|C| * (Real.log h) ^ r ≤ h ^ (1 / 2 : ℝ) at h₁
  change 3 / Real.log 2 * (Real.log h) ^ 1 ≤ h ^ (1 / 2 : ℝ) at h₂
  change 3 ≤ h ^ (1 / 2 : ℝ) at h₃
  let x := |C| * (Real.log h) ^ r + Real.log h / Real.log 2
  have hlog : 0 < Real.log h := Real.log_pos hh
  have hx : 0 ≤ x := by unfold x; positivity
  have he : (2 : ℝ) ^ (Real.log h / Real.log 2) = h := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ (by positivity),
      Real.exp_log (by linarith)]
  have hsmall : (⌈x⌉₊:ℝ) ≤ h ^ (1 / 2 : ℝ) := by
    refine (Nat.ceil_lt_add_one hx).le.trans ?_
    unfold x
    simp only [pow_one, div_eq_mul_inv] at h₂ ⊢
    linarith
  calc
    _ ≤ (2 : ℝ) ^ x := by
      unfold x
      rw [Real.rpow_add (by norm_num), he]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) (by positivity)
    _ ≤ (2 : ℝ)^⌈x⌉₊ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
    _ ≤ _ := by simpa only [Real.rpow_one] using hb _ hsmall

theorem assembly_saving {h m S d K P V size arity a b C C₀ C₂ M δ : ℝ}
    (hh : 1 ≤ h) (hm : 0 ≤ m) (hS : 0 ≤ S) (hd : S * h ^ b ≤ d)
    (hK : 0 ≤ K) (ha : 0 ≤ a) (ha' : a ≤ 1) (hδ : 0 < δ)
    (hC : C * a + 2 * a ≤ b) (h₀ : C₀ ≤ M) (h₂ : C₂ ≤ M) :
    let τ := a * δ / 3
    7 * K ≤ h ^ τ →
    P ≤ m * S * h ^ (C * a + τ) / h ^ M →
    V ≤ P * h ^ C₂ + m * S * h ^ (C * a + τ) + m * d * h ^ (-a + τ) + m * d * h ^ (-(2 * a) + τ) + m * d / h →
    size ≤ K * (P * h ^ C₀ + V * h ^ τ + m * d / h) →
    arity ≤ K * (h ^ (b + (1 + δ / 3) * a) + h ^ (C * a + τ)) →
    size ≤ m * d * h ^ (-((1 - δ) * a)) ∧ arity ≤ h ^ (b + (1 + δ) * a) := by
  intro τ large processors volume work key
  have ht : 0 ≤ τ := by unfold τ; positivity
  have hh' : 0 < h := zero_lt_one.trans_le hh
  have hd' : 0 ≤ d := (mul_nonneg hS (by positivity)).trans hd
  let z := m * d * h ^ (-a + τ)
  have hz : 0 ≤ z := by unfold z; positivity
  have ctrl : m * S * h ^ (C * a + τ) ≤ z := calc
    _ ≤ m * S * h ^ (b + (-a + τ)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hh (by linarith)) (by positivity)
    _ = m * (S * h ^ b) * h ^ (-a + τ) := by rw [Real.rpow_add hh']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hm) (by positivity)
  have setup (r : ℝ) (hr : r ≤ M) : P * h ^ r ≤ z := calc
    _ ≤ (m * S * h ^ (C * a + τ) / h ^ M) * h ^ r := mul_le_mul_of_nonneg_right processors (by positivity)
    _ ≤ (m * S * h ^ (C * a + τ) / h ^ M) * h ^ M :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hh hr) (by positivity)
    _ ≤ _ := by rw [div_mul_cancel₀ _ (by positivity)]; exact ctrl
  have ext : m * d * h ^ (-(2 * a) + τ) ≤ z :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hh (by linarith)) (by positivity)
  have rem : m * d / h ≤ z := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hh (by linarith)) (by positivity)
  have hV : V ≤ 5 * z := by
    change V ≤ _ + _ + z + _ + _ at volume
    linarith [setup C₂ h₂]
  have hτ : 1 ≤ h ^ τ := Real.one_le_rpow hh ht
  constructor
  · calc
      _ ≤ K * (P * h ^ C₀ + V * h ^ τ + m * d / h) := work
      _ ≤ 7 * K * z * h ^ τ := by
        have hvol := mul_le_mul_of_nonneg_right hV (by positivity : 0 ≤ h ^ τ)
        have hx := le_mul_of_one_le_right hz hτ
        have := mul_le_mul_of_nonneg_left
          (show P * h ^ C₀ + V * h ^ τ + m * d / h ≤ 7 * z * h ^ τ by linarith [setup C₀ h₀]) hK
        linarith
      _ ≤ h ^ τ * z * h ^ τ := by gcongr
      _ = _ := by
        rw [show -((1 - δ) * a) = τ + (-a + τ) + τ by unfold τ; ring,
          Real.rpow_add hh', Real.rpow_add hh']
        unfold z; ring
  · let e := b + (1 + δ / 3) * a
    have hx : C * a + τ ≤ e := by unfold e τ; linarith
    have hinc : h ^ (C * a + τ) ≤ h ^ e := Real.rpow_le_rpow_of_exponent_le hh hx
    calc
      _ ≤ K * (h ^ e + h ^ (C * a + τ)) := key
      _ ≤ K * (h ^ e + h ^ e) := by gcongr
      _ = (2 * K) * h ^ e := by ring
      _ ≤ h ^ τ * h ^ e := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_add hh']
        apply Real.rpow_le_rpow_of_exponent_le hh
        unfold e τ at *
        linarith

end OAI.LinearAlgebra.MatrixExponent.Shaving
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Shaving
open Filter

private theorem absorbs_power (K : ℝ) (r : ℕ) :
    ∀ᶠ t : ℕ in atTop, K * (t : ℝ) ^ r ≤ (2 : ℝ) ^ t := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) r
    (by norm_num : (1 : ℝ) < 2)).const_mul_left K
  filter_upwards [h.eventuallyLE] with t ht
  exact (le_abs_self _).trans (by simpa using ht)

theorem choose_round {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (B K : ℝ)
    (hK : 0 ≤ K) (r d₀ : ℕ) :
    ∃ d g p : ℕ, d₀ ≤ d ∧ 0 < g ∧ 100 * g ≤ d ∧
      B ^ (2 * g) ≤ ((2 : ℝ) ^ d) ^ (1 / 100 : ℝ) ∧
      (g : ℝ) * (1 + δ / 4) ≤ p ∧ (p : ℝ) ≤ g * (1 + δ / 3) ∧
      2 * K * (1 + d) ^ r ≤ (2 : ℝ) ^ g ∧ 2 * K * (1 + d) ^ r * (2 : ℝ) ^ g ≤ (2 : ℝ) ^ p := by
  let e := ⌈3 / δ⌉₊
  have he : 0 < e := Nat.ceil_pos.mpr (by positivity)
  have he₁ : 3 ≤ (e : ℝ) * δ := (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  have he₂ : (e : ℝ) * δ ≤ 4 := by
    have := mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ 3 / δ)).le hδ.le
    rw [add_mul, div_mul_cancel₀ _ hδ.ne', one_mul] at this
    exact this.trans (by linarith)
  obtain ⟨b, hb, hB⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop (B ^ 2))).exists
  let f := 100 * b * e
  obtain ⟨t, ht, hpoly⟩ := ((eventually_gt_atTop d₀).and
    (absorbs_power (2 * K * (1 + f) ^ r) r)).exists
  let g := e * t
  let d := f * t
  let p := g + t
  have htg : t ≤ g := Nat.le_mul_of_pos_left _ he
  have hd : d = 100 * (b * g) := by simp [d, f, g, mul_assoc]
  have hgd : 100 * g ≤ d := by rw [hd]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hb)
  have hc : 2 * K * (1 + d) ^ r ≤ (2 : ℝ) ^ t := by
    refine le_trans ?_ hpoly
    rw [mul_assoc (2 * K), ← mul_pow]
    gcongr
    have : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
    simp only [d, Nat.cast_mul]
    linarith
  refine ⟨d, g, p, by omega, by omega, hgd, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pow_mul]
    calc
      _ ≤ ((2 : ℝ) ^ b) ^ g := pow_le_pow_left₀ (sq_nonneg B) hB _
      _ = _ := by
        rw [← pow_mul, ← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_natCast 2 (b * g), hd]
        congr 1
        push_cast
        ring
  · have := mul_le_mul_of_nonneg_right he₂ (Nat.cast_nonneg t)
    simp only [p, g, Nat.cast_add, Nat.cast_mul]
    linarith
  · have := mul_le_mul_of_nonneg_right he₁ (Nat.cast_nonneg t)
    simp only [p, g, Nat.cast_add, Nat.cast_mul]
    linarith
  · exact hc.trans (pow_le_pow_right₀ (by norm_num) htg)
  · rw [show p = t + g by simp [p, add_comm], pow_add]
    exact mul_le_mul_of_nonneg_right hc (by positivity)

end OAI.LinearAlgebra.MatrixExponent.Shaving
end
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal
open Filter

def Resists (F : Type) [Field F] (L : Set (Table F)) : Prop :=
  ∀ C : ℕ, 4 ≤ C → ∃ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ w : ℕ in atTop,
    let N : ℕ := 2 ^ w
    ∃ (a : Wire) (U : Val a → Val .unit → F) (v : ℕ),
      wd a ≤ N ∧ Net F a .unit U v ∧ v ≤ N * w ^ k ∧
      ∀ d D m : ℕ, 1 ≤ d → (d : ℝ) ≤ (N : ℝ) ^ δ → D ^ 2 ≤ N →
        Wide F D L (copies a d) (copies .unit d) (power U d) m → C * N * d < m

def Descent (F : Type) [Field F] (L : Set (Table F)) : Prop :=
  ¬Tagged.Hard F → ∃ C : ℕ, 4 ≤ C ∧ ∃ α : ℝ, 0 < α ∧ ∀ κ : ℝ, 0 < κ →
    ∃ᶠ w : ℕ in atTop,
      let N : ℕ := 2 ^ w
      ∀ (a b : Wire) (U : Val a → Val b → F) (v M : ℕ),
        Net F a b U v → v + wd a + wd b ≤ M → N ≤ M →
        (M : ℝ) ≤ (N : ℝ) ^ (21 / 20 : ℝ) →
        (∃ d m : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ (N : ℝ) ^ κ ∧ PowerSize U d m ∧
          (m : ℝ) ≤ d * ((M : ℝ) * (w : ℝ) ^ (-α) + (wd a + wd b : ℕ) * (w : ℝ) ^ (α / 4))) ∧
        (∃ d D m : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ (N : ℝ) ^ κ ∧ D ^ 2 ≤ N ∧
          Wide F D L (copies a d) (copies b d) (power U d) m ∧
          (m : ℝ) ≤ C * d * ((M : ℝ) * (w : ℝ) ^ (-α) + (wd a + wd b : ℕ)))

end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle

variable {F : Type*} [Field F] {i j k i' j' k' I J K r s : ℕ}

theorem weighted_volume (w : Fin i → Fin j → Fin k → F) : WeightedRankLE w (i * j * k) := by
  rw [mul_right_comm i j k]
  let e : Fin (i * k * j) ≃ Pos i k × Fin j :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _))
  refine ⟨fun l x => if (e l).1 = x then 1 else 0,
    fun l y => if (e l).1.2 = y.1 ∧ (e l).2 = y.2 then 1 else 0,
    fun l z => if (e l).1.1 = z.1 ∧ (e l).2 = z.2 then w (e l).1.1 (e l).2 (e l).1.2 else 0, ?_⟩
  intro x y z
  rw [Fintype.sum_eq_single (e.symm (x, y.2))]
  · by_cases h : x.2 = y.1 <;> simp [h]
  · intro l hl
    by_cases h : (e l).1 = x
    · have h' : (e l).2 ≠ y.2 := fun h' => hl (e.eq_symm_apply.mpr (Prod.ext h h'))
      simp [h']
    · simp [h]

theorem WeightedRankLE.tensor {w : Fin i → Fin j → Fin k → F} {v : Fin i' → Fin j' → Fin k' → F}
    (h : WeightedRankLE w r) (h' : WeightedRankLE v s)
    (u : Fin I ≃ Pos i i') (q : Fin J ≃ Pos j j') (p : Fin K ≃ Pos k k') :
    WeightedRankLE (fun x y z => w (u x).1 (q y).1 (p z).1 * v (u x).2 (q y).2 (p z).2) (r * s) := by
  obtain ⟨a, b, c, h⟩ := h
  obtain ⟨a', b', c', h'⟩ := h'
  let coeff {n m g l N M : ℕ} (e : Fin N ≃ Pos n m) (f : Fin M ≃ Pos g l)
      (α : Fin r → Pos n g → F) (β : Fin s → Pos m l → F) (t : Fin (r * s)) (x : Pos N M) :=
    α (finProdFinEquiv.symm t).1 ((e x.1).1, (f x.2).1) *
      β (finProdFinEquiv.symm t).2 ((e x.1).2, (f x.2).2)
  refine ⟨coeff u p a a', coeff p q b b', coeff u q c c', ?_⟩
  intro x y z
  calc
    _ = (∑ l, a l ((u x.1).1, (p x.2).1) * b l ((p y.1).1, (q y.2).1) *
          c l ((u z.1).1, (q z.2).1)) *
        (∑ l, a' l ((u x.1).2, (p x.2).2) * b' l ((p y.1).2, (q y.2).2) *
          c' l ((u z.1).2, (q z.2).2)) := by
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l' _
      simp only [coeff, Equiv.symm_apply_apply]
      rw [mul_mul_mul_comm (a _ _), mul_mul_mul_comm]
    _ = _ := by
      rw [h, h', ite_mul, zero_mul, mul_ite, mul_zero, ← ite_and]
      have he {n m N : ℕ} (e : Fin N ≃ Pos n m) (u v : Fin N) :
          u = v ↔ (e u).1 = (e v).1 ∧ (e u).2 = (e v).2 :=
        e.injective.eq_iff.symm.trans Prod.ext_iff
      simp only [he u x.1 z.1, he p x.2 y.1, he q y.2 z.2, and_assoc, and_left_comm, and_comm]

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle

variable {F : Type*} [Field F] {i j k r : ℕ}

theorem RankLE.cycle (h : RankLE F i j k r) : RankLE F j k i r := by
  obtain ⟨a, b, c, h⟩ := h
  refine ⟨fun l x => c l x.swap, a, fun l z => b l z.swap, ?_⟩
  intro x y z
  simpa only [Prod.fst_swap, Prod.snd_swap, mul_assoc, mul_comm, mul_left_comm,
    and_assoc, and_comm, and_left_comm, eq_comm] using h y z.swap x.swap

theorem RankLE.transpose (h : RankLE F i j k r) : RankLE F j i k r := by
  obtain ⟨a, b, c, h⟩ := h
  refine ⟨fun l x => b l x.swap, fun l y => a l y.swap, fun l z => c l z.swap, ?_⟩
  intro x y z
  simpa only [Prod.fst_swap, Prod.snd_swap, mul_comm, and_assoc, and_comm, and_left_comm,
    eq_comm] using h y.swap x.swap z.swap

theorem RankLE.area (h : RankLE F i j k r) (hk : 0 < k) : i * j ≤ r := by
  obtain ⟨a, b, c, h⟩ := h
  let v : Fin k := ⟨0, hk⟩
  let A : Matrix (Pos i j) (Fin r) F := fun x l => a l (x.1, v) * b l (v, x.2)
  let B : Matrix (Fin r) (Pos i j) F := c
  have hAB : A * B = 1 := by
    ext x z
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa only [A, B, Prod.ext_iff, true_and] using h (x.1, v) (v, x.2) z
  have := (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width
  simpa only [hAB, Matrix.rank_one, Pos, Fintype.card_prod, Fintype.card_fin] using this

theorem rank_volume (F : Type*) [Field F] (i j k : ℕ) : RankLE F i j k (i * j * k) :=
  weighted_volume (fun (_ : Fin i) (_ : Fin j) (_ : Fin k) => (1 : F))

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle

variable {F K : Type*} [Field F] [Field K] {i j k i' j' k' r s : ℕ}

theorem RankLE.map (h : RankLE F i j k r) (f : F →+* K) : RankLE K i j k r := by
  obtain ⟨a, b, c, h⟩ := h
  refine ⟨fun l x => f (a l x), fun l y => f (b l y), fun l z => f (c l z), ?_⟩
  intro x y z
  simpa only [map_sum, map_mul, apply_ite f, map_one, map_zero] using congrArg f (h x y z)

theorem RankLE.tensor (h : RankLE F i j k r) (h' : RankLE F i' j' k' s) :
    RankLE F (i * i') (j * j') (k * k') (r * s) := by
  have hw : WeightedRankLE (fun (_ : Fin i) (_ : Fin j) (_ : Fin k) => (1 : F)) r := h
  have hv : WeightedRankLE (fun (_ : Fin i') (_ : Fin j') (_ : Fin k') => (1 : F)) s := h'
  have ht := hw.tensor hv finProdFinEquiv.symm finProdFinEquiv.symm finProdFinEquiv.symm
  simp only [one_mul] at ht
  exact ht

theorem RankLE.pow (h : RankLE F i j k r) (p : ℕ) :
    RankLE F (i ^ p) (j ^ p) (k ^ p) (r ^ p) := by
  induction p with
  | zero => simpa using rank_volume F 1 1 1
  | succ p ih => simpa only [pow_succ] using ih.tensor h

theorem RankLE.symmetrize (h : RankLE F i j k r) : MatrixExponent.RankLE F (i * j * k) (r ^ 3) := by
  change RankLE F (i * j * k) (i * j * k) (i * j * k) (r ^ 3)
  simpa only [pow_succ, pow_zero, mul_one, one_mul, mul_assoc, mul_comm, mul_left_comm] using
    (h.tensor h.cycle).tensor h.cycle.cycle

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle

variable {F : Type*} [Field F] {i j k r : ℕ}

theorem rankW_spec (w : Fin i → Fin j → Fin k → F) : WeightedRankLE w (rankW w) :=
  Nat.sInf_mem (show {r : ℕ | WeightedRankLE w r}.Nonempty from ⟨_, weighted_volume w⟩)

theorem rankW_le {w : Fin i → Fin j → Fin k → F} (h : WeightedRankLE w r) : rankW w ≤ r :=
  Nat.sInf_le h

@[simp] theorem WPower_one (n : ℕ) :
    WPower (fun (_ : Fin i) (_ : Fin j) (_ : Fin k) => (1 : F)) n = fun _ _ _ => 1 := by
  funext a b c
  simp [WPower]

private def split (d n m : ℕ) : Fin (d ^ (n + m)) ≃ Fin (d ^ n) × Fin (d ^ m) :=
  finFunctionFinEquiv.symm.trans ((Fin.appendEquiv n m).symm.trans
    (Equiv.prodCongr finFunctionFinEquiv finFunctionFinEquiv))

theorem rankW_add (w : Fin i → Fin j → Fin k → F) (n m : ℕ) :
    rankW (WPower w (n + m)) ≤ rankW (WPower w n) * rankW (WPower w m) := by
  apply rankW_le
  have h := (rankW_spec (WPower w n)).tensor (rankW_spec (WPower w m))
    (split i n m) (split j n m) (split k n m)
  convert h using 1
  funext a b c
  unfold WPower
  rw [Fin.prod_univ_add]
  simp [split, Fin.appendEquiv]

private theorem sum_words {n d : ℕ} (f : Fin n → Fin d → ℕ) :
    (∑ a : Fin (d ^ n), ∏ l, f l (finFunctionFinEquiv.symm a l)) = ∏ l, ∑ a, f l a := by
  rw [← finFunctionFinEquiv.sum_comp, Fintype.prod_sum]
  simp only [Equiv.symm_apply_apply]

open Classical in
private theorem indicator_prod {n : ℕ} (f : Fin n → F) :
    (if ∏ l, f l = 0 then 0 else 1) = ∏ l, if f l = 0 then (0 : ℕ) else 1 := by
  by_cases h : ∃ l, f l = 0
  · obtain ⟨l, hl⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ l) hl, ite_eq_left rfl]
    exact (Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hl])).symm
  · push Not at h
    simp [h, Finset.prod_ne_zero_iff]

theorem supportSize_power (w : Fin i → Fin j → Fin k → F) (n : ℕ) :
    supportSize (WPower w n) = (supportSize w) ^ n := by
  classical
  unfold supportSize WPower
  simp_rw [indicator_prod]
  let f a b c := if w a b c = 0 then (0 : ℕ) else 1
  have h₁ (a : Fin (i ^ n)) (b : Fin (j ^ n)) :=
    sum_words (fun l c => f (finFunctionFinEquiv.symm a l) (finFunctionFinEquiv.symm b l) c)
  have h₂ (b : Fin (j ^ n)) :=
    sum_words (fun l a => ∑ c, f a (finFunctionFinEquiv.symm b l) c)
  have h₃ := sum_words (fun (_ : Fin n) b => ∑ a, ∑ c, f a b c)
  unfold f at h₁ h₂ h₃
  simp_rw [h₁, h₂, h₃]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem rankW_mul (w : Fin i → Fin j → Fin k → F) (n m : ℕ) (hm : 1 ≤ m) :
    rankW (WPower w (n * m)) ≤ (rankW (WPower w n)) ^ m := by
  induction m, hm using Nat.le_induction with
  | base => rw [mul_one, pow_one]
  | succ m _ ih =>
    rw [Nat.mul_succ, pow_succ]
    exact (rankW_add w _ _).trans (Nat.mul_le_mul_right _ ih)

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Sparse
open Finset

variable {α : Type*} {i m d : ℕ}

private def collisions (m : ℕ) (x y : Fin i) :=
  univ.filter fun c : Fin i → Fin m => c x = c y

private theorem collision_bound {x y : Fin i} (h : x ≠ y) :
    (collisions m x y).card * m ≤ Fintype.card (Fin i → Fin m) := by
  let f (p : (collisions m x y) × Fin m) := Function.update p.1.val x p.2
  have hi : Function.Injective f := by
    rintro ⟨c, a⟩ ⟨c', a'⟩ he
    have ha : a = a' := by simpa [f] using congrFun he x
    have hc (z) (hz : z ≠ x) : c.val z = c'.val z := by simpa [f, hz] using congrFun he z
    have hh : c = c' := by
      apply Subtype.ext
      funext z
      by_cases hz : z = x
      · subst z
        exact (mem_filter.mp c.property).2.trans ((hc y h.symm).trans (mem_filter.mp c'.property).2.symm)
      · exact hc z hz
    exact Prod.ext hh ha
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hi

private theorem one_label (U : Finset α) (label : α → Fin i) (N : α → Finset (Fin i))
    (hd : 0 < d) (hN : ∀ t ∈ U, (N t).card ≤ d) :
    ∃ (c : Fin i → Fin (6 * d)) (V : Finset α),
      V ⊆ U ∧ 5 * U.card ≤ 6 * V.card ∧ ∀ t ∈ V, ∀ x ∈ N t, c x = c (label t) → x = label t := by
  classical
  let C := Fin i → Fin (6 * d)
  let bad (t : α) : Finset C := ((N t).erase (label t)).biUnion fun x => collisions (6 * d) x (label t)
  have hb (t) (ht : t ∈ U) : 6 * (bad t).card ≤ Fintype.card C := by
    let A := (N t).erase (label t)
    have hA : A.card ≤ d := card_erase_le.trans (hN t ht)
    apply Nat.le_of_mul_le_mul_right _ hd
    calc
      6 * (bad t).card * d = (bad t).card * (6 * d) := by ring
      _ ≤ (∑ x ∈ A, (collisions (6 * d) x (label t)).card) * (6 * d) :=
        Nat.mul_le_mul_right _ card_biUnion_le
      _ ≤ ∑ _ ∈ A, Fintype.card C := by
        rw [sum_mul]
        exact sum_le_sum (fun x hx => collision_bound (mem_erase.mp hx).1)
      _ ≤ Fintype.card C * d := by
        simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm A.card]
        exact Nat.mul_le_mul_left _ hA
  have havg : (∑ c : C, 6 * (U.filter fun t => c ∈ bad t).card) ≤ ∑ _ : C, U.card := by
    calc
      _ = ∑ t ∈ U, 6 * (bad t).card := by
        simp_rw [card_filter, mul_sum]
        rw [sum_comm]
        simp [← mul_sum, mul_comm]
      _ ≤ ∑ _ ∈ U, Fintype.card C := sum_le_sum hb
      _ = _ := by simp [mul_comm]
  have : Nonempty C := ⟨fun _ => ⟨0, by omega⟩⟩
  obtain ⟨c, _, hc⟩ := exists_le_of_sum_le univ_nonempty havg
  refine ⟨c, U.filter (fun t => c ∉ bad t), filter_subset _ _, ?_, ?_⟩
  · have he := card_filter_add_card_filter_not (s := U) (fun t => c ∈ bad t)
    omega
  · intro t ht x hx he
    by_contra hne
    exact (mem_filter.mp ht).2 (mem_biUnion.mpr
      ⟨x, mem_erase.mpr ⟨hne, hx⟩, mem_filter.mpr ⟨mem_univ _, he⟩⟩)

theorem color {i j k d e f : ℕ} (S U : Finset (Cell i j k))
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (hr : ∀ t ∈ U, (rows S t).card ≤ d) (hc : ∀ t ∈ U, (cols S t).card ≤ e)
    (hi : ∀ t ∈ U, (inner S t).card ≤ f) :
    ∃ (a : Fin i → Fin (6 * d)) (b : Fin j → Fin (6 * e)) (c : Fin k → Fin (6 * f))
      (V : Finset (Cell i j k)), V ⊆ U ∧ U.card ≤ 2 * V.card ∧
      (∀ t ∈ V, ∀ x ∈ rows S t, a x = a t.1 → x = t.1) ∧
      (∀ t ∈ V, ∀ y ∈ cols S t, b y = b t.2.1 → y = t.2.1) ∧
      (∀ t ∈ V, ∀ z ∈ inner S t, c z = c t.2.2 → z = t.2.2) := by
  obtain ⟨a, X, hX, hx, ha⟩ := one_label U (·.1) (rows S) hd hr
  obtain ⟨b, Y, hY, hy, hb⟩ := one_label X (·.2.1) (cols S) he fun t ht => hc t (hX ht)
  obtain ⟨c, V, hV, hv, hc⟩ := one_label Y (·.2.2) (inner S) hf fun t ht => hi t (hX (hY ht))
  exact ⟨a, b, c, V, hV.trans (hY.trans hX), by omega,
    fun t ht => ha t (hY (hV ht)), fun t ht => hb t (hV ht), hc⟩

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Sparse
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Sparse

def DegreeBound (F : Type*) [Field F] : Prop :=
  ∀ i j k I J K r : ℕ, 0 < I → 0 < J → 0 < K →
    ∀ (w : Fin i → Fin j → Fin k → F) (U : Finset (Cell i j k)), U ⊆ support w →
      (∀ t ∈ U, (rows (support w) t).card ≤ I) →
      (∀ t ∈ U, (cols (support w) t).card ≤ J) →
      (∀ t ∈ U, (inner (support w) t).card ≤ K) →
      WeightedRankLE w r →
        U.card * Real.exp (exponent F (Real.log I) (Real.log J) (Real.log K)) ≤
          432 * (I : ℝ) * J * K * r

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Sparse
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Sparse
open Finset

variable {F : Type*} [Field F] {i j k n : ℕ}

def pack (p : Fin n → Cell i j k) : Cell (i ^ n) (j ^ n) (k ^ n) :=
  (finFunctionFinEquiv (fun l => (p l).1), finFunctionFinEquiv (fun l => (p l).2.1),
    finFunctionFinEquiv (fun l => (p l).2.2))

theorem pack_injective : Function.Injective (@pack i j k n) := by
  let unpack (t : Cell (i ^ n) (j ^ n) (k ^ n)) (l : Fin n) :=
    (finFunctionFinEquiv.symm t.1 l, finFunctionFinEquiv.symm t.2.1 l,
      finFunctionFinEquiv.symm t.2.2 l)
  apply Function.LeftInverse.injective (g := unpack)
  intro p
  funext l
  simp [unpack, pack]

variable (w : Fin i → Fin j → Fin k → F) (p : Fin n → Cell i j k)

theorem card_support : (support w).card = supportSize w := by
  classical
  rw [support, card_filter, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, ite_not]
  rw [sum_comm]
  rfl

theorem mem_pack : pack p ∈ support (WPower w n) ↔ ∀ l, p l ∈ support w := by
  simp only [support, mem_filter, mem_univ, true_and]
  simp [WPower, pack, prod_ne_zero_iff]

private theorem count_digits {d : ℕ} (A : Finset (Fin (d ^ n))) (B : Fin n → Finset (Fin d))
    (h : ∀ x, x ∈ A ↔ ∀ l, finFunctionFinEquiv.symm x l ∈ B l) :
    A.card = ∏ l, (B l).card := by
  have he : A = (Fintype.piFinset B).map finFunctionFinEquiv.toEmbedding := by
    ext x
    rw [h, mem_map_equiv, Fintype.mem_piFinset]
  rw [he, card_map, Fintype.card_piFinset]

theorem rows_power :
    (rows (support (WPower w n)) (pack p)).card = ∏ l, (rows (support w) (p l)).card := by
  apply count_digits
  intro x
  simp only [rows, mem_filter, mem_univ, true_and]
  simp only [support, mem_filter, mem_univ, true_and]
  simp [WPower, pack, prod_ne_zero_iff]

theorem cols_power :
    (cols (support (WPower w n)) (pack p)).card = ∏ l, (cols (support w) (p l)).card := by
  apply count_digits
  intro x
  simp only [cols, mem_filter, mem_univ, true_and]
  simp only [support, mem_filter, mem_univ, true_and]
  simp [WPower, pack, prod_ne_zero_iff]

theorem inner_power :
    (inner (support (WPower w n)) (pack p)).card = ∏ l, (inner (support w) (p l)).card := by
  apply count_digits
  intro x
  simp only [inner, mem_filter, mem_univ, true_and]
  simp only [support, mem_filter, mem_univ, true_and]
  simp [WPower, pack, prod_ne_zero_iff]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Sparse
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Sparse
open OAI.LinearAlgebra.TensorSpectrum

theorem fiber {F : Type*} [Field F] {i j k m : ℕ}
    (w : Fin i → Fin j → Fin k → F) (e : Fin m ≃ support w) (n : ℕ) (t : TagWords.CountVector m n) :
    ∃ U : Finset (Cell (i ^ n) (j ^ n) (k ^ n)), U ⊆ support (WPower w n) ∧
      U.card = (TagWords.fiber t).card ∧ ∀ p ∈ U,
        (rows (support (WPower w n)) p).card = TagWords.countWeight (fun a => (rows (support w) (e a).val).card) t ∧
        (cols (support (WPower w n)) p).card = TagWords.countWeight (fun a => (cols (support w) (e a).val).card) t ∧
        (inner (support (WPower w n)) p).card = TagWords.countWeight (fun a => (inner (support w) (e a).val).card) t := by
  let f : TagWords.Word m n ↪ Cell (i ^ n) (j ^ n) (k ^ n) :=
    ⟨fun x => pack fun l => (e (x l)).val, fun _ _ he =>
      funext fun l => e.injective (Subtype.ext (congrFun (pack_injective he) l))⟩
  refine ⟨(TagWords.fiber t).map f, ?_, Finset.card_map _, ?_⟩
  · intro p hp
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hp
    exact (mem_pack w _).2 fun l => (e (x l)).property
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hp
    rw [show f x = pack (fun l => (e (x l)).val) from rfl, rows_power, cols_power, inner_power]
    have he (a : Fin m → ℕ) : ∏ l, a (x l) = TagWords.countWeight a t :=
      TagWords.wordWeight_eq_of_mem_fiber a hx
    exact ⟨he (fun a => (rows (support w) (e a).val).card),
      he (fun a => (cols (support w) (e a).val).card),
      he (fun a => (inner (support w) (e a).val).card)⟩

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Sparse
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Sparse
open Finset

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

private def left (S : Finset (X × Y)) (y : Y) := univ.filter fun x => (x, y) ∈ S

private def right (S : Finset (X × Y)) (x : X) := univ.filter fun y => (x, y) ∈ S

private theorem sum_right (S : Finset (X × Y)) (f : X × Y → ℝ) :
    ∑ x, ∑ y ∈ right S x, f (x, y) = ∑ p ∈ S, f p := by
  simp only [right, sum_filter]
  rw [← Fintype.sum_prod_type (fun p => if p ∈ S then f p else 0)]
  simp

private theorem count_right (S : Finset (X × Y)) : ∑ x, ((right S x).card : ℝ) = S.card := by
  simpa using sum_right S (fun _ => 1)

private theorem count_left (S : Finset (X × Y)) : ∑ y, ((left S y).card : ℝ) = S.card := by
  rw [← count_right S]
  simp only [left, right, card_filter, Nat.cast_sum]
  rw [sum_comm]

private theorem pair_bound (S : Finset (X × Y)) :
    ∑ p ∈ S, (Real.log (right S p.1).card + Real.log (left S p.2).card) ≤
      S.card * Real.log S.card := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  let a x := ((right S x).card : ℝ)
  let b y := ((left S y).card : ℝ)
  let m : ℝ := S.card
  have hm : 0 < m := Nat.cast_pos.mpr hS.card_pos
  have hsum : ∑ p ∈ S, a p.1 * b p.2 ≤ m * m := by
    calc
      _ ≤ ∑ p : X × Y, a p.1 * b p.2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by
        intro p _ _
        unfold a b
        positivity)
      _ = m * m := by
        rw [Fintype.sum_prod_type]
        simp only [← mul_sum, ← sum_mul, a, b, count_left, count_right, m]
  calc
    _ ≤ ∑ p ∈ S, (a p.1 * b p.2 / m - 1 + Real.log m) := by
      apply sum_le_sum
      rintro ⟨x, y⟩ hxy
      have ha : 0 < a x := Nat.cast_pos.mpr (card_pos.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, hxy⟩⟩)
      have hb : 0 < b y := Nat.cast_pos.mpr (card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hxy⟩⟩)
      have hh := Real.log_le_sub_one_of_pos (div_pos (mul_pos ha hb) hm)
      rw [Real.log_div (mul_pos ha hb).ne' hm.ne', Real.log_mul ha.ne' hb.ne'] at hh
      exact sub_le_iff_le_add.mp hh
    _ ≤ _ := by
      simp only [sum_add_distrib, sum_sub_distrib, ← sum_div, sum_const, nsmul_eq_mul, mul_one]
      change _ / m - m + m * Real.log m ≤ m * Real.log m
      linarith only [(div_le_iff₀ hm).mpr hsum]

theorem premium_nonneg {i j k : ℕ} (S : Finset (Cell i j k)) (hS : S.Nonempty) :
    0 ≤ premium S := by
  have hm : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have h₁ := pair_bound S
  have h₂ : ∑ p ∈ S, (Real.log (cols S p).card + Real.log (inner S p).card) ≤
      ∑ p ∈ S, Real.log (right S p.1).card := by
    rw [← sum_right S, ← sum_right S]
    apply sum_le_sum
    intro x _
    have he (t : Fin j × Fin k) : cols S (x, t) = left (right S x) t.2 := by
      ext y; simp [cols, left, right]
    have hf (t : Fin j × Fin k) : inner S (x, t) = right (right S x) t.1 := by
      ext z; simp [inner, right]
    simp only [he, hf, sum_const, nsmul_eq_mul]
    simpa only [add_comm] using pair_bound (right S x)
  unfold premium
  apply div_nonneg _ (Real.log_nonneg (by norm_num))
  apply sub_nonneg.mpr
  unfold conditional
  rw [div_le_iff₀ hm, mul_comm]
  have he (t : Cell i j k) : rows S t = left S t.2 := rfl
  simp only [he, sum_add_distrib] at *
  linarith only [h₁, h₂]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Sparse
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Sparse
open OAI.LinearAlgebra.TensorSpectrum.TagWords

def unitWeight (s : ℝ) (x y z : ℕ) := Real.exp (s * (Real.log x + Real.log y + Real.log z))

variable {m n : ℕ}

private theorem log_count (a : Fin m → ℕ) (ha : ∀ i, 0 < a i) (t : CountVector m n) :
    Real.log (countWeight a t : ℕ) = ∑ i, (t i).val * Real.log (a i) := by
  simp only [countWeight, Nat.cast_prod, Nat.cast_pow]
  rw [Real.log_prod (fun i _ => pow_ne_zero _ (by exact_mod_cast (ha i).ne'))]
  simp only [Real.log_pow]

theorem unit_count (s : ℝ) (a b c : Fin m → ℕ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i) (t : CountVector m n) :
    countWeight (fun i => unitWeight s (a i) (b i) (c i)) t =
      unitWeight s (countWeight a t) (countWeight b t) (countWeight c t) := by
  unfold unitWeight
  rw [log_count a ha t, log_count b hb t, log_count c hc t,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Real.exp_nat_mul]
  congr 1
  ring

theorem sum_exp_lower (hm : 0 < m) (a : Fin m → ℝ) :
    m * Real.exp ((∑ i, a i) / m) ≤ ∑ i, Real.exp (a i) := by
  have hm' : 0 < (m : ℝ) := by positivity
  have hp : 0 < ∑ i, Real.exp (a i) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let b := (m : ℝ)⁻¹ * ∑ i, Real.exp (a i)
  have he := TensorSpectrum.weighted_log_le_log_of_sum_le (fun _ => (m : ℝ)⁻¹)
    (fun i => Real.exp (a i)) b (fun _ => by positivity) (by simp [hm.ne'])
    (fun _ => Real.exp_pos _) (by unfold b; positivity) (by unfold b; rw [Finset.mul_sum])
  simp only [Real.log_exp, b, inv_mul_eq_div, ← Finset.sum_div] at he
  rw [mul_comm, ← le_div_iff₀ hm']
  exact (Real.le_log_iff_exp_le (by positivity)).mp he

variable {i j k : ℕ} (S : Finset (Cell i j k)) (e : Fin S.card ≃ S)

def rCount (a : Fin S.card) := (rows S (e a).val).card
def cCount (a : Fin S.card) := (cols S (e a).val).card
def kCount (a : Fin S.card) := (inner S (e a).val).card

theorem rCount_pos (a) : 0 < rCount S e a := Finset.card_pos.mpr
  ⟨(e a).val.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e a).property⟩⟩

theorem cCount_pos (a) : 0 < cCount S e a := Finset.card_pos.mpr
  ⟨(e a).val.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e a).property⟩⟩

theorem kCount_pos (a) : 0 < kCount S e a := Finset.card_pos.mpr
  ⟨(e a).val.2.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e a).property⟩⟩

def weight (s : ℝ) (a : Fin S.card) := unitWeight s (rCount S e a) (cCount S e a) (kCount S e a)

theorem exp_conditional (h : S.Nonempty) (s : ℝ) :
    S.card * Real.exp (s * conditional S) ≤ ∑ a, weight S e s a := by
  let f (t : Cell i j k) := Real.log (rows S t).card + Real.log (cols S t).card +
    Real.log (inner S t).card
  have he : ∑ a, s * f (e a).val = s * ∑ t ∈ S, f t := by
    rw [← Finset.mul_sum, e.sum_comp (fun t => f t.val), Finset.sum_coe_sort]
  have hp := sum_exp_lower h.card_pos (fun a => s * f (e a).val)
  rw [he, mul_div_assoc] at hp
  exact hp

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Sparse
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle

variable {F : Type*} [Field F] {i j k : ℕ}
  {w : Fin i → Fin j → Fin k → F} {u : Finset (Pos i j)}

private theorem size_cells (hw : ∀ x y z, w x y z ≠ 0 ↔ (x, y) ∈ u) :
    supportSize w = u.card * k := by
  classical
  have he x y z : (if w x y z = 0 then 0 else 1) = (if (x, y) ∈ u then 1 else 0 : ℕ) := by
    by_cases h : (x, y) ∈ u
    · simp [h, (hw x y z).mpr h]
    · simp [h, not_ne_iff.mp (mt (hw x y z).mp h)]
  unfold supportSize
  simp_rw [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type (fun p : Pos i j => k * if p ∈ u then 1 else 0)]
  simp [mul_ite]

theorem power_cells (hw : ∀ x y z, w x y z ≠ 0 ↔ (x, y) ∈ u) (hk : 0 < k) (n : ℕ) :
    ∃ v : Finset (Pos (i ^ n) (j ^ n)), v.card = u.card ^ n ∧
      ∀ x y z, WPower w n x y z ≠ 0 ↔ (x, y) ∈ v := by
  classical
  let v : Finset (Pos (i ^ n) (j ^ n)) := Finset.univ.filter fun p =>
    ∀ l : Fin n, (finFunctionFinEquiv.symm p.1 l, finFunctionFinEquiv.symm p.2 l) ∈ u
  have hv x y z : WPower w n x y z ≠ 0 ↔ (x, y) ∈ v := by
    simp [WPower, v, Finset.prod_ne_zero_iff, hw]
  refine ⟨v, ?_, hv⟩
  have he := supportSize_power w n
  rw [size_cells hv, size_cells hw, mul_pow] at he
  exact Nat.eq_of_mul_eq_mul_right (pow_pos hk n) he

theorem short_pow (i j q n : ℕ) : short (i ^ n) (j ^ n) (q ^ n) = n * short i j q := by
  unfold short
  simp only [Nat.cast_pow, Real.log_pow, mul_div_assoc, mul_min_of_nonneg _ _ (Nat.cast_nonneg n)]

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end
end

section
namespace OAI.LinearAlgebra.MatrixExponent

theorem rank_lower {F : Type*} [Field F] {n r : ℕ} (h : RankLE F n r) :
    n ^ 2 ≤ r := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [pow_two]
    exact Rectangle.RankLE.area h (Nat.pos_of_ne_zero hn)

end OAI.LinearAlgebra.MatrixExponent
end

section

namespace OAI.LinearAlgebra.MatrixExponent

variable {F K : Type*} [Field F] [Field K] {n m r s : ℕ}

theorem rank_map (f : F →+* K) (h : RankLE F n r) : RankLE K n r :=
  Rectangle.RankLE.map h f

theorem rank_mul (h : RankLE F n r) (h' : RankLE F m s) : RankLE F (n * m) (r * s) :=
  Rectangle.RankLE.tensor h h'

theorem rank_pow (h : RankLE F n r) (k : ℕ) : RankLE F (n ^ k) (r ^ k) :=
  Rectangle.RankLE.pow h k

end OAI.LinearAlgebra.MatrixExponent
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Integral

abbrev Pos := Rectangle.Pos
abbrev Var := Rectangle.Var
abbrev Poly (F : Type*) [CommRing F] (i j k : ℕ) := MvPolynomial (Var i j k) F
abbrev side := Rectangle.side

abbrev input (F : Type*) [CommRing F] {i j k : ℕ} (x : Var i j k) : Poly F i j k :=
  MvPolynomial.X x

inductive Build {K : Type*} [CommRing K] (S : Set K) : ℕ → Set K → Prop
  | nil : Build S 0 S
  | add {m T x y} : Build S m T → x ∈ T → y ∈ T → Build S (m + 1) (insert (x + y) T)
  | sub {m T x y} : Build S m T → x ∈ T → y ∈ T → Build S (m + 1) (insert (x - y) T)
  | mul {m T x y} : Build S m T → x ∈ T → y ∈ T → Build S (m + 1) (insert (x * y) T)

def initial (F : Type*) [CommRing F] (i j k : ℕ) : Set (Poly F i j k) :=
  Set.range (algebraMap F (Poly F i j k)) ∪ Set.range (input F)

def output (F : Type*) [CommRing F] {i j k : ℕ} (p : Pos i j) : Poly F i j k :=
  ∑ l : Fin k, input F (.inl (p.1, l)) * input F (.inr (l, p.2))

def Computes (F : Type*) [CommRing F] (i j k m : ℕ) : Prop :=
  ∃ T, Build (initial F i j k) m T ∧ ∀ p : Pos i j, output F p ∈ T

def Admissible (F : Type*) [CommRing F] (a b c s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    ∃ m : ℕ, Computes F (side n a) (side n b) (side n c) m ∧
      (m : ℝ) ≤ C * (n : ℝ) ^ (s + ε)

def exponent (F : Type*) [CommRing F] (a b c : ℝ) : ℝ := sInf {s | Admissible F a b c s}

def Rank (F : Type*) [CommRing F] (i j k r : ℕ) : Prop :=
  ∃ (a : Fin r → Pos i k → F) (b : Fin r → Pos k j → F) (c : Fin r → Pos i j → F),
    ∀ x y z, ∑ l : Fin r, a l x * b l y * c l z =
      if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then 1 else 0

end OAI.LinearAlgebra.MatrixExponent.Integral
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Threshold

def width (n : ℕ) (x y a : ℝ) := ⌈a * (n : ℝ) ^ (x * y)⌉₊

def gain (b C u : ℝ) := Real.exp (-u) * (max (b + C * u) 0) ^ 2 / 4

def optimum (b C : ℝ) := if b ≤ 2 * C then C ^ 2 * Real.exp (b / C - 2) else b ^ 2 / 4

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Threshold
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle

def largest (i j k : ℕ) := max (i * j) (max (i * k) (j * k))

def value (F : Type*) [Field F] (i j k : ℕ) : ℝ :=
  Real.exp (exponent F (Real.log i) (Real.log j) (Real.log k))

def slope (F : Type*) [Field F] (i j k : ℕ) : ℝ :=
  Real.log (value F i j k) / Real.log ((i : ℝ) * j * k)

def Speedup.cStar : ℝ := sSup {y | ∃ v : ℝ, 2 < v ∧ y = ((v - 1) ^ (3 / 4 : ℝ) - 1) / v}

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end
end
