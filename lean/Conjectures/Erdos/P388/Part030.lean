import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Witt.Basic
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Witt.JetBasic
import Conjectures.Erdos.P388.Part029
import Mathlib
import Mathlib.Tactic.Ring

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Rahil Banthia and the respective upstream authors.
Ported from https://github.com/anotb/equal-products
Revision 8885517ec4fddd377cb9ca5fcc01e72692c4d157
Includes work by OpenAI from revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Sources grouped for release 4.36, imports updated, local abbreviations
expanded, instances made explicit and names disambiguated where needed.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- OAI.NumberTheory.EgyptianFractions.VaughanWeighted
section FileVaughanWeighted
section
namespace OAI
noncomputable section
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace Problem337.Vaughan

def weightedSum (s : Finset ℕ) (w : ℕ → ℂ) (f : ArithmeticFunction ℝ) : ℂ :=
  ∑ n ∈ s, (f n : ℂ) * w n

@[simp] theorem weightedSum_add (s : Finset ℕ) (w : ℕ → ℂ)
    (f g : ArithmeticFunction ℝ) :
    weightedSum s w (f + g) = weightedSum s w f + weightedSum s w g := by
  simp [weightedSum, add_mul, Finset.sum_add_distrib]

@[simp] theorem weightedSum_sub (s : Finset ℕ) (w : ℕ → ℂ)
    (f g : ArithmeticFunction ℝ) :
    weightedSum s w (f - g) = weightedSum s w f - weightedSum s w g := by
  simp [sub_eq_add_neg, weightedSum, add_mul, Finset.sum_add_distrib]

theorem weighted_identity (s : Finset ℕ) (w : ℕ → ℂ) (U V : ℕ) :
    weightedSum s w Λ = weightedSum s w (shortPart V Λ) +
      weightedSum s w (shortPart U (μ : ArithmeticFunction ℝ) * ArithmeticFunction.log) -
      weightedSum s w (typeICoefficient U V * ζ) +
      weightedSum s w (typeIICoefficient U * longPart V Λ) := by
  have h := congrArg (weightedSum s w) (vonMangoldt_identity U V)
  simpa only [weightedSum_add, weightedSum_sub, typeICoefficient, typeIICoefficient] using h

theorem typeII_apply (U V n : ℕ) :
    (typeIICoefficient U * longPart V Λ) n =
      ∑ d ∈ n.divisorsAntidiagonal.filter (fun d => U < d.1 ∧ V < d.2),
        typeIICoefficient U d.1 * Λ d.2 := by
  rw [ArithmeticFunction.mul_apply, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hU : U < d.1
  · by_cases hV : V < d.2 <;> simp [hU, hV]
  · simp [hU, typeIICoefficient_eq_zero U d.1 (not_lt.mp hU)]

lemma positive_interval (N : ℕ) : Finset.Icc 1 N = Finset.Ioc 0 N := by
  ext n
  simp only [Finset.mem_Icc, Finset.mem_Ioc]
  omega

theorem weightedSum_mul (N : ℕ) (w : ℕ → ℂ) (f g : ArithmeticFunction ℝ) :
    weightedSum (Finset.Ioc 0 N) w (f * g) =
      ∑ a ∈ Finset.Ioc 0 N, (f a : ℂ) *
        ∑ b ∈ Finset.Ioc 0 (N / a), (g b : ℂ) * w (a * b) := by
  simpa only [weightedSum, positive_interval, Finset.mul_sum, Complex.ofReal_mul,
    mul_assoc] using sum_real_convolution_eq_nested N f g w

theorem weightedSum_mul_of_support (N A : ℕ) (w : ℕ → ℂ)
    (f g : ArithmeticFunction ℝ) (hf : ∀ a, A < a → f a = 0) :
    weightedSum (Finset.Ioc 0 N) w (f * g) =
      ∑ a ∈ Finset.Ioc 0 (min A N), (f a : ℂ) *
        ∑ b ∈ Finset.Ioc 0 (N / a), (g b : ℂ) * w (a * b) := by
  rw [weightedSum_mul]
  symm
  apply Finset.sum_subset
  · intro a ha
    obtain ⟨ha0, haAN⟩ := Finset.mem_Ioc.mp ha
    exact Finset.mem_Ioc.mpr ⟨ha0, (le_min_iff.mp haAN).2⟩
  · intro a ha hnot
    have hA : A < a := by
      simp only [Finset.mem_Ioc] at ha hnot
      omega
    simp [hf a hA]

theorem first_typeI_eq_sum (N U : ℕ) (w : ℕ → ℂ) :
    weightedSum (Finset.Ioc 0 N) w
        (shortPart U (μ : ArithmeticFunction ℝ) * ArithmeticFunction.log) =
      ∑ a ∈ Finset.Ioc 0 (min U N), ((μ a : ℝ) : ℂ) *
        ∑ b ∈ Finset.Ioc 0 (N / a), (Real.log b : ℂ) * w (a * b) := by
  rw [weightedSum_mul_of_support N U w _ _ (by
    intro a ha
    simp [not_le.mpr ha])]
  apply Finset.sum_congr rfl
  intro a ha
  have haU := (le_min_iff.mp (Finset.mem_Ioc.mp ha).2).1
  simp [haU]

theorem second_typeI_eq_sum (N U V : ℕ) (w : ℕ → ℂ) :
    weightedSum (Finset.Ioc 0 N) w (typeICoefficient U V * ζ) =
      ∑ a ∈ Finset.Ioc 0 (min (U * V) N), (typeICoefficient U V a : ℂ) *
        ∑ b ∈ Finset.Ioc 0 (N / a), w (a * b) := by
  rw [weightedSum_mul_of_support N (U * V) w _ _ (typeICoefficient_eq_zero U V)]
  apply Finset.sum_congr rfl
  intro a ha
  congr 1
  apply Finset.sum_congr rfl
  intro b hb
  simp [ArithmeticFunction.zeta_apply_ne (Nat.ne_of_gt (Finset.mem_Ioc.mp hb).1)]

end Problem337.Vaughan

end

end OAI
end
end FileVaughanWeighted

-- OAI.NumberTheory.EgyptianFractions.ThreePrimePartialSummation
section FileThreePrimePartialSummation
section
namespace OAI
noncomputable section
open scoped BigOperators

namespace Problem337.ThreePrimeAnalysis

theorem weighted_sum_norm_le_partial_sum_bound
    (a b : ℕ → ℂ) (n : ℕ) (B : ℝ)
    (hprefix : ∀ k ≤ n + 1, ‖∑ j ∈ Finset.range k, a j‖ ≤ B) :
    ‖∑ j ∈ Finset.range (n + 1), b j * a j‖ ≤
      B * (‖b n‖ + ∑ j ∈ Finset.range n, ‖b (j + 1) - b j‖) := by
  let A : ℕ → ℂ := fun k => ∑ j ∈ Finset.range k, a j
  have hdiff (j : ℕ) : A (j + 1) - A j = a j := by
    simp [A, Finset.sum_range_succ]
  have hid := Problem337.weighted_difference_sum A b n
  simp only [hdiff, A, Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero] at hid
  rw [hid]
  calc
    _ ≤ ‖b n * ∑ j ∈ Finset.range (n + 1), a j‖ +
        ‖∑ j ∈ Finset.range n, (b (j + 1) - b j) *
          ∑ i ∈ Finset.range (j + 1), a i‖ := norm_sub_le _ _
    _ ≤ ‖b n‖ * B + ∑ j ∈ Finset.range n, ‖b (j + 1) - b j‖ * B := by
      apply add_le_add
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hprefix (n + 1) le_rfl) (norm_nonneg _)
      · apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hprefix (j + 1) (by
          have := Finset.mem_range.mp hj
          omega)) (norm_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring

theorem norm_exp_I_mul_sub_le (x y : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))‖ ≤
      |x - y| := by
  have hid : Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ)) =
      Complex.exp (Complex.I * (y : ℂ)) *
        (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hid, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  simpa only [Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y))

theorem linear_phase_sum_norm_le
    (a : ℕ → ℂ) (N : ℕ) (B α t : ℝ) (hB : 0 ≤ B)
    (hprefix : ∀ k ≤ N, ‖∑ j ∈ Finset.range k, a j‖ ≤ B) :
    ‖∑ j ∈ Finset.range N,
      Complex.exp (Complex.I * ((α + t * j : ℝ) : ℂ)) * a j‖ ≤
        B * (1 + |t| * N) := by
  cases N with
  | zero => simpa using hB
  | succ n =>
    have h := weighted_sum_norm_le_partial_sum_bound a
      (fun j => Complex.exp (Complex.I * ((α + t * j : ℝ) : ℂ))) n B hprefix
    have hvariation :
        (∑ j ∈ Finset.range n,
          ‖Complex.exp (Complex.I * ((α + t * (j + 1 : ℕ) : ℝ) : ℂ)) -
            Complex.exp (Complex.I * ((α + t * j : ℝ) : ℂ))‖) ≤ (n : ℝ) * |t| := by
      calc
        _ ≤ ∑ _j ∈ Finset.range n, |t| := by
          apply Finset.sum_le_sum
          intro j hj
          have heq : α + t * (j + 1 : ℕ) - (α + t * j) = t := by
            push_cast
            ring
          simpa only [heq] using norm_exp_I_mul_sub_le
            (α + t * (j + 1 : ℕ)) (α + t * j)
        _ = _ := by simp
    rw [Complex.norm_exp_I_mul_ofReal] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ hB
    have ht := abs_nonneg t
    push_cast at hvariation ⊢
    nlinarith

theorem twisted_sum_sub_norm_le
    (a b : ℕ → ℂ) (N : ℕ) (B β : ℝ) (hB : 0 ≤ B)
    (hprefix : ∀ k ≤ N,
      ‖(∑ j ∈ Finset.range k, a j) - ∑ j ∈ Finset.range k, b j‖ ≤ B) :
    ‖(∑ j ∈ Finset.range N,
        Complex.exp (Complex.I * ((2 * Real.pi * β * j : ℝ) : ℂ)) * a j) -
      ∑ j ∈ Finset.range N,
        Complex.exp (Complex.I * ((2 * Real.pi * β * j : ℝ) : ℂ)) * b j‖ ≤
      B * (1 + 2 * Real.pi * |β| * N) := by
  have h := linear_phase_sum_norm_le (fun j => a j - b j) N B 0
    (2 * Real.pi * β) hB (by
      intro k hk
      simpa only [Finset.sum_sub_distrib] using hprefix k hk)
  simpa only [zero_add, mul_sub, Finset.sum_sub_distrib, abs_mul,
    abs_of_pos Real.pi_pos, abs_of_pos (show (0 : ℝ) < 2 by norm_num)] using h

end Problem337.ThreePrimeAnalysis

end

end OAI
end
end FileThreePrimePartialSummation

-- Runs.CRTAssemble
section FileCRTAssemble
section
noncomputable section
namespace Consecutive.WittGrid.CRT
open Finset OAI.NumberTheory.ABC.Witt MvPolynomial

variable {K ι κ σ : Type*} [Field K] [DecidableEq ι] [DecidableEq κ]
variable {I : Finset ι} {J : Finset κ} {u : ι → K} {v : κ → K} {n : ℕ}
variable {p s : ℕ} [Fact p.Prime]

structure Partition (I : Finset ι) (u : ι → K) (n : ℕ) where
  E : ι → Polynomial K
  deg : ∀ i ∈ I, (E i).natDegree < n
  total : ∑ i ∈ I, E i * cofactor I u i ^ n = 1

def partition (hI : I.Nonempty) (hu : Set.InjOn u ↑I) (hn : 0 < n) :
    Partition I u n :=
  let h := bounded_inverses hI hu hn
  ⟨h.choose, h.choose_spec.1, h.choose_spec.2⟩

section General

variable {R : Type*} [CommRing R] [Algebra K R]
variable (A : Partition I u n) (B : Partition J v n)

theorem Partition.at_point (x : R) :
    ∑ i ∈ I, Polynomial.aeval x (A.E i) * Polynomial.aeval x (cofactor I u i) ^ n = 1 := by
  simpa only [map_sum, map_mul, map_pow, map_one] using congrArg (Polynomial.aeval x) A.total

def combine (x y : R) (L : ι → κ → R) : R :=
  ∑ i ∈ I, ∑ j ∈ J, (Polynomial.aeval x (A.E i) * Polynomial.aeval y (B.E j)) * L i j

theorem combine_cleared (x y f : R) :
    combine A B x y (fun i j =>
      (Polynomial.aeval x (cofactor I u i) * Polynomial.aeval y (cofactor J v j)) ^ n * f) = f := by
  let U := fun i => Polynomial.aeval x (A.E i) * Polynomial.aeval x (cofactor I u i) ^ n
  let V := fun j => Polynomial.aeval y (B.E j) * Polynomial.aeval y (cofactor J v j) ^ n
  calc
    _ = (∑ i ∈ I, U i) * (∑ j ∈ J, V j) * f := by
      unfold combine
      rw [Finset.sum_mul, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [mul_pow]
      unfold U V
      ring
    _ = f := by rw [show ∑ i ∈ I, U i = 1 from A.at_point x,
      show ∑ j ∈ J, V j = 1 from B.at_point y, one_mul, one_mul]

theorem combine_fixed (x y g : R) (L : ι → κ → R) :
    combine A B x y (fun i j => g * L i j) = g * combine A B x y L := by
  simp only [combine, Finset.mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

end General

variable (A : Partition I u n) (B : Partition J v n)

theorem assemble {x y g f : WP σ s K} {L : ι → κ → WP σ s K}
    {z : σ → W p s K} {d : ℝ}
    (h : ∀ i ∈ I, ∀ j ∈ J,
      Jet z d ((Polynomial.aeval x (cofactor I u i) *
        Polynomial.aeval y (cofactor J v j)) ^ n * f) (g * L i j)) :
    Jet z d f (g * combine A B x y L) := by
  convert Jet.sum (a := fun i => ∑ j ∈ J,
    (Polynomial.aeval x (A.E i) * Polynomial.aeval y (B.E j)) *
      ((Polynomial.aeval x (cofactor I u i) * Polynomial.aeval y (cofactor J v j)) ^ n * f))
    (b := fun i => ∑ j ∈ J,
      (Polynomial.aeval x (A.E i) * Polynomial.aeval y (B.E j)) * (g * L i j))
    (t := I) (fun i hi => Jet.sum (fun j hj =>
      (h i hi j hj).mul_left (Polynomial.aeval x (A.E i) * Polynomial.aeval y (B.E j)))) using 1
  · exact (combine_cleared A B x y f).symm
  · exact (combine_fixed A B x y g L).symm

omit [DecidableEq ι] [DecidableEq κ] in
theorem aeval_degree {x : MvPolynomial σ K} {w : σ → ℝ} {d : ℝ}
    (hx : Deg w d x) (hd : 0 ≤ d) (P : Polynomial K) (hP : P.natDegree < n) :
    Deg w (n * d) (Polynomial.aeval x P) := by
  rw [P.as_sum_support_C_mul_X_pow, map_sum]
  refine Deg.sum fun i hi => ?_
  rw [map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
  refine ((hx.pow i).C_mul _).mono (mul_le_mul_of_nonneg_right ?_ hd)
  exact Nat.cast_le.mpr ((Polynomial.le_natDegree_of_mem_supp _ hi).trans hP.le)

theorem combine_degree {x y : MvPolynomial σ K} {w : σ → ℝ}
    {D dx dy : ℝ} {L : ι → κ → MvPolynomial σ K}
    (hx : Deg w dx x) (hy : Deg w dy y) (hdx : 0 ≤ dx) (hdy : 0 ≤ dy)
    (hL : ∀ i ∈ I, ∀ j ∈ J, Deg w D (L i j)) :
    Deg w (n * dx + n * dy + D) (combine A B x y L) := by
  refine Deg.sum fun i hi => Deg.sum fun j hj => ?_
  exact ((aeval_degree hx hdx _ (A.deg i hi)).mul
    (aeval_degree hy hdy _ (B.deg j hj))).mul (hL i hi j hj)

variable [NeZero s]

omit [Fact p.Prime] in
theorem combine_energy {x y : σ} {D : ℝ} {L : ι → κ → WP σ s K}
    (hL : ∀ i ∈ I, ∀ j ∈ J, Deg (energy p) D (L i j)) :
    Deg (energy p) D (combine A B (X (x, 0)) (X (y, 0)) L) := by
  have hx : Deg (energy p) 0 (X (x, 0) : WP σ s K) := Deg.X (by simp [energy])
  have hy : Deg (energy p) 0 (X (y, 0) : WP σ s K) := Deg.X (by simp [energy])
  simpa using combine_degree A B hx hy le_rfl le_rfl hL

omit [Fact p.Prime] in
theorem combine_scaled {x y : σ} {D : ℝ} {L : ι → κ → WP σ s K}
    {r : σ → ℝ} (hrx : 0 ≤ r x) (hry : 0 ≤ r y)
    (hL : ∀ i ∈ I, ∀ j ∈ J, Deg (scaledWt p r) D (L i j)) :
    Deg (scaledWt p r) (n * r x + n * r y + D)
      (combine A B (X (x, 0)) (X (y, 0)) L) := by
  have hx : Deg (scaledWt p r) (r x) (X (x, 0) : WP σ s K) :=
    Deg.X (by simp [scaledWt, wt])
  have hy : Deg (scaledWt p r) (r y) (X (y, 0) : WP σ s K) :=
    Deg.X (by simp [scaledWt, wt])
  exact combine_degree A B hx hy hrx hry hL

end Consecutive.WittGrid.CRT
end
end
end FileCRTAssemble
