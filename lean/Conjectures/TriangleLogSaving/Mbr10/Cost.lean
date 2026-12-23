import Conjectures.TriangleLogSaving.Mbr10.Discrete

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Finset Filter
open scoped Classical
noncomputable section
namespace MBR

def stat {ι : Type} (U : Finset ι) (T : ℝ) (z : ι → ℝ) :=
  ∑ i ∈ U, ∑ j ∈ U, Kernel.entry T (z i) (z j)

namespace Rounding
variable {ι : Type} {U : Finset ι} {A : Form ι} {p q v : Plan ι}

def pointMass (a : ι → Act) : Plan ι := fun i => pure (a i)

theorem pointMass_valid (U : Finset ι) (a : ι → Act) : Valid U (pointMass a) :=
  fun i _ => pure_law _

theorem pointMass_stat (U : Finset ι) (T : ℝ) (x : ι → Act → ℝ) (a : ι → Act) :
    value U (Kernel.matrix T x) (pointMass a) = stat U T (fun i => x i (a i)) := by
  unfold value value2 stat
  have he (i : ι) (o : Act) (r : ι) :
      (∑ v, pointMass a i o * pointMass a r v * Kernel.matrix T x i o r v) =
      pointMass a i o * Kernel.entry T (x i o) (x r (a r)) := by
    rw [sum_eq_single (a r)]
    · simp [pointMass,pure,Kernel.matrix]
    · intro j _ hj
      simp [pointMass,pure,hj]
    · simp
  simp only [he,←mul_sum]
  apply sum_congr rfl
  intro i _
  simp [pointMass,pure,ite_mul]

def row (U : Finset ι) (A : Form ι) (q : Plan ι) (i : ι) (o : Act) :=
  ∑ r ∈ U, ∑ v, q r v * A i o r v

theorem row_val (U : Finset ι) (A : Form ι) (p q : Plan ι) :
    value2 U A p q = ∑ i ∈ U, ∑ o, p i o * row U A q i o := by
  simp only [value2,row,mul_sum,mul_assoc]

theorem avg_le {p : Act → ℝ} (hp : Law p) (f : Act → ℝ) {C : ℝ} (h : ∀ o, |f o| ≤ C) :
    |∑ o, p o * f o| ≤ C := by
  apply (abs_sum_le_sum_abs _ _).trans
  have he : (∑ o, p o*C) = C := by rw [←sum_mul,hp.2,one_mul]
  apply le_trans _ he.le
  apply sum_le_sum
  intro j _
  rw [abs_mul,abs_of_nonneg (hp.1 j)]
  exact mul_le_mul_of_nonneg_left (h j) (hp.1 _)

theorem row_bound (hA : Small U A) (hq : Valid U q) {i : ι} (hi : i ∈ U) (o : Act) :
    |row U A q i o| ≤ U.card * (3:ℝ) := by
  unfold row
  rw [←nsmul_eq_mul,←sum_const]
  exact (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun r hr =>
    avg_le (hq _ hr) (A i o r) (hA _ hi _ hr o)

theorem left_dist (hA : Small U A) (hp : Valid U p) (hq : Valid U q) (hv : Valid U v)
    {s : Finset ι} (hs : s ⊆ U) (he : ∀ i ∈ U, i ∉ s → p i = q i) :
    |value2 U A p v - value2 U A q v| ≤ s.card * ((U.card:ℝ)*6) := by
  rw [row_val,row_val,←sum_sub_distrib]
  rw [←sum_subset hs (f:=fun i => (∑ o, p i o*row U A v i o) - ∑ o, q i o*row U A v i o)
    (fun i hi hn => by rw [he i hi hn,sub_self]),←nsmul_eq_mul,←sum_const]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  refine (abs_sub _ _).trans ?_
  have hh := row_bound hA hv (hs hi)
  linarith [avg_le (hp i (hs hi)) _ hh,avg_le (hq i (hs hi)) _ hh]

theorem choice_dist (hs : Symm A) (hA : Small U A) (hp : Valid U p) {a : ι → Act}
    (ha : ∀ i ∈ U, ¬splitRow (p i) → p i = pure (a i)) :
    |value U A p - value U A (pointMass a)| ≤
      12 * (mixedSet U p).card * (U.card:ℝ) := by
  have hh : mixedSet U p ⊆ U := filter_subset _ _
  have he (i : ι) (hi : i ∈ U) (hn : i ∉ mixedSet U p) : p i = pointMass a i :=
    ha i hi fun hv => hn (mem_filter.mpr ⟨hi,hv⟩)
  have hq := pointMass_valid U a
  have h₁ := left_dist hA hp hq hp hh he
  have h₂ := left_dist hA hp hq hq hh he
  rw [value2_swap U hs (pointMass a) p] at h₁
  apply (abs_sub_le _ (value2 U A p (pointMass a)) _).trans
  unfold value
  linarith

end Rounding
end MBR
end
