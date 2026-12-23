import Conjectures.TriangleLogSaving.Mbr10.Control

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Finset
open scoped Classical
noncomputable section
namespace MBR

variable {ι : Type} [DecidableEq ι]

def deltaPlan (S : Finset ι) (a : Act) : Plan ι :=
  fun i => if i ∈ S then pure a else 0

def transfer (S : Finset ι) (a b : Act) := deltaPlan S a - deltaPlan S b

theorem transfer_mem {S : Finset ι} {i : ι} (hi : i ∈ S) (a b o : Act) :
    transfer S a b i o = pure a o - pure b o := by simp [transfer,deltaPlan,hi]

theorem transfer_off {S : Finset ι} {i : ι} (hi : i ∉ S) (a b o : Act) :
    transfer S a b i o = 0 := by simp [transfer,deltaPlan,hi]

theorem transfer_sum (S : Finset ι) (a b : Act) (i : ι) :
    (∑ o, transfer S a b i o) = 0 := by
  by_cases h : i ∈ S
  · simp only [transfer_mem h,sum_sub_distrib,(pure_law a).2,(pure_law b).2,sub_self]
  · simp [transfer_off h]

theorem delta_test {S U : Finset ι} (hs : S ⊆ U) (a : Act) (f : ι → Act → ℝ) :
    (∑ i ∈ U, ∑ o, deltaPlan S a i o * f i o) = ∑ i ∈ S, f i a := by
  have he : ∀ i ∈ U, ∑ o, deltaPlan S a i o * f i o = if i ∈ S then f i a else 0 := by
    intro i _
    by_cases hi : i ∈ S <;> simp [deltaPlan,pure,hi,ite_mul]
  rw [sum_congr rfl he,←sum_filter]
  rw [show (U.filter fun i => i ∈ S) = S by ext; simp;exact fun h => hs h]

theorem delta_pair {S R U : Finset ι} (hs : S ⊆ U) (hr : R ⊆ U) (A : Form ι) (a b : Act) :
    value2 U A (deltaPlan S a) (deltaPlan R b) = ∑ i ∈ S, ∑ r ∈ R, A i a r b := by
  let f (i : ι) (o : Act) := ∑ r ∈ U, ∑ v, deltaPlan R b r v * A i o r v
  have he : value2 U A (deltaPlan S a) (deltaPlan R b) =
      ∑ i ∈ U, ∑ o, deltaPlan S a i o * f i o := by
    simp only [value2,f,mul_sum,mul_assoc]
  rw [he,delta_test hs]
  exact sum_congr rfl (fun i _ => delta_test hr b (A i a))

theorem transfer_pair {S R U : Finset ι} (hs : S ⊆ U) (hr : R ⊆ U) (A : Form ι)
    (a b c d : Act) :
    value2 U A (transfer S a b) (transfer R c d) =
      ∑ i ∈ S, ∑ r ∈ R, (A i a r c - A i a r d - A i b r c + A i b r d) := by
  rw [transfer,transfer,show ∀ x y : Plan ι, x - y = x + (-1:ℝ) • y by
    intros;simp [sub_eq_add_neg],show ∀ x y : Plan ι, x - y = x + (-1:ℝ) • y by
    intros;simp [sub_eq_add_neg]]
  simp only [value2_add,value2_add',value2_smul,value2_smul',delta_pair hs hr,
    sum_add_distrib,sum_sub_distrib]
  ring

def basisShift {n : ℕ} (rows : Fin n → Finset ι) (b : Bool) (p : Channels n) :=
  transfer (rows p.1) (some (b,p.2)) none

def vary {n : ℕ} (rows : Fin n → Finset ι) (b : Bool) (u : Channels n → ℝ) : Plan ι :=
  ∑ p, u p • basisShift rows b p

def mv {δ : Type} [Fintype δ] (A : δ → δ → ℝ) (u : δ → ℝ) (i : δ) :=
  ∑ j, A i j * u j

def bilinear {δ : Type} [Fintype δ] (A : δ → δ → ℝ) (u v : δ → ℝ) :=
  ∑ i, u i * mv A v i

def sumSq {δ : Type} [Fintype δ] (u : δ → ℝ) := ∑ i, u i ^ 2

theorem vary_pair {U : Finset ι} {n : ℕ} {rows : Fin n → Finset ι} (hs : ∀ i, rows i ⊆ U)
    (b : Bool) (A : Form ι) (u v : Channels n → ℝ) {a : ℝ} (ha : a ≠ 0) :
    value2 U A (vary rows b u) (vary rows b v) =
      a * bilinear (blockMatrix A b rows a) u v := by
  rw [vary,vary,value2_sum,bilinear,mul_sum]
  apply sum_congr rfl
  intro p _
  rw [value2_smul,value2_sum',mv,mul_sum,mul_sum,mul_sum]
  apply sum_congr rfl
  intro q _
  rw [value2_smul',basisShift,basisShift,transfer_pair (hs _) (hs _)]
  unfold blockMatrix block cross response
  field_simp

theorem vary_total {U : Finset ι} {n : ℕ} {rows : Fin n → Finset ι}
    {d : Type} (f : ι → Act → V d) (b : Bool) (u : Channels n → ℝ) :
    total U f (vary rows b u) = ∑ p, u p • total U f (basisShift rows b p) := by
  simp only [vary,total_sum,total_smul]

end MBR
end
