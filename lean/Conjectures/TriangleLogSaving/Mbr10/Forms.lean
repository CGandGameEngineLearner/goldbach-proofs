import Conjectures.TriangleLogSaving.Mbr10.Trace
import Conjectures.TriangleLogSaving.Mbr10.BetaBound

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Filter Finset
open scoped Classical
noncomputable section
namespace MBR

variable {ι : Type}

abbrev Plan (ι : Type) := ι → Act → ℝ

def value2 (U : Finset ι) (A : Form ι) (p q : Plan ι) :=
  ∑ i ∈ U, ∑ o, ∑ r ∈ U, ∑ v, p i o * q r v * A i o r v

def value (U : Finset ι) (A : Form ι) (p : Plan ι) := value2 U A p p

def wtSq (U : Finset ι) (p : Plan ι) := ∑ i ∈ U, ∑ o, (p i o)^2

def Symm (A : Form ι) := ∀ i o r v, A i o r v = A r v i o

theorem kernel_symm (T : ℝ) (x : ι → Act → ℝ) : Symm (Kernel.matrix T x) :=
  fun _ _ _ _ => Kernel.entry_symm _ _ _

theorem value2_swap (U : Finset ι) {A : Form ι} (h : Symm A) (p q : Plan ι) :
    value2 U A p q = value2 U A q p := by
  unfold value2
  rw [←sum_product' (f:=fun i o => ∑ r ∈ U, ∑ v, p i o * q r v * A i o r v)]
  rw [←sum_product' (f:=fun r v => ∑ i ∈ U, ∑ o, q r v * p i o * A r v i o)]
  simp_rw [←sum_product' U (univ : Finset Act)]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [h,mul_comm (p _ _)]

theorem value2_add (U : Finset ι) (A : Form ι) (p q r : Plan ι) :
    value2 U A (p+q) r = value2 U A p r + value2 U A q r := by
  simp only [value2,Pi.add_apply,add_mul,sum_add_distrib]

theorem value2_add' (U : Finset ι) (A : Form ι) (p q r : Plan ι) :
    value2 U A p (q+r) = value2 U A p q + value2 U A p r := by
  simp only [value2,Pi.add_apply,mul_add,add_mul,sum_add_distrib]

theorem value2_smul (U : Finset ι) (A : Form ι) (p q : Plan ι) (a : ℝ) :
    value2 U A (a • p) q = a * value2 U A p q := by
  simp only [value2,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]

theorem value2_smul' (U : Finset ι) (A : Form ι) (p q : Plan ι) (a : ℝ) :
    value2 U A p (a • q) = a * value2 U A p q := by
  simp only [value2,Pi.smul_apply,smul_eq_mul,mul_sum,mul_left_comm,mul_comm]

theorem value2_sum {δ : Type} (U : Finset ι) (A : Form ι) (J : Finset δ)
    (f : δ → Plan ι) (p : Plan ι) : value2 U A (∑ j ∈ J, f j) p =
      ∑ j ∈ J, value2 U A (f j) p := by
  induction J using Finset.induction_on with
  | empty => simp [value2]
  | @insert j s hj ih => rw [sum_insert hj,sum_insert hj,value2_add,ih]

theorem value2_sum' {δ : Type} (U : Finset ι) (A : Form ι) (J : Finset δ)
    (f : δ → Plan ι) (p : Plan ι) : value2 U A p (∑ j ∈ J, f j) =
      ∑ j ∈ J, value2 U A p (f j) := by
  induction J using Finset.induction_on with
  | empty => simp [value2]
  | @insert j s hj ih => rw [sum_insert hj,sum_insert hj,value2_add',ih]

theorem value_shift (U : Finset ι) {A : Form ι} (h : Symm A) (p q : Plan ι) (a : ℝ) :
    value U A (p+a • q) = value U A p + 2*a*value2 U A p q + a^2 * value U A q := by
  simp only [value,value2_add,value2_add',value2_smul,value2_smul']
  rw [value2_swap U h q p]
  ring

theorem total_add {d : Type} (U : Finset ι) (f : ι → Act → V d) (p q : Plan ι) :
    total U f (p+q) = total U f p + total U f q := by
  simp only [total,Pi.add_apply,add_smul,sum_add_distrib]

theorem total_smul {d : Type} (U : Finset ι) (f : ι → Act → V d) (p : Plan ι) (a : ℝ) :
    total U f (a • p) = a • total U f p := by
  simp only [total,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]

theorem total_sum {d δ : Type} (U : Finset ι) (f : ι → Act → V d) (J : Finset δ)
    (g : δ → Plan ι) : total U f (∑ j ∈ J, g j) = ∑ j ∈ J, total U f (g j) := by
  induction J using Finset.induction_on with
  | empty => simp [total]
  | @insert j s hj ih => rw [sum_insert hj,sum_insert hj,total_add,ih]

theorem law_sq {p : Act → ℝ} (hp : Law p) : ∑ j, (p j)^2 ≤ 1 := by
  apply le_trans _ hp.2.le
  exact sum_le_sum fun j _ => by nlinarith [hp.1 j,hp.cap j]

theorem wtSq_le {U : Finset ι} {p : Plan ι} (hp : Valid U p) : wtSq U p ≤ U.card := by
  have hh := sum_le_sum (s:=U) fun i hi => law_sq (hp i hi)
  simpa [wtSq] using hh

theorem wtSq_nn (U : Finset ι) (p : Plan ι) : 0 ≤ wtSq U p :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

end MBR
end
