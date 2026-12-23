import Conjectures.TriangleLogSaving.Mbr10.Bessel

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
namespace MBR.Rounding

def splitRow (p : Act → ℝ) := ∃ a b, a ≠ b ∧ 0 < p a ∧ 0 < p b

theorem row_vertex {p : Act → ℝ} (hp : Law p) (hn : ¬splitRow p) :
    ∃ a, p = pure a := by
  have hex : ∃ a, 0 < p a := by
    by_contra! h
    have he : (∑ i, p i) ≤ 0 := sum_nonpos fun i _ => h i
    linarith [hp.2]
  obtain ⟨a,ha⟩ := hex
  have hz (j : Act) (_ : j ∈ univ) (hj : j ≠ a) : p j = 0 := by
    apply le_antisymm _ (hp.1 _)
    exact le_of_not_gt fun hh => hn ⟨j,a,hj,hh,ha⟩
  have he := hp.2
  rw [sum_eq_single a hz (by simp)] at he
  refine ⟨a,?_⟩
  funext j
  by_cases hj : j = a
  · simp [pure,hj,he]
  · simp [pure,hj,hz j (mem_univ j) hj]

theorem pure_diff_sq {a b : Act} (ha : a ≠ b) :
    (∑ o, (pure a o - pure b o)^2) = 2 := by
  have he (o : Act) : (pure a o - pure b o)^2 = pure a o + pure b o := by
    by_cases ho : o = a
    · simp [pure,ho,ha]
    by_cases hv : o = b
    · simp [pure,hv,ha.symm]
    · simp [pure,ho,hv]
  simp only [he,sum_add_distrib,(pure_law a).2,(pure_law b).2]
  norm_num

variable {ι d : Type} [DecidableEq ι]

def mixedSet (U : Finset ι) (p : Plan ι) := U.filter fun i => splitRow (p i)

def switch (F : Finset ι) (a b : ↥F → Act) (j : ↥F) := transfer {j.val} (a j) (b j)

def path (F : Finset ι) (a b : ↥F → Act) (u : ↥F → ℝ) :=
  ∑ i, u i • switch F a b i

variable {F U : Finset ι} {a b : ↥F → Act} {u : ↥F → ℝ}

theorem path_on (j : ↥F) (o : Act) :
    path F a b u j.val o = u j * (pure (a j) o - pure (b j) o) := by
  rw [path,Finset.sum_apply,Finset.sum_apply,sum_eq_single j]
  · simp only [Pi.smul_apply,smul_eq_mul,switch,transfer_mem (mem_singleton_self _)]
  · intro k _ hk
    have h : j.val ∉ ({k.val}:Finset ι) := fun he => hk (Subtype.ext (mem_singleton.mp he).symm)
    simp [switch,transfer_off h]
  · simp

theorem path_out {i : ι} (hi : i ∉ F) (o : Act) : path F a b u i o = 0 := by
  rw [path,Finset.sum_apply,Finset.sum_apply]
  apply sum_eq_zero
  intro j _
  have h : i ∉ ({j.val}:Finset ι) := fun he => hi ((mem_singleton.mp he).symm ▸ j.property)
  simp [switch,transfer_off h]

theorem path_sum (i : ι) : ∑ o, path F a b u i o = 0 := by
  by_cases hi : i ∈ F
  · have hh (o : Act) := path_on (a:=a) (b:=b) (u:=u) (⟨i,hi⟩ : ↥F) o
    simp only [hh,←mul_sum,sum_sub_distrib,(pure_law _).2]
    ring
  · simp [path_out hi]

theorem path_sq (hs : F ⊆ U) (ha : ∀ j, a j ≠ b j) (hu : sumSq u = 1) :
    wtSq U (path F a b u) = 2 := by
  rw [wtSq,←sum_subset hs (f:=fun i => ∑ o, path F a b u i o ^2)
    (fun i _ hi => by simp [path_out hi]),Finset.sum_subtype (p:=fun i => i ∈ F) _ (fun _ => Iff.rfl)]
  simp only [path_on,mul_pow,←mul_sum,pure_diff_sq (ha _),←sum_mul]
  change sumSq u * 2 = 2
  rw [hu,one_mul]

theorem path_total (f : ι → Act → V d) :
    total U f (path F a b u) = ∑ i, u i • total U f (switch F a b i) := by
  simp only [path,total_sum,total_smul]

theorem path_value (A : Form ι) :
    value U A (path F a b u) =
      bilinear (fun i j => value2 U A (switch F a b i) (switch F a b j)) u u := by
  simp only [value,path,value2_sum,value2_sum',value2_smul,value2_smul',bilinear,mv,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

def Small (U : Finset ι) (A : Form ι) := ∀ i ∈ U, ∀ r ∈ U, ∀ o v, |A i o r v| ≤ 3

theorem switch_bound (hs : F ⊆ U) {A : Form ι} (hA : Small U A) (i j : ↥F) :
    |value2 U A (switch F a b i) (switch F a b j)| ≤ 12 := by
  have hi := hs i.property
  have hj := hs j.property
  rw [switch,switch,transfer_pair (singleton_subset_iff.mpr hi) (singleton_subset_iff.mpr hj),
    sum_singleton,sum_singleton]
  have h1 := abs_le.mp (hA _ hi _ hj (a i) (a j))
  have h2 := abs_le.mp (hA _ hi _ hj (a i) (b j))
  have h3 := abs_le.mp (hA _ hi _ hj (b i) (a j))
  have h4 := abs_le.mp (hA _ hi _ hj (b i) (b j))
  rw [abs_le]
  constructor <;> linarith [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2]

end MBR.Rounding
end
