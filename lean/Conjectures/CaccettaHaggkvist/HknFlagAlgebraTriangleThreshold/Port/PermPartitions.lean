import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.GraphCore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-
MIT License

Copyright (c) 2026 Anders Houlberg
Copyright (c) 2026 Chucheng Xiang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Source: Houlberg–Xiang v1.0.1, commit 8e45dce68bef02c196f1c9ee8a7b311cd7a301df.
https://github.com/joangorting/ainders-caccetta-haggkvist-96a-palomar
Basis/certificate adaptations attributed to Chucheng Xiang, CC-BY-4.0:
https://github.com/xccElephant/caccetta-haggkvist-f6
commit 9e7d378a9abc53816c71663adf40506f0a810d36.
https://creativecommons.org/licenses/by/4.0/ . No endorsement.
Full provenance and port modification disclosure in the entry theorem.
-/

namespace HknPort.CH96a

open scoped BigOperators

section EvalAB

 
def evalAB (m d : ℕ) (v : ABVal) : ℤ := (m : ℤ) * v.A + (d : ℤ) * v.B

@[simp] theorem evalAB_zero (m d : ℕ) : evalAB m d ABVal.zero = 0 := by
  simp [evalAB]

@[simp] theorem evalAB_add (m d : ℕ) (x y : ABVal) :
    evalAB m d (x.add y) = evalAB m d x + evalAB m d y := by
  simp only [evalAB, ABVal.A_add, ABVal.B_add]; ring

@[simp] theorem evalAB_addA (m d : ℕ) (x : ABVal) (a : SVal) :
    evalAB m d (x.addA a) = evalAB m d x + (m : ℤ) * a.toInt := by
  simp only [evalAB, ABVal.A_addA, ABVal.B_addA]; ring

@[simp] theorem evalAB_addB (m d : ℕ) (x : ABVal) (b : SVal) :
    evalAB m d (x.addB b) = evalAB m d x + (d : ℤ) * b.toInt := by
  simp only [evalAB, ABVal.A_addB, ABVal.B_addB]; ring

@[simp] theorem evalAB_addApos (m d : ℕ) (x : ABVal) (v : Nat) :
    evalAB m d (x.addApos v) = evalAB m d x + (m : ℤ) * (v : ℤ) := by
  simp only [evalAB, ABVal.A_addApos, ABVal.B_addApos]; ring

@[simp] theorem evalAB_addAneg (m d : ℕ) (x : ABVal) (v : Nat) :
    evalAB m d (x.addAneg v) = evalAB m d x - (m : ℤ) * (v : ℤ) := by
  simp only [evalAB, ABVal.A_addAneg, ABVal.B_addAneg]; ring

@[simp] theorem evalAB_addBpos (m d : ℕ) (x : ABVal) (v : Nat) :
    evalAB m d (x.addBpos v) = evalAB m d x + (d : ℤ) * (v : ℤ) := by
  simp only [evalAB, ABVal.A_addBpos, ABVal.B_addBpos]; ring

@[simp] theorem evalAB_addBneg (m d : ℕ) (x : ABVal) (v : Nat) :
    evalAB m d (x.addBneg v) = evalAB m d x - (d : ℤ) * (v : ℤ) := by
  simp only [evalAB, ABVal.A_addBneg, ABVal.B_addBneg]; ring

 
theorem evalAB_foldl {α : Type*} (m d : ℕ) (step : ABVal → α → ABVal) (h : α → ℤ)
    (hstep : ∀ st x, evalAB m d (step st x) = evalAB m d st + h x)
    (l : List α) (init : ABVal) :
    evalAB m d (l.foldl step init) = evalAB m d init + (l.map h).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, hstep]
    ring

end EvalAB

section MasterPartition


 
theorem sum_partition {α I G : Type*} [Fintype α] [Fintype I] [Fintype G]
    (f : I → G → α)
    (hinj : Function.Injective (fun p : I × G => f p.1 p.2))
    (hcard : Fintype.card I * Fintype.card G = Fintype.card α)
    (F : α → ℤ) :
    ∑ a : α, F a = ∑ i : I, ∑ g : G, F (f i g) := by
  have hbij : Function.Bijective (fun p : I × G => f p.1 p.2) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [Fintype.card_prod, hcard]⟩
  rw [← Fintype.sum_equiv (Equiv.ofBijective _ hbij) (fun p => F (f p.1 p.2)) F (fun _ => rfl)]
  exact Fintype.sum_prod_type (fun p : I × G => F (f p.1 p.2))

 
theorem sum_partition_list {α β G : Type*} [Fintype α] [Fintype G]
    (L : List β) (f : Fin L.length → G → α)
    (hinj : Function.Injective (fun p : Fin L.length × G => f p.1 p.2))
    (hcard : L.length * Fintype.card G = Fintype.card α)
    (F : α → ℤ) :
    ∑ a : α, F a = ∑ i : Fin L.length, ∑ g : G, F (f i g) :=
  sum_partition f hinj (by simpa [Fintype.card_fin] using hcard) F

 
theorem sum_fin_length_eq_list_map_sum {β : Type*} (L : List β) (h : β → ℤ) :
    (∑ i : Fin L.length, h (L.get i)) = (L.map h).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ]
    congr 1

 
noncomputable def permOfInj {n : ℕ} (f : Fin n → Fin n) (hf : Function.Injective f) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, rfl⟩)

@[simp] theorem permOfInj_apply {n : ℕ} (f : Fin n → Fin n) (hf : Function.Injective f) (i : Fin n) :
    permOfInj f hf i = f i := rfl

end MasterPartition

section Perm5Lemmas

 
def perm5Code (σ : Equiv.Perm (Fin 5)) : Nat :=
  (σ 0).val + 5 * ((σ 1).val + 5 * ((σ 2).val + 5 * ((σ 3).val + 5 * (σ 4).val)))

theorem perm5Code_injective : Function.Injective perm5Code := by
  intro σ τ h
  ext i
  have h0 := (σ 0).isLt; have h1 := (σ 1).isLt; have h2 := (σ 2).isLt; have h3 := (σ 3).isLt; have h4 := (σ 4).isLt
  have g0 := (τ 0).isLt; have g1 := (τ 1).isLt; have g2 := (τ 2).isLt; have g3 := (τ 3).isLt; have g4 := (τ 4).isLt
  simp only [perm5Code] at h
  fin_cases i <;> simp <;> omega

 
theorem sum_perm5_dep1 (F : Equiv.Perm (Fin 5) → ℤ) (g : Fin 5 → ℤ)
    (hF : ∀ σ : Equiv.Perm (Fin 5), F σ = g (σ 0)) :
    ∑ σ : Equiv.Perm (Fin 5), F σ = 24 * ∑ r : Fin 5, g r := by
  have hcard : ∀ r : Fin 5, (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => σ 0 = r)).card = 24 := by
    intro r
    have heq : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => σ 0 = r)).card =
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => σ 0 = 0)).card := by
      refine Finset.card_bij (fun σ _ => Equiv.swap 0 r * σ) ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        simp [Equiv.Perm.mul_apply, hσ]
      · intro σ1 _ σ2 _ heq; exact mul_left_cancel heq
      · intro τ hτ
        refine ⟨Equiv.swap 0 r * τ, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
          simp [Equiv.Perm.mul_apply, hτ]
        · simp [← mul_assoc]
    rw [heq]
    have hsum : ∑ r' : Fin 5, (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => σ 0 = r')).card = 120 := by
      rw [← Finset.card_biUnion]
      · have hun : Finset.univ.biUnion (fun r' : Fin 5 => Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => σ 0 = r')) = Finset.univ := by
          ext σ; simp
        rw [hun, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; rfl
      · intro a _ b _ hab
        change Disjoint _ _; rw [Finset.disjoint_left]
        intro σ ha hb
        simp only [Finset.mem_filter] at ha hb
        exact hab (ha.2.symm.trans hb.2)
    have hall : ∀ r' : Fin 5, (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => σ 0 = r')).card =
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => σ 0 = 0)).card := by
      intro r'
      refine Finset.card_bij (fun σ _ => Equiv.swap 0 r' * σ) ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        simp [Equiv.Perm.mul_apply, hσ]
      · intro σ1 _ σ2 _ h12; exact mul_left_cancel h12
      · intro τ hτ
        refine ⟨Equiv.swap 0 r' * τ, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
          simp [Equiv.Perm.mul_apply, hτ]
        · simp [← mul_assoc]
    simp_rw [hall] at hsum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    omega
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin 5) => σ 0) (fun _ _ => Finset.mem_univ _)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hconst : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => σ 0 = r), F σ =
      ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => σ 0 = r), g r := by
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [hF σ, (Finset.mem_filter.mp hσ).2]
  rw [hconst, Finset.sum_const, hcard r, nsmul_eq_mul]; ring

 
theorem sum_perm5_dep2 (F : Equiv.Perm (Fin 5) → ℤ) (g : Fin 5 → Fin 5 → ℤ)
    (hF : ∀ σ : Equiv.Perm (Fin 5), F σ = g (σ 0) (σ 1)) :
    ∑ σ : Equiv.Perm (Fin 5), F σ =
      6 * ∑ r0 : Fin 5, ∑ r1 : Fin 5, if r0 ≠ r1 then g r0 r1 else 0 := by
  have hfib : ∀ r0 r1 : Fin 5, r0 ≠ r1 →
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => σ 0 = r0 ∧ σ 1 = r1)).card = 6 := by
    intro r0 r1 hne
    have hbij : ∀ a b : Fin 5, a ≠ b →
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => σ 0 = a ∧ σ 1 = b)).card =
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => σ 0 = 0 ∧ σ 1 = 1)).card := by
      intro a b hab
      
      let τ1 := Equiv.swap a (0 : Fin 5)
      let τ2 := Equiv.swap (τ1 b) (1 : Fin 5)
      let τ := τ2 * τ1
      have hτa : τ a = 0 := by
        have h1 : τ1 b ≠ 0 := by
          intro h0; exact hab (τ1.injective (by rw [h0]; simp [τ1]))
        simp [τ, Equiv.Perm.mul_apply, τ1, τ2, Equiv.swap_apply_of_ne_of_ne h1.symm (by decide : (0 : Fin 5) ≠ 1)]
      have hτb : τ b = 1 := by simp [τ, Equiv.Perm.mul_apply, τ2]
      refine Finset.card_bij (fun σ _ => τ * σ) ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        simp [Equiv.Perm.mul_apply, hσ.1, hσ.2, hτa, hτb]
      · intro σ1 _ σ2 _ h12; exact mul_left_cancel h12
      · intro ρ hρ
        refine ⟨τ⁻¹ * ρ, ?_, by simp [← mul_assoc]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
        constructor
        · rw [Equiv.Perm.mul_apply, hρ.1]; exact τ.symm_apply_eq.mpr hτa.symm
        · rw [Equiv.Perm.mul_apply, hρ.2]; exact τ.symm_apply_eq.mpr hτb.symm
    have hsum : ∑ p : Fin 5 × Fin 5,
        (if p.1 ≠ p.2 then (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => σ 0 = p.1 ∧ σ 1 = p.2)).card else 0) = 120 := by
      have hpart : ∑ p : Fin 5 × Fin 5,
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => σ 0 = p.1 ∧ σ 1 = p.2)).card = 120 := by
        rw [← Finset.card_biUnion]
        · have hun : Finset.univ.biUnion (fun p : Fin 5 × Fin 5 =>
              Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => σ 0 = p.1 ∧ σ 1 = p.2)) = Finset.univ := by
            ext σ; simp
          rw [hun, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; rfl
        · intro p1 _ p2 _ hp12
          change Disjoint _ _; rw [Finset.disjoint_left]; intro σ h1 h2
          simp only [Finset.mem_filter] at h1 h2
          exact hp12 (Prod.ext (h1.2.1.symm.trans h2.2.1) (h1.2.2.symm.trans h2.2.2))
      rw [← hpart]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs with hne'
      · rfl
      · push Not at hne'
        symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro σ _ h; exact (by decide : (0 : Fin 5) ≠ 1) (σ.injective (h.1.trans (hne'.trans h.2.symm)))
    have hsum2 : ∑ p : Fin 5 × Fin 5,
        (if p.1 ≠ p.2 then (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => σ 0 = 0 ∧ σ 1 = 1)).card else 0) = 120 := by
      rw [← hsum]; refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs with hne'
      · exact (hbij p.1 p.2 hne').symm
      · rfl
    have hcnt : (Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.1 ≠ p.2)).card = 20 := by decide
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hcnt, smul_eq_mul] at hsum2
    rw [hbij r0 r1 hne]; omega
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin 5) => (σ 0, σ 1)) (fun _ _ => Finset.mem_univ _)]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r0 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r1 _ => ?_
  by_cases hne : r0 ≠ r1
  · rw [ite_eq_left hne]
    have hconst : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => (σ 0, σ 1) = (r0, r1)), F σ =
        ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => σ 0 = r0 ∧ σ 1 = r1), g r0 r1 := by
      refine Finset.sum_congr ?_ fun σ hσ => ?_
      · ext σ; simp [Prod.ext_iff]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        rw [hF σ, hσ.1, hσ.2]
    rw [hconst, Finset.sum_const, hfib r0 r1 hne, nsmul_eq_mul]; ring
  · rw [ite_eq_right hne, mul_zero]
    push Not at hne; subst hne
    refine Finset.sum_eq_zero fun σ hσ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hσ
    exact absurd (σ.injective (hσ.1.trans hσ.2.symm)) (by decide)

 
theorem sum_perm5_dep3 (F : Equiv.Perm (Fin 5) → ℤ) (g : Fin 5 → Fin 5 → Fin 5 → ℤ)
    (hF : ∀ σ : Equiv.Perm (Fin 5), F σ = g (σ 0) (σ 1) (σ 2)) :
    ∑ σ : Equiv.Perm (Fin 5), F σ =
      2 * ∑ r0 : Fin 5, ∑ r1 : Fin 5, ∑ r2 : Fin 5,
        if r0 ≠ r1 ∧ r0 ≠ r2 ∧ r1 ≠ r2 then g r0 r1 r2 else 0 := by
  have hfib : ∀ r0 r1 r2 : Fin 5, r0 ≠ r1 → r0 ≠ r2 → r1 ≠ r2 →
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => σ 0 = r0 ∧ σ 1 = r1 ∧ σ 2 = r2)).card = 2 := by
    intro r0 r1 r2 h01 h02 h12
    
    
    have hbij : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => σ 0 = a ∧ σ 1 = b ∧ σ 2 = c)).card =
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2)).card := by
      intro a b c hab hac hbc
      let τ1 := Equiv.swap a (0 : Fin 5)
      let τ2 := Equiv.swap (τ1 b) (1 : Fin 5)
      let τ3 := Equiv.swap (τ2 (τ1 c)) (2 : Fin 5)
      let τ := τ3 * (τ2 * τ1)
      have h1b : τ1 b ≠ 0 := fun h0 => hab (τ1.injective (by rw [h0]; simp [τ1]))
      have h1c : τ1 c ≠ 0 := fun h0 => hac (τ1.injective (by rw [h0]; simp [τ1]))
      have h2a : τ2 (τ1 a) = 0 := by
        simp [τ1, τ2, Equiv.swap_apply_of_ne_of_ne h1b.symm (by decide : (0 : Fin 5) ≠ 1)]
      have h2b : τ2 (τ1 b) = 1 := by simp [τ2]
      have h2c0 : τ2 (τ1 c) ≠ 0 := fun h0 => hac (τ1.injective (τ2.injective (by rw [h0, h2a])))
      have h2c1 : τ2 (τ1 c) ≠ 1 := fun h1 => hbc (τ1.injective (τ2.injective (by rw [h1, h2b])))
      have hτa : τ a = 0 := by
        simp only [τ, Equiv.Perm.mul_apply, h2a]
        exact Equiv.swap_apply_of_ne_of_ne h2c0.symm (by decide : (0 : Fin 5) ≠ 2)
      have hτb : τ b = 1 := by
        simp only [τ, Equiv.Perm.mul_apply, h2b]
        exact Equiv.swap_apply_of_ne_of_ne h2c1.symm (by decide : (1 : Fin 5) ≠ 2)
      have hτc : τ c = 2 := by simp [τ, Equiv.Perm.mul_apply, τ3]
      refine Finset.card_bij (fun σ _ => τ * σ) ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        simp [Equiv.Perm.mul_apply, hσ.1, hσ.2.1, hσ.2.2, hτa, hτb, hτc]
      · intro σ1 _ σ2 _ h12'; exact mul_left_cancel h12'
      · intro ρ hρ
        refine ⟨τ⁻¹ * ρ, ?_, by simp [← mul_assoc]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
        refine ⟨?_, ?_, ?_⟩
        · rw [Equiv.Perm.mul_apply, hρ.1]; exact τ.symm_apply_eq.mpr hτa.symm
        · rw [Equiv.Perm.mul_apply, hρ.2.1]; exact τ.symm_apply_eq.mpr hτb.symm
        · rw [Equiv.Perm.mul_apply, hρ.2.2]; exact τ.symm_apply_eq.mpr hτc.symm
    have hsum : ∑ p : Fin 5 × Fin 5 × Fin 5,
        (if p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 then
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => σ 0 = p.1 ∧ σ 1 = p.2.1 ∧ σ 2 = p.2.2)).card else 0) = 120 := by
      have hpart : ∑ p : Fin 5 × Fin 5 × Fin 5,
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => σ 0 = p.1 ∧ σ 1 = p.2.1 ∧ σ 2 = p.2.2)).card = 120 := by
        rw [← Finset.card_biUnion]
        · have hun : Finset.univ.biUnion (fun p : Fin 5 × Fin 5 × Fin 5 =>
              Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => σ 0 = p.1 ∧ σ 1 = p.2.1 ∧ σ 2 = p.2.2)) = Finset.univ := by
            ext σ; simp
          rw [hun, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; rfl
        · intro p1 _ p2 _ hp12
          change Disjoint _ _; rw [Finset.disjoint_left]; intro σ h1 h2
          simp only [Finset.mem_filter] at h1 h2
          exact hp12 (Prod.ext (h1.2.1.symm.trans h2.2.1)
            (Prod.ext (h1.2.2.1.symm.trans h2.2.2.1) (h1.2.2.2.symm.trans h2.2.2.2)))
      rw [← hpart]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs with hne'
      · rfl
      · symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro σ _ h
        apply hne'
        refine ⟨fun heq => (by decide : (0 : Fin 5) ≠ 1) (σ.injective (h.1.trans (heq.trans h.2.1.symm))),
                fun heq => (by decide : (0 : Fin 5) ≠ 2) (σ.injective (h.1.trans (heq.trans h.2.2.symm))),
                fun heq => (by decide : (1 : Fin 5) ≠ 2) (σ.injective (h.2.1.trans (heq.trans h.2.2.symm)))⟩
    have hsum2 : ∑ p : Fin 5 × Fin 5 × Fin 5,
        (if p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 then
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2)).card else 0) = 120 := by
      rw [← hsum]; refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs with hne'
      · exact (hbij p.1 p.2.1 p.2.2 hne'.1 hne'.2.1 hne'.2.2).symm
      · rfl
    have hcnt : (Finset.univ.filter (fun p : Fin 5 × Fin 5 × Fin 5 => p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2)).card = 60 := by decide
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hcnt, smul_eq_mul] at hsum2
    rw [hbij r0 r1 r2 h01 h02 h12]; omega
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin 5) => (σ 0, σ 1, σ 2)) (fun _ _ => Finset.mem_univ _)]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r0 _ => ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r1 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r2 _ => ?_
  by_cases hne : r0 ≠ r1 ∧ r0 ≠ r2 ∧ r1 ≠ r2
  · rw [ite_eq_left hne]
    have hconst : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => (σ 0, σ 1, σ 2) = (r0, r1, r2)), F σ =
        ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) => σ 0 = r0 ∧ σ 1 = r1 ∧ σ 2 = r2), g r0 r1 r2 := by
      refine Finset.sum_congr ?_ fun σ hσ => ?_
      · ext σ; simp [Prod.ext_iff]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        rw [hF σ, hσ.1, hσ.2.1, hσ.2.2]
    rw [hconst, Finset.sum_const, hfib r0 r1 r2 hne.1 hne.2.1 hne.2.2, nsmul_eq_mul]; ring
  · rw [ite_eq_right hne, mul_zero]
    refine Finset.sum_eq_zero fun σ hσ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hσ
    exfalso; apply hne
    exact ⟨fun heq => (by decide : (0 : Fin 5) ≠ 1) (σ.injective (hσ.1.trans (heq.trans hσ.2.1.symm))),
           fun heq => (by decide : (0 : Fin 5) ≠ 2) (σ.injective (hσ.1.trans (heq.trans hσ.2.2.symm))),
           fun heq => (by decide : (1 : Fin 5) ≠ 2) (σ.injective (hσ.2.1.trans (heq.trans hσ.2.2.symm)))⟩

end Perm5Lemmas

section Perm6Deletion


 
noncomputable def extPerm6 (ex : Fin 6) (v : Fin 5 → Fin 6) (hv_inj : Function.Injective v)
    (hv_ne : ∀ i : Fin 5, v i ≠ ex) (σ : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin 6) :=
  permOfInj (fun j : Fin 6 => if h : j.val < 5 then v (σ ⟨j.val, h⟩) else ex) (by
    intro a b hab
    by_cases ha : a.val < 5 <;> by_cases hb : b.val < 5
    · simp only [ha, hb, ↓reduceDIte] at hab
      have hσ := σ.injective (hv_inj hab)
      exact Fin.ext (by simpa using congrArg Fin.val hσ)
    · simp only [ha, hb, ↓reduceDIte] at hab
      exact absurd hab (hv_ne _)
    · simp only [ha, hb, ↓reduceDIte] at hab
      exact absurd hab.symm (hv_ne _)
    · exact Fin.ext (by omega))

@[simp] theorem extPerm6_castSucc (ex : Fin 6) (v : Fin 5 → Fin 6)
    (hv_inj : Function.Injective v) (hv_ne : ∀ i : Fin 5, v i ≠ ex)
    (σ : Equiv.Perm (Fin 5)) (i : Fin 5) :
    extPerm6 ex v hv_inj hv_ne σ i.castSucc = v (σ i) := by
  change (if h : i.val < 5 then v (σ ⟨i.val,h⟩) else ex) = v (σ i); simp [i.isLt]

@[simp] theorem extPerm6_last (ex : Fin 6) (v : Fin 5 → Fin 6)
    (hv_inj : Function.Injective v) (hv_ne : ∀ i : Fin 5, v i ≠ ex)
    (σ : Equiv.Perm (Fin 5)) :
    extPerm6 ex v hv_inj hv_ne σ 5 = ex := by
  change (if h : (5:Fin 6).val < 5 then v (σ ⟨(5:Fin 6).val,h⟩) else ex) = ex; norm_num

 
theorem sum_perm6_by_del (v : Fin 6 → Fin 5 → Fin 6)
    (hv_inj : ∀ ex, Function.Injective (v ex))
    (hv_ne : ∀ ex i, v ex i ≠ ex)
    (F : Equiv.Perm (Fin 6) → ℤ) :
    ∑ π : Equiv.Perm (Fin 6), F π =
      ∑ ex : Fin 6, ∑ σ : Equiv.Perm (Fin 5), F (extPerm6 ex (v ex) (hv_inj ex) (hv_ne ex) σ) := by
  refine sum_partition (fun ex σ => extPerm6 ex (v ex) (hv_inj ex) (hv_ne ex) σ) ?_ ?_ F
  · intro ⟨ex1, σ1⟩ ⟨ex2, σ2⟩ heq
    have hex : ex1 = ex2 := by
      have h5 := congrArg (fun π : Equiv.Perm (Fin 6) => π 5) heq
      simpa using h5
    subst hex
    have hσ : σ1 = σ2 := by
      ext i
      have hi := congrArg (fun π : Equiv.Perm (Fin 6) => π i.castSucc) heq
      simp only [extPerm6_castSucc] at hi
      exact congrArg Fin.val (hv_inj ex1 hi)
    exact Prod.ext rfl hσ
  · simp [Fintype.card_perm, Fintype.card_fin]; decide

end Perm6Deletion

end HknPort.CH96a
