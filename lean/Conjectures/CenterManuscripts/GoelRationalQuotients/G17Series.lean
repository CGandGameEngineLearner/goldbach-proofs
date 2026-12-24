import Conjectures.CenterManuscripts.GoelRationalQuotients.G16Arithmetic

/-
SPDX-License-Identifier: Apache-2.0
Original proof using the effective subspace theorem in lsernau/abc-lean
at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Copyright 2026 Anthropic, PBC
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Proof of the subspace theorem by Alpöge et al. with Claude, rewritten by
Luke Sernau with Claude. See the root file for the full Apache 2.0 license,
attribution and notices.
-/

open NumberField Finset
namespace SparseRat
def Represents {ι : Type} [Fintype ι] (B : ℕ) (f : ℕ → ℚ) (a b : ι → ℚ) : Prop :=
  Fintype.card ι ≤ B ∧ (∀ i, Box B (a i)) ∧ (∀ i, Box B (b i)) ∧
    (∀ i, 0 < b i) ∧ (∀ n, f n = ∑ i, a i * b i ^ n)

def Series (B : ℕ) (f : ℕ → ℚ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a b : ι → ℚ), Represents B f a b

variable {A B C : ℕ} {f g : ℕ → ℚ} {x y : ℚ}

theorem Series.mono (hf : Series A f) (h : A ≤ B) : Series B f := by
  obtain ⟨ι,_,a,b,r,ha,hb,hp,hf⟩ := hf
  exact ⟨ι,_,a,b,r.trans h,fun i ↦ (ha i).mono h,fun i ↦ (hb i).mono h,hp,hf⟩

theorem Series.congr (hf : Series A f) (he : ∀ n, f n = g n) : Series A g :=
  (funext he : f = g) ▸ hf

theorem series_monomial (hx : Box A x) (hy : Box A y) (hp : 0 < y) :
    Series A (fun n ↦ x * y^n) :=
  ⟨Unit, inferInstance, fun _ ↦ x, fun _ ↦ y, by simpa using (show 1 ≤ A from hx.pos), fun _ ↦ hx,
    fun _ ↦ hy, fun _ ↦ hp, by simp⟩

theorem series_const (hx : Box A x) : Series A (fun _ ↦ x) :=
  (series_monomial hx (box_one hx.pos) zero_lt_one).congr (by simp)

theorem Series.neg (hf : Series A f) : Series A (fun n ↦ -f n) := by
  obtain ⟨ι,_,a,b,r,ha,hb,hp,hf⟩ := hf
  refine ⟨ι,_,fun i ↦ -a i,b,r,fun i ↦ (ha i).neg,hb,hp,?_⟩
  simp [neg_mul,hf,Finset.sum_neg_distrib]

theorem Series.add (hf : Series A f) (hg : Series B g) :
    Series (A+B) (fun n ↦ f n + g n) := by
  obtain ⟨ι,_,a,b,r,ha,hb,hp,hf⟩ := hf
  obtain ⟨κ,_,u,v,q,hu,hv,hw,hg⟩ := hg
  refine ⟨ι ⊕ κ, inferInstance,Sum.elim a u,Sum.elim b v,?_,?_,?_,?_,?_⟩
  · simpa using Nat.add_le_add r q
  · exact Sum.rec (fun i ↦ (ha i).mono (Nat.le_add_right _ _))
      (fun j ↦ (hu j).mono (Nat.le_add_left _ _))
  · exact Sum.rec (fun i ↦ (hb i).mono (Nat.le_add_right _ _))
      (fun j ↦ (hv j).mono (Nat.le_add_left _ _))
  · exact Sum.rec hp hw
  · simp [Fintype.sum_sum_type,hf,hg]

theorem Series.sub (hf : Series A f) (hg : Series B g) :
    Series (A+B) (fun n ↦ f n - g n) := (hf.add hg.neg).congr (fun _ ↦ (sub_eq_add_neg ..).symm)

def productCost (A B : ℕ) := A * B + 3^(A+B)
theorem Series.mul (hf : Series A f) (hg : Series B g) :
    Series (productCost A B) (fun n ↦ f n * g n) := by
  obtain ⟨ι,_,a,b,r,ha,hb,hp,hf⟩ := hf
  obtain ⟨κ,_,u,v,q,hu,hv,hw,hg⟩ := hg
  refine ⟨ι × κ, inferInstance,fun p ↦ a p.1 * u p.2,fun p ↦ b p.1 * v p.2,
    ?_,fun p ↦ ((ha p.1).mul (hu p.2)).mono (Nat.le_add_left _ _),
    fun p ↦ ((hb p.1).mul (hv p.2)).mono (Nat.le_add_left _ _),
    fun p ↦ mul_pos (hp _) (hw _),?_⟩
  · rw [Fintype.card_prod]
    exact (Nat.mul_le_mul r q).trans (Nat.le_add_right ..)
  · intro n
    simp only [hf,hg,Fintype.sum_prod_type]
    rw [sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [mul_pow]
    ring

def valCost (B : ℕ) := B * (2*B+2)

theorem Series.height (hf : Series B f) {n : ℕ} (hn : 1 ≤ n) :
    absLogHeight₁ (f n) ≤ n * (valCost B : ℝ) := by
  obtain ⟨ι,_,a,b,r,ha,hb,_,he⟩ := hf
  rw [he]
  refine (height_sum univ _ (fun i _ ↦ absHeight_monomial (ha i) (hb i) n)).trans ?_
  rw [card_univ,valCost]
  push_cast
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  calc
    _ ≤ (B:ℝ) * ((B:ℝ) + n * B + 2) := by gcongr
    _ ≤ _ := by
      have h1 := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) B)
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) B)
      linarith only [h1,h2]
end SparseRat
