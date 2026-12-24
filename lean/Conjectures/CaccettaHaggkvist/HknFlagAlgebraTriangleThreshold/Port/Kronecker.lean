import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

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


 
theorem base_eval_eq_zero_of_abs_lt {B : ℕ} {N : ℕ} (a : Fin N → ℤ)
    (hbound : ∀ t : Fin N, -(B : ℤ) < a t ∧ a t < (B : ℤ))
    (hsum : ∑ t : Fin N, a t * (B : ℤ) ^ t.val = 0) :
    ∀ t : Fin N, a t = 0 := by
  induction N with
  | zero => intro t; exact Fin.elim0 t
  | succ N ih =>
    have hsplit : ∑ t : Fin (N + 1), a t * (B : ℤ) ^ t.val =
        a 0 + (B : ℤ) * ∑ t : Fin N, a t.succ * (B : ℤ) ^ t.val := by
      rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Fin.val_succ, pow_succ]
      ring
    rw [hsplit] at hsum
    have hdvd : (B : ℤ) ∣ a 0 := by
      refine ⟨-(∑ t : Fin N, a t.succ * (B : ℤ) ^ t.val), ?_⟩
      linarith
    have ha0 : a 0 = 0 := by
      rcases hdvd with ⟨q, hq⟩
      have hb0 := hbound 0
      rw [hq] at hb0
      have hBpos : (0 : ℤ) < (B : ℤ) := by linarith
      have hq0 : q = 0 := by nlinarith
      rw [hq, hq0, mul_zero]
    have hBne : (B : ℤ) ≠ 0 := by
      have hb0 := hbound 0; linarith
    have hrest : ∑ t : Fin N, a t.succ * (B : ℤ) ^ t.val = 0 := by
      have : (B : ℤ) * ∑ t : Fin N, a t.succ * (B : ℤ) ^ t.val = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hBne
    have hsucc := ih (fun t => a t.succ) (fun t => hbound t.succ) hrest
    intro t
    cases t using Fin.cases with
    | zero => exact ha0
    | succ s => exact hsucc s



 
theorem kronecker_block_eq {m w r B : ℕ}
    (Vp Vm : Fin m → Fin r → ℕ)
    (Cp Cm : Fin w → Fin r → ℕ)
    (Qp Qm : Fin m → Fin w → ℕ)
    (hbound : ∀ (i : Fin m) (j : Fin w),
      (Qp i j : ℤ) + (Qm i j : ℤ) +
        ∑ k : Fin r, ((Vp i k : ℤ) + (Vm i k : ℤ)) * ((Cp j k : ℤ) + (Cm j k : ℤ)) < (B : ℤ))
    (hkron :
      (∑ j : Fin w, ∑ i : Fin m, Qp i j * B ^ (i.val + m * j.val)) +
      (∑ k : Fin r,
        ((∑ i : Fin m, Vp i k * B ^ i.val) * (∑ j : Fin w, Cm j k * B ^ (m * j.val)) +
         (∑ i : Fin m, Vm i k * B ^ i.val) * (∑ j : Fin w, Cp j k * B ^ (m * j.val)))) =
      (∑ j : Fin w, ∑ i : Fin m, Qm i j * B ^ (i.val + m * j.val)) +
      (∑ k : Fin r,
        ((∑ i : Fin m, Vp i k * B ^ i.val) * (∑ j : Fin w, Cp j k * B ^ (m * j.val)) +
         (∑ i : Fin m, Vm i k * B ^ i.val) * (∑ j : Fin w, Cm j k * B ^ (m * j.val))))) :
    ∀ (i : Fin m) (j : Fin w),
      (Qp i j : ℤ) - (Qm i j : ℤ) =
        ∑ k : Fin r, ((Vp i k : ℤ) - (Vm i k : ℤ)) * ((Cp j k : ℤ) - (Cm j k : ℤ)) := by
  have hZ :
      (∑ j : Fin w, ∑ i : Fin m, ((Qp i j : ℤ) - (Qm i j : ℤ)) * (B : ℤ) ^ (i.val + m * j.val)) =
      ∑ j : Fin w, ∑ i : Fin m,
        (∑ k : Fin r, ((Vp i k : ℤ) - (Vm i k : ℤ)) * ((Cp j k : ℤ) - (Cm j k : ℤ))) *
          (B : ℤ) ^ (i.val + m * j.val) := by
    have hkZ :
        ((∑ j : Fin w, ∑ i : Fin m, Qp i j * B ^ (i.val + m * j.val) : ℕ) : ℤ) +
        ((∑ k : Fin r,
          ((∑ i : Fin m, Vp i k * B ^ i.val) * (∑ j : Fin w, Cm j k * B ^ (m * j.val)) +
           (∑ i : Fin m, Vm i k * B ^ i.val) * (∑ j : Fin w, Cp j k * B ^ (m * j.val))) : ℕ) : ℤ) =
        ((∑ j : Fin w, ∑ i : Fin m, Qm i j * B ^ (i.val + m * j.val) : ℕ) : ℤ) +
        ((∑ k : Fin r,
          ((∑ i : Fin m, Vp i k * B ^ i.val) * (∑ j : Fin w, Cp j k * B ^ (m * j.val)) +
           (∑ i : Fin m, Vm i k * B ^ i.val) * (∑ j : Fin w, Cm j k * B ^ (m * j.val))) : ℕ) : ℤ) := by
      exact_mod_cast hkron
    have hrhs :
        ∑ j : Fin w, ∑ i : Fin m,
          (∑ k : Fin r, ((Vp i k : ℤ) - (Vm i k : ℤ)) * ((Cp j k : ℤ) - (Cm j k : ℤ))) *
            (B : ℤ) ^ (i.val + m * j.val) =
        ∑ k : Fin r,
          (((∑ i : Fin m, (Vp i k : ℤ) * (B : ℤ) ^ i.val) * (∑ j : Fin w, (Cp j k : ℤ) * (B : ℤ) ^ (m * j.val)) +
            (∑ i : Fin m, (Vm i k : ℤ) * (B : ℤ) ^ i.val) * (∑ j : Fin w, (Cm j k : ℤ) * (B : ℤ) ^ (m * j.val))) -
           ((∑ i : Fin m, (Vp i k : ℤ) * (B : ℤ) ^ i.val) * (∑ j : Fin w, (Cm j k : ℤ) * (B : ℤ) ^ (m * j.val)) +
            (∑ i : Fin m, (Vm i k : ℤ) * (B : ℤ) ^ i.val) * (∑ j : Fin w, (Cp j k : ℤ) * (B : ℤ) ^ (m * j.val)))) := by
      have hexp : ∀ k : Fin r,
          ((∑ i : Fin m, (Vp i k : ℤ) * (B : ℤ) ^ i.val) * (∑ j : Fin w, (Cp j k : ℤ) * (B : ℤ) ^ (m * j.val)) +
           (∑ i : Fin m, (Vm i k : ℤ) * (B : ℤ) ^ i.val) * (∑ j : Fin w, (Cm j k : ℤ) * (B : ℤ) ^ (m * j.val))) -
          ((∑ i : Fin m, (Vp i k : ℤ) * (B : ℤ) ^ i.val) * (∑ j : Fin w, (Cm j k : ℤ) * (B : ℤ) ^ (m * j.val)) +
           (∑ i : Fin m, (Vm i k : ℤ) * (B : ℤ) ^ i.val) * (∑ j : Fin w, (Cp j k : ℤ) * (B : ℤ) ^ (m * j.val))) =
          (∑ i : Fin m, ((Vp i k : ℤ) - (Vm i k : ℤ)) * (B : ℤ) ^ i.val) *
          (∑ j : Fin w, ((Cp j k : ℤ) - (Cm j k : ℤ)) * (B : ℤ) ^ (m * j.val)) := by
        intro k
        simp only [sub_mul, Finset.sum_sub_distrib]
        ring
      simp_rw [hexp, Finset.sum_mul, Finset.mul_sum]
      symm
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_add]
      ring
    rw [hrhs]
    push_cast at hkZ
    simp only [sub_mul, Finset.sum_sub_distrib] at hkZ ⊢
    linarith
  let err : Fin m → Fin w → ℤ := fun i j =>
    ((Qp i j : ℤ) - (Qm i j : ℤ)) -
      ∑ k : Fin r, ((Vp i k : ℤ) - (Vm i k : ℤ)) * ((Cp j k : ℤ) - (Cm j k : ℤ))
  by_cases hm0 : m = 0
  · subst hm0; intro i; exact Fin.elim0 i
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hdiv_lt : ∀ t : Fin (m * w), t.val / m < w := fun t =>
    Nat.div_lt_of_lt_mul t.isLt
  let a : Fin (m * w) → ℤ := fun t =>
    err ⟨t.val % m, Nat.mod_lt t.val hm_pos⟩ ⟨t.val / m, hdiv_lt t⟩
  have hsum_a : ∑ t : Fin (m * w), a t * (B : ℤ) ^ t.val = 0 := by
    have hbij : ∑ t : Fin (m * w), a t * (B : ℤ) ^ t.val =
        ∑ j : Fin w, ∑ i : Fin m, err i j * (B : ℤ) ^ (i.val + m * j.val) := by
      rw [← Fintype.sum_prod_type' (fun j i => err i j * (B : ℤ) ^ (i.val + m * j.val))]
      let e : Fin (m * w) ≃ Fin w × Fin m :=
        { toFun := fun t => (⟨t.val / m, hdiv_lt t⟩, ⟨t.val % m, Nat.mod_lt t.val hm_pos⟩)
          invFun := fun p => ⟨p.2.val + m * p.1.val, by
            have h1 := p.2.isLt; have h2 := p.1.isLt
            calc p.2.val + m * p.1.val < m + m * p.1.val := by omega
              _ = m * (p.1.val + 1) := by ring
              _ ≤ m * w := Nat.mul_le_mul_left m h2⟩
          left_inv := fun t => by
            apply Fin.ext; dsimp only
            have hmd := Nat.div_add_mod t.val m; omega
          right_inv := fun ⟨j, i⟩ => by
            apply Prod.ext
            · apply Fin.ext; dsimp only
              rw [Nat.add_mul_div_left _ _ hm_pos, Nat.div_eq_of_lt i.isLt, zero_add]
            · apply Fin.ext; dsimp only
              rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt] }
      refine Fintype.sum_equiv e _ _ fun t => by
        dsimp only [a]
        change err ⟨t.val % m, Nat.mod_lt t.val hm_pos⟩ ⟨t.val / m, hdiv_lt t⟩ * (B : ℤ) ^ t.val =
          err ⟨t.val % m, Nat.mod_lt t.val hm_pos⟩ ⟨t.val / m, hdiv_lt t⟩ * (B : ℤ) ^ (t.val % m + m * (t.val / m))
        congr 2
        have hmd := Nat.div_add_mod t.val m; omega
    rw [hbij]
    have hsub : ∑ j : Fin w, ∑ i : Fin m, err i j * (B : ℤ) ^ (i.val + m * j.val) =
        (∑ j : Fin w, ∑ i : Fin m, ((Qp i j : ℤ) - (Qm i j : ℤ)) * (B : ℤ) ^ (i.val + m * j.val)) -
        (∑ j : Fin w, ∑ i : Fin m,
          (∑ k : Fin r, ((Vp i k : ℤ) - (Vm i k : ℤ)) * ((Cp j k : ℤ) - (Cm j k : ℤ))) *
            (B : ℤ) ^ (i.val + m * j.val)) := by
      simp only [err, sub_mul, Finset.sum_sub_distrib]
    rw [hsub, hZ, sub_self]
  have hba : ∀ t : Fin (m * w), -(B : ℤ) < a t ∧ a t < (B : ℤ) := by
    intro t
    set i : Fin m := ⟨t.val % m, Nat.mod_lt t.val hm_pos⟩
    set j : Fin w := ⟨t.val / m, hdiv_lt t⟩
    have hb := hbound i j
    have hsum_abs :
        -(∑ k : Fin r, ((Vp i k : ℤ) + (Vm i k : ℤ)) * ((Cp j k : ℤ) + (Cm j k : ℤ))) ≤
          ∑ k : Fin r, ((Vp i k : ℤ) - (Vm i k : ℤ)) * ((Cp j k : ℤ) - (Cm j k : ℤ)) ∧
        ∑ k : Fin r, ((Vp i k : ℤ) - (Vm i k : ℤ)) * ((Cp j k : ℤ) - (Cm j k : ℤ)) ≤
          ∑ k : Fin r, ((Vp i k : ℤ) + (Vm i k : ℤ)) * ((Cp j k : ℤ) + (Cm j k : ℤ)) := by
      constructor
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun k _ => ?_
        have h1 : (0 : ℤ) ≤ Vp i k := Nat.cast_nonneg _
        have h2 : (0 : ℤ) ≤ Vm i k := Nat.cast_nonneg _
        have h3 : (0 : ℤ) ≤ Cp j k := Nat.cast_nonneg _
        have h4 : (0 : ℤ) ≤ Cm j k := Nat.cast_nonneg _
        nlinarith
      · refine Finset.sum_le_sum fun k _ => ?_
        have h1 : (0 : ℤ) ≤ Vp i k := Nat.cast_nonneg _
        have h2 : (0 : ℤ) ≤ Vm i k := Nat.cast_nonneg _
        have h3 : (0 : ℤ) ≤ Cp j k := Nat.cast_nonneg _
        have h4 : (0 : ℤ) ≤ Cm j k := Nat.cast_nonneg _
        nlinarith
    have hqp : (0 : ℤ) ≤ Qp i j := Nat.cast_nonneg _
    have hqm : (0 : ℤ) ≤ Qm i j := Nat.cast_nonneg _
    change -(B : ℤ) < err i j ∧ err i j < (B : ℤ)
    dsimp only [err]
    constructor <;> linarith
  have hzero := base_eval_eq_zero_of_abs_lt a hba hsum_a
  intro i j
  let t : Fin (m * w) := ⟨i.val + m * j.val, by
    have h1 := i.isLt; have h2 := j.isLt
    calc i.val + m * j.val < m + m * j.val := by omega
      _ = m * (j.val + 1) := by ring
      _ ≤ m * w := Nat.mul_le_mul_left m h2⟩
  have ht := hzero t
  have hi_eq : (⟨t.val % m, Nat.mod_lt t.val hm_pos⟩ : Fin m) = i := by
    ext; dsimp only [t]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  have hj_eq : (⟨t.val / m, hdiv_lt t⟩ : Fin w) = j := by
    ext; dsimp only [t]; rw [Nat.add_mul_div_left _ _ hm_pos, Nat.div_eq_of_lt i.isLt, zero_add]
  have herr : err i j = 0 := by
    have := ht
    dsimp only [a] at this
    rw [hi_eq, hj_eq] at this
    exact this
  dsimp only [err] at herr
  linarith

end HknPort.CH96a
