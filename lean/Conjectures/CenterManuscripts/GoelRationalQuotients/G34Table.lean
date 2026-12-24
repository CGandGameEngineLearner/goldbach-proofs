import Conjectures.CenterManuscripts.GoelRationalQuotients.G33Parity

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
abbrev AP := ℕ × ℕ
noncomputable section
open Classical

def rowG (h d : ℕ) (i : ℕ) : AP :=
  (i, if i < h then 0 else d)

def tableG (h d : ℕ) (P : ℕ → Prop) (l : List ℕ) : List AP :=
  l.foldr (fun i xs ↦ if P i then rowG h d i :: xs else xs) []

def resultG (h d : ℕ) (P : ℕ → Prop) : List AP := tableG h d P (List.range (h + d))

theorem tableG_spec (p : AP) (h d : ℕ) (P : ℕ → Prop) (l : List ℕ) :
    p ∈ tableG h d P l ↔ ∃ i ∈ l, P i ∧ p = rowG h d i := by
  induction l with
  | nil => simp [tableG]
  | cons i l ih =>
    change p ∈ (if P i then rowG h d i :: tableG h d P l else tableG h d P l) ↔ _
    rw [List.exists_mem_cons_iff]
    by_cases h : P i <;> simp [h,ih]

theorem periodic_tableG (h d : ℕ) (P : ℕ → Prop) (hd : 0 < d)
    (step : ∀ n, h ≤ n → (P n ↔ P (n + d))) (m : ℕ) :
    (∃ p ∈ resultG h d P, ∃ k : ℕ, m = p.1 + p.2*k) ↔ P m := by
  constructor
  · rintro ⟨p,hp,k,rfl⟩
    obtain ⟨i,_,he,rfl⟩ := (tableG_spec p h d P (List.range (h+d))).mp hp
    simp only [rowG]
    by_cases hl : i < h
    · simpa [hl] using he
    rw [ite_eq_right hl]
    induction k with
    | zero => simpa using he
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact (step _ (by omega)).mp ih
  · induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro he
      by_cases hl : m < h + d
      · refine ⟨rowG h d m,(tableG_spec _ h d P _).mpr ⟨m,List.mem_range.mpr hl,he,rfl⟩,
          0,by simp [rowG]⟩
      have prev : P (m - d) :=
        (step _ (by omega)).mpr (by rwa [Nat.sub_add_cancel (by omega)])
      obtain ⟨p,hp,k,hk⟩ := ih _ (by omega) prev
      obtain ⟨i,_,_,rfl⟩ := (tableG_spec _ h d P (List.range (h+d))).mp hp
      have hi : h ≤ i := by
        by_contra! hv
        simp [rowG,hv] at hk
        omega
      refine ⟨_,hp,k+1,?_⟩
      simp only [rowG, ite_eq_right hi.not_gt,Nat.mul_succ] at hk ⊢
      omega

def result (x : Input) := resultG (horizon x) (stride x) (event x)
theorem periodic_table (x : Input)
    (step : ∀ n, horizon x ≤ n → (event x n ↔ event x (n + stride x))) (m : ℕ) :
    (∃ p ∈ result x, ∃ k : ℕ, m = p.1 + p.2*k) ↔ event x m :=
  periodic_tableG _ _ _ (stride_pos x) step m
end
end SparseRat
