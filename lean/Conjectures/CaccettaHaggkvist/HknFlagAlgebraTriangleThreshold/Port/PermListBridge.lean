import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.CertBridgeNonnegF5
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
open HknPort.CH96a.CertData

section NodupHelper

 
def checkNodupNat : List Nat → Bool
  | [] => true
  | x :: xs => xs.all (fun y => y != x) && checkNodupNat xs

theorem checkNodupNat_sound {l : List Nat} (h : checkNodupNat l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [checkNodupNat, Bool.and_eq_true] at h
    refine List.nodup_cons.mpr ⟨?_, ih h.2⟩
    intro hmem
    have hne := List.all_eq_true.mp h.1 x hmem
    simp at hne

theorem get_injective_of_map_nodup {α : Type*} (l : List α) (f : α → Nat)
    (h : checkNodupNat (l.map f) = true) :
    Function.Injective (fun i : Fin l.length => f (l.get i)) := by
  have hnd := checkNodupNat_sound h
  intro i j hij
  have hget : (l.map f).get ⟨i.val, by simp⟩ = (l.map f).get ⟨j.val, by simp⟩ := by
    simpa using hij
  have heq := (List.nodup_iff_injective_get.mp hnd) hget
  exact Fin.ext (by simpa using congrArg Fin.val heq)

def checkF5NodupAll : Nat → Bool
  | 0 => true
  | h5 + 1 =>
    checkNodupNat ((R8Tree.get3 [] F5BetaTree h5).map (fun (r0, r1, _) => r0 * 5 + r1)) &&
    checkNodupNat ((R8Tree.get3 [] F5T3Tree h5).map (fun (_, r0, r1, r2, _, _) => r0 * 25 + r1 * 5 + r2)) &&
    checkF5NodupAll h5

set_option maxRecDepth 4096 in
theorem f5_nodup_all_ok : checkF5NodupAll 317 = true := rfl

theorem f5_nodup_beta_t3 (h5 : Fin 317) :
    ((R8Tree.get3 [] F5BetaTree h5.val).map (fun (r0, r1, _) => r0 * 5 + r1)).Nodup ∧
    ((R8Tree.get3 [] F5T3Tree h5.val).map (fun (_, r0, r1, r2, _, _) => r0 * 25 + r1 * 5 + r2)).Nodup := by
  have hgo : ∀ n, checkF5NodupAll n = true → ∀ k, k < n →
      ((R8Tree.get3 [] F5BetaTree k).map (fun (r0, r1, _) => r0 * 5 + r1)).Nodup ∧
      ((R8Tree.get3 [] F5T3Tree k).map (fun (_, r0, r1, r2, _, _) => r0 * 25 + r1 * 5 + r2)).Nodup := by
    intro n
    induction n with
    | zero => intro _ k hk; omega
    | succ m ih =>
      intro hm k hk
      simp only [checkF5NodupAll, Bool.and_eq_true] at hm
      by_cases heq : k = m
      · subst heq; exact ⟨checkNodupNat_sound hm.1.1, checkNodupNat_sound hm.1.2⟩
      · exact ih hm.2 k (by omega)
  exact hgo 317 f5_nodup_all_ok h5.val h5.isLt

private theorem lookupF5Beta_mem_of_ne_zero {l : List (Nat × Nat × Nat)} {r0 r1 : Nat}
    (h : lookupF5Beta l r0 r1 ≠ 0) : ∃ yv, (r0, r1, yv) ∈ l := by
  induction l with
  | nil => simp [lookupF5Beta] at h
  | cons x xs ih =>
    rcases x with ⟨a, b, yv⟩
    unfold lookupF5Beta at h
    split at h
    · rename_i heq
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact ⟨yv, List.Mem.head _⟩
    · obtain ⟨yv', hm⟩ := ih h
      exact ⟨yv', List.Mem.tail _ hm⟩

private theorem lookupF5T3_mem_of_ne_zero {l : List (Nat × Nat × Nat × Nat × Nat × Bool)} {r0 r1 r2 : Nat}
    (h : (lookupF5T3 l r0 r1 r2).2.1 ≠ 0) : ∃ t yv ic, (t, r0, r1, r2, yv, ic) ∈ l := by
  induction l with
  | nil => simp [lookupF5T3] at h
  | cons x xs ih =>
    rcases x with ⟨t, a, b, c, yv, ic⟩
    unfold lookupF5T3 at h
    split at h
    · rename_i heq
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
      exact ⟨t, yv, ic, List.Mem.head _⟩
    · obtain ⟨t', yv', ic', hm⟩ := ih h
      exact ⟨t', yv', ic', List.Mem.tail _ hm⟩

theorem lookupF5Beta_eq_of_mem {l : List (Nat × Nat × Nat)}
    (hnd : (l.map (fun (r0, r1, _) => r0 * 5 + r1)).Nodup)
    (hlt : ∀ x ∈ l, x.1 < 5 ∧ x.2.1 < 5)
    {r0 r1 yv : Nat} (hmem : (r0, r1, yv) ∈ l) :
    lookupF5Beta l r0 r1 = yv := by
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
    rcases x with ⟨a, b, y⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    have ha := hlt (a, b, y) (List.Mem.head _)
    rcases List.mem_cons.mp hmem with hhead | htail
    · injection hhead with h1 h2; injection h2 with h2 h3
      subst h1; subst h2; subst h3
      unfold lookupF5Beta; simp
    · have hr := hlt (r0, r1, yv) (List.Mem.tail _ htail)
      have hne : ¬ (a = r0 ∧ b = r1) := by
        rintro ⟨rfl, rfl⟩
        exact hnd.1 (List.mem_map.mpr ⟨(a, b, yv), htail, rfl⟩)
      have hcond : (a == r0 && b == r1) = false := by
        cases hc : (a == r0 && b == r1)
        · rfl
        · simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact absurd hc hne
      unfold lookupF5Beta
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact ih hnd.2 (fun z hz => hlt z (List.Mem.tail _ hz)) htail

theorem lookupF5T3_eq_of_mem {l : List (Nat × Nat × Nat × Nat × Nat × Bool)}
    (hnd : (l.map (fun (_, r0, r1, r2, _, _) => r0 * 25 + r1 * 5 + r2)).Nodup)
    (hlt : ∀ x ∈ l, x.2.1 < 5 ∧ x.2.2.1 < 5 ∧ x.2.2.2.1 < 5)
    {t r0 r1 r2 yv : Nat} {ic : Bool} (hmem : (t, r0, r1, r2, yv, ic) ∈ l) :
    lookupF5T3 l r0 r1 r2 = (t, yv, ic) := by
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
    rcases x with ⟨t', a, b, c, y, ic'⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with hhead | htail
    · injection hhead with h1 h2; injection h2 with h2 h3; injection h3 with h3 h4
      injection h4 with h4 h5; injection h5 with h5 h6
      subst h1; subst h2; subst h3; subst h4; subst h5; subst h6
      unfold lookupF5T3; simp
    · have hne : ¬ (a = r0 ∧ b = r1 ∧ c = r2) := by
        rintro ⟨rfl, rfl, rfl⟩
        exact hnd.1 (List.mem_map.mpr ⟨(t, a, b, c, yv, ic), htail, rfl⟩)
      have hcond : (a == r0 && b == r1 && c == r2) = false := by
        cases hc : (a == r0 && b == r1 && c == r2)
        · rfl
        · simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hc; exact absurd hc hne
      unfold lookupF5T3
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact ih hnd.2 (fun z hz => hlt z (List.Mem.tail _ hz)) htail

end NodupHelper

section F5CanonUniq

private theorem checkCanon5Range_sound {lo n : Nat} (h : checkCanon5Range lo n = true) :
    ∀ h5, lo ≤ h5 → h5 < lo + n → canon5Code (getF5G h5) = R8Tree.get3 59049 F5CanonTree h5 := by
  induction n generalizing lo with
  | zero => intro h5 h1 h2; omega
  | succ k ih =>
    unfold checkCanon5Range at h
    simp only [checkCanon5Range.go, Bool.and_eq_true, beq_iff_eq] at h
    intro h5 h1 h2
    by_cases heq : h5 = lo
    · subst heq; exact h.1
    · exact ih h.2 h5 (by omega) (by omega)

private theorem checkCanon5DistinctPair_sound {lo n : Nat} (h : checkCanon5DistinctPair lo n = true) :
    ∀ i j, lo ≤ i → i < lo + n → j < i →
      R8Tree.get3 59049 F5CanonTree i ≠ R8Tree.get3 59049 F5CanonTree j := by
  induction n generalizing lo with
  | zero => intro i j h1 h2; omega
  | succ k ih =>
    unfold checkCanon5DistinctPair at h
    simp only [checkCanon5DistinctPair.goI, Bool.and_eq_true] at h
    intro i j h1 h2 hji
    by_cases heq : i = lo
    · subst heq
      have hgoJ : ∀ m, checkCanon5DistinctPair.goI.goJ (R8Tree.get3 59049 F5CanonTree i) m = true →
          ∀ j', j' < m → R8Tree.get3 59049 F5CanonTree i ≠ R8Tree.get3 59049 F5CanonTree j' := by
        intro m
        induction m with
        | zero => intro _ j' hj'; omega
        | succ m' ihm =>
          intro hm' j' hj'
          simp only [checkCanon5DistinctPair.goI.goJ, Bool.and_eq_true, bne_iff_ne] at hm'
          by_cases hjm : j' = m'
          · subst hjm; exact hm'.1
          · exact ihm hm'.2 j' (by omega)
      exact hgoJ i h.1 j hji
    · exact ih h.2 i j (by omega) (by omega) hji

theorem canon5_match_all (h5 : Fin 317) :
    canon5Code (getF5G h5.val) = R8Tree.get3 59049 F5CanonTree h5.val := by
  if h0 : h5.val < 39 then exact checkCanon5Range_sound canon5_match_0 h5.val (by omega) h0 else
  if h1 : h5.val < 79 then exact checkCanon5Range_sound canon5_match_1 h5.val (by omega) h1 else
  if h2 : h5.val < 118 then exact checkCanon5Range_sound canon5_match_2 h5.val (by omega) h2 else
  if h3 : h5.val < 158 then exact checkCanon5Range_sound canon5_match_3 h5.val (by omega) h3 else
  if h4 : h5.val < 198 then exact checkCanon5Range_sound canon5_match_4 h5.val (by omega) h4 else
  if h5' : h5.val < 237 then exact checkCanon5Range_sound canon5_match_5 h5.val (by omega) h5' else
  if h6 : h5.val < 277 then exact checkCanon5Range_sound canon5_match_6 h5.val (by omega) h6 else
  exact checkCanon5Range_sound canon5_match_7 h5.val (by omega) h5.isLt

theorem canon5_distinct_all {i j : Fin 317} (hij : i ≠ j) :
    R8Tree.get3 59049 F5CanonTree i.val ≠ R8Tree.get3 59049 F5CanonTree j.val := by
  have hlt_case : ∀ a b : Fin 317, b.val < a.val →
      R8Tree.get3 59049 F5CanonTree a.val ≠ R8Tree.get3 59049 F5CanonTree b.val := by
    intro a b hba
    if h0 : a.val < 39 then exact checkCanon5DistinctPair_sound canon5_distinct_0 a.val b.val (by omega) h0 hba else
    if h1 : a.val < 79 then exact checkCanon5DistinctPair_sound canon5_distinct_1 a.val b.val (by omega) h1 hba else
    if h2 : a.val < 118 then exact checkCanon5DistinctPair_sound canon5_distinct_2 a.val b.val (by omega) h2 hba else
    if h3 : a.val < 158 then exact checkCanon5DistinctPair_sound canon5_distinct_3 a.val b.val (by omega) h3 hba else
    if h4 : a.val < 198 then exact checkCanon5DistinctPair_sound canon5_distinct_4 a.val b.val (by omega) h4 hba else
    if h5' : a.val < 237 then exact checkCanon5DistinctPair_sound canon5_distinct_5 a.val b.val (by omega) h5' hba else
    if h6 : a.val < 277 then exact checkCanon5DistinctPair_sound canon5_distinct_6 a.val b.val (by omega) h6 hba else
    exact checkCanon5DistinctPair_sound canon5_distinct_7 a.val b.val (by omega) a.isLt hba
  rcases Nat.lt_trichotomy i.val j.val with h | h | h
  · exact (hlt_case j i h).symm
  · exact absurd (Fin.ext h) hij
  · exact hlt_case i j h

theorem pow2_6_sum_31_inj {a0 a1 a2 a3 a4 : Nat}
    (h0 : a0 < 5) (h1 : a1 < 5) (h2 : a2 < 5) (h3 : a3 < 5) (h4 : a4 < 5)
    (hsum : pow2_6 a0 + pow2_6 a1 + pow2_6 a2 + pow2_6 a3 + pow2_6 a4 = 31) :
    Function.Injective (fun i : Fin 5 => (⟨apply5 a0 a1 a2 a3 a4 i.val, by fin_cases i <;> simp [apply5] <;> omega⟩ : Fin 5)) := by
  intro i j hij
  have hv : apply5 a0 a1 a2 a3 a4 i.val = apply5 a0 a1 a2 a3 a4 j.val := congrArg Fin.val hij
  have hne_all : a0 ≠ a1 ∧ a0 ≠ a2 ∧ a0 ≠ a3 ∧ a0 ≠ a4 ∧
      a1 ≠ a2 ∧ a1 ≠ a3 ∧ a1 ≠ a4 ∧ a2 ≠ a3 ∧ a2 ≠ a4 ∧ a3 ≠ a4 := by
    have : ∀ x0 x1 x2 x3 x4 : Fin 5,
        pow2_6 x0.val + pow2_6 x1.val + pow2_6 x2.val + pow2_6 x3.val + pow2_6 x4.val = 31 →
        x0.val ≠ x1.val ∧ x0.val ≠ x2.val ∧ x0.val ≠ x3.val ∧ x0.val ≠ x4.val ∧
        x1.val ≠ x2.val ∧ x1.val ≠ x3.val ∧ x1.val ≠ x4.val ∧
        x2.val ≠ x3.val ∧ x2.val ≠ x4.val ∧ x3.val ≠ x4.val := by decide
    exact this ⟨a0, h0⟩ ⟨a1, h1⟩ ⟨a2, h2⟩ ⟨a3, h3⟩ ⟨a4, h4⟩ hsum
  fin_cases i <;> fin_cases j <;> simp [apply5] at hv ⊢ <;> tauto

theorem pow2_6_sum_63_bij {a0 a1 a2 a3 a4 ex : Nat}
    (h0 : a0 < 6) (h1 : a1 < 6) (h2 : a2 < 6) (h3 : a3 < 6) (h4 : a4 < 6) (hex : ex < 6)
    (hsum : pow2_6 a0 + pow2_6 a1 + pow2_6 a2 + pow2_6 a3 + pow2_6 a4 + pow2_6 ex = 63) :
    Function.Injective (fun i : Fin 5 => (⟨pick5 a0 a1 a2 a3 a4 i.val, by fin_cases i <;> simp [pick5] <;> omega⟩ : Fin 6)) ∧
    (∀ i : Fin 5, (⟨pick5 a0 a1 a2 a3 a4 i.val, by fin_cases i <;> simp [pick5] <;> omega⟩ : Fin 6) ≠ ⟨ex, hex⟩) := by
  have ⟨h1', h2'⟩ :
      (a0 ≠ a1 ∧ a0 ≠ a2 ∧ a0 ≠ a3 ∧ a0 ≠ a4 ∧
       a1 ≠ a2 ∧ a1 ≠ a3 ∧ a1 ≠ a4 ∧ a2 ≠ a3 ∧ a2 ≠ a4 ∧ a3 ≠ a4) ∧
      (a0 ≠ ex ∧ a1 ≠ ex ∧ a2 ≠ ex ∧ a3 ≠ ex ∧ a4 ≠ ex) := by
    have hcnt : ∀ c0 c1 c2 c3 c4 c5 : Nat,
        c0 + c1 + c2 + c3 + c4 + c5 = 6 →
        c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5 = 63 →
        c0 = 1 ∧ c1 = 1 ∧ c2 = 1 ∧ c3 = 1 ∧ c4 = 1 ∧ c5 = 1 := by
      intro c0 c1 c2 c3 c4 c5 htot hwt
      obtain ⟨q0, e0⟩ : ∃ q0 : Nat, c0 = 1 + 2 * q0 := ⟨(c0 - 1) / 2, by omega⟩
      obtain ⟨q1, e1⟩ : ∃ q1 : Nat, q0 + c1 = 1 + 2 * q1 := ⟨(q0 + c1 - 1) / 2, by omega⟩
      obtain ⟨q2, e2⟩ : ∃ q2 : Nat, q1 + c2 = 1 + 2 * q2 := ⟨(q1 + c2 - 1) / 2, by omega⟩
      obtain ⟨q3, e3⟩ : ∃ q3 : Nat, q2 + c3 = 1 + 2 * q3 := ⟨(q2 + c3 - 1) / 2, by omega⟩
      obtain ⟨q4, e4⟩ : ∃ q4 : Nat, q3 + c4 = 1 + 2 * q4 := ⟨(q3 + c4 - 1) / 2, by omega⟩
      omega
    let ind (k x : Nat) : Nat := if x = k then 1 else 0
    have hpow : ∀ x < 6, pow2_6 x = ind 0 x + 2 * ind 1 x + 4 * ind 2 x + 8 * ind 3 x + 16 * ind 4 x + 32 * ind 5 x := by
      intro x hx; have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hsum1 : ∀ x < 6, ind 0 x + ind 1 x + ind 2 x + ind 3 x + ind 4 x + ind 5 x = 1 := by
      intro x hx; have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    let c (k : Nat) : Nat := ind k a0 + ind k a1 + ind k a2 + ind k a3 + ind k a4 + ind k ex
    have hring_tot : ∀ (f : Nat → Nat → Nat) (x0 x1 x2 x3 x4 x5 : Nat),
        (f 0 x0 + f 0 x1 + f 0 x2 + f 0 x3 + f 0 x4 + f 0 x5) +
        (f 1 x0 + f 1 x1 + f 1 x2 + f 1 x3 + f 1 x4 + f 1 x5) +
        (f 2 x0 + f 2 x1 + f 2 x2 + f 2 x3 + f 2 x4 + f 2 x5) +
        (f 3 x0 + f 3 x1 + f 3 x2 + f 3 x3 + f 3 x4 + f 3 x5) +
        (f 4 x0 + f 4 x1 + f 4 x2 + f 4 x3 + f 4 x4 + f 4 x5) +
        (f 5 x0 + f 5 x1 + f 5 x2 + f 5 x3 + f 5 x4 + f 5 x5) =
        (f 0 x0 + f 1 x0 + f 2 x0 + f 3 x0 + f 4 x0 + f 5 x0) +
        (f 0 x1 + f 1 x1 + f 2 x1 + f 3 x1 + f 4 x1 + f 5 x1) +
        (f 0 x2 + f 1 x2 + f 2 x2 + f 3 x2 + f 4 x2 + f 5 x2) +
        (f 0 x3 + f 1 x3 + f 2 x3 + f 3 x3 + f 4 x3 + f 5 x3) +
        (f 0 x4 + f 1 x4 + f 2 x4 + f 3 x4 + f 4 x4 + f 5 x4) +
        (f 0 x5 + f 1 x5 + f 2 x5 + f 3 x5 + f 4 x5 + f 5 x5) := fun _ _ _ _ _ _ _ => by ring
    have hring_wt : ∀ (f : Nat → Nat → Nat) (x0 x1 x2 x3 x4 x5 : Nat),
        (f 0 x0 + f 0 x1 + f 0 x2 + f 0 x3 + f 0 x4 + f 0 x5) +
        2 * (f 1 x0 + f 1 x1 + f 1 x2 + f 1 x3 + f 1 x4 + f 1 x5) +
        4 * (f 2 x0 + f 2 x1 + f 2 x2 + f 2 x3 + f 2 x4 + f 2 x5) +
        8 * (f 3 x0 + f 3 x1 + f 3 x2 + f 3 x3 + f 3 x4 + f 3 x5) +
        16 * (f 4 x0 + f 4 x1 + f 4 x2 + f 4 x3 + f 4 x4 + f 4 x5) +
        32 * (f 5 x0 + f 5 x1 + f 5 x2 + f 5 x3 + f 5 x4 + f 5 x5) =
        (f 0 x0 + 2 * f 1 x0 + 4 * f 2 x0 + 8 * f 3 x0 + 16 * f 4 x0 + 32 * f 5 x0) +
        (f 0 x1 + 2 * f 1 x1 + 4 * f 2 x1 + 8 * f 3 x1 + 16 * f 4 x1 + 32 * f 5 x1) +
        (f 0 x2 + 2 * f 1 x2 + 4 * f 2 x2 + 8 * f 3 x2 + 16 * f 4 x2 + 32 * f 5 x2) +
        (f 0 x3 + 2 * f 1 x3 + 4 * f 2 x3 + 8 * f 3 x3 + 16 * f 4 x3 + 32 * f 5 x3) +
        (f 0 x4 + 2 * f 1 x4 + 4 * f 2 x4 + 8 * f 3 x4 + 16 * f 4 x4 + 32 * f 5 x4) +
        (f 0 x5 + 2 * f 1 x5 + 4 * f 2 x5 + 8 * f 3 x5 + 16 * f 4 x5 + 32 * f 5 x5) := fun _ _ _ _ _ _ _ => by ring
    have hc_tot : c 0 + c 1 + c 2 + c 3 + c 4 + c 5 = 6 := by
      dsimp only [c]
      rw [hring_tot ind a0 a1 a2 a3 a4 ex, hsum1 a0 h0, hsum1 a1 h1, hsum1 a2 h2, hsum1 a3 h3, hsum1 a4 h4, hsum1 ex hex]
    have hc_wt : c 0 + 2 * c 1 + 4 * c 2 + 8 * c 3 + 16 * c 4 + 32 * c 5 = 63 := by
      dsimp only [c]
      rw [hring_wt ind a0 a1 a2 a3 a4 ex, ← hpow a0 h0, ← hpow a1 h1, ← hpow a2 h2, ← hpow a3 h3, ← hpow a4 h4, ← hpow ex hex]
      exact hsum
    have ⟨hc0, hc1, hc2, hc3, hc4, hc5⟩ := hcnt (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) hc_tot hc_wt
    have hc_one : ∀ k < 6, c k = 1 := by
      intro k hk; have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hne_pair : ∀ x y, x < 6 → (ind x x + ind x y ≤ c x) → x ≠ y := by
      intro x y hx hle hxy; subst hxy
      have hcx := hc_one x hx
      have hx2 : ind x x = 1 := by simp [ind]
      omega
    have hl01 : ∀ u0 u1 u2 u3 u4 u5 : Nat, u0 + u1 ≤ u0 + u1 + u2 + u3 + u4 + u5 := by omega
    have hl02 : ∀ u0 u1 u2 u3 u4 u5 : Nat, u0 + u2 ≤ u0 + u1 + u2 + u3 + u4 + u5 := by omega
    have hl03 : ∀ u0 u1 u2 u3 u4 u5 : Nat, u0 + u3 ≤ u0 + u1 + u2 + u3 + u4 + u5 := by omega
    have hl04 : ∀ u0 u1 u2 u3 u4 u5 : Nat, u0 + u4 ≤ u0 + u1 + u2 + u3 + u4 + u5 := by omega
    have hl05 : ∀ u0 u1 u2 u3 u4 u5 : Nat, u0 + u5 ≤ u0 + u1 + u2 + u3 + u4 + u5 := by omega
    have hl12 : ∀ u0 u1 u2 u3 u4 u5 : Nat, u1 + u2 ≤ u0 + u1 + u2 + u3 + u4 + u5 := by omega
    have hl13 : ∀ u0 u1 u2 u3 u4 u5 : Nat, u1 + u3 ≤ u0 + u1 + u2 + u3 + u4 + u5 := by omega
    have hl14 : ∀ u0 u1 u2 u3 u4 u5 : Nat, u1 + u4 ≤ u0 + u1 + u2 + u3 + u4 + u5 := by omega
    have hl15 : ∀ u0 u1 u2 u3 u4 u5 : Nat, u1 + u5 ≤ u0 + u1 + u2 + u3 + u4 + u5 := by omega
    have hl23 : ∀ u0 u1 u2 u3 u4 u5 : Nat, u2 + u3 ≤ u0 + u1 + u2 + u3 + u4 + u5 := by omega
    have hl24 : ∀ u0 u1 u2 u3 u4 u5 : Nat, u2 + u4 ≤ u0 + u1 + u2 + u3 + u4 + u5 := by omega
    have hl25 : ∀ u0 u1 u2 u3 u4 u5 : Nat, u2 + u5 ≤ u0 + u1 + u2 + u3 + u4 + u5 := by omega
    have hl34 : ∀ u0 u1 u2 u3 u4 u5 : Nat, u3 + u4 ≤ u0 + u1 + u2 + u3 + u4 + u5 := by omega
    have hl35 : ∀ u0 u1 u2 u3 u4 u5 : Nat, u3 + u5 ≤ u0 + u1 + u2 + u3 + u4 + u5 := by omega
    have hl45 : ∀ u0 u1 u2 u3 u4 u5 : Nat, u4 + u5 ≤ u0 + u1 + u2 + u3 + u4 + u5 := by omega
    exact ⟨⟨hne_pair a0 a1 h0 (hl01 _ _ _ _ _ _),
            hne_pair a0 a2 h0 (hl02 _ _ _ _ _ _),
            hne_pair a0 a3 h0 (hl03 _ _ _ _ _ _),
            hne_pair a0 a4 h0 (hl04 _ _ _ _ _ _),
            hne_pair a1 a2 h1 (hl12 _ _ _ _ _ _),
            hne_pair a1 a3 h1 (hl13 _ _ _ _ _ _),
            hne_pair a1 a4 h1 (hl14 _ _ _ _ _ _),
            hne_pair a2 a3 h2 (hl23 _ _ _ _ _ _),
            hne_pair a2 a4 h2 (hl24 _ _ _ _ _ _),
            hne_pair a3 a4 h3 (hl34 _ _ _ _ _ _)⟩,
           ⟨hne_pair a0 ex h0 (hl05 _ _ _ _ _ _),
            hne_pair a1 ex h1 (hl15 _ _ _ _ _ _),
            hne_pair a2 ex h2 (hl25 _ _ _ _ _ _),
            hne_pair a3 ex h3 (hl35 _ _ _ _ _ _),
            hne_pair a4 ex h4 (hl45 _ _ _ _ _ _)⟩⟩
  rcases h1' with ⟨h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩
  rcases h2' with ⟨h0e, h1e, h2e, h3e, h4e⟩
  constructor
  · intro i j hij
    have hv : pick5 a0 a1 a2 a3 a4 i.val = pick5 a0 a1 a2 a3 a4 j.val := congrArg Fin.val hij
    apply Fin.ext
    rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
    dsimp only at hv ⊢
    match iv, jv with
    | 0, 0 => rfl | 1, 1 => rfl | 2, 2 => rfl | 3, 3 => rfl | 4, 4 => rfl
    | 0, 1 => exact absurd hv h01 | 1, 0 => exact absurd hv.symm h01
    | 0, 2 => exact absurd hv h02 | 2, 0 => exact absurd hv.symm h02
    | 0, 3 => exact absurd hv h03 | 3, 0 => exact absurd hv.symm h03
    | 0, 4 => exact absurd hv h04 | 4, 0 => exact absurd hv.symm h04
    | 1, 2 => exact absurd hv h12 | 2, 1 => exact absurd hv.symm h12
    | 1, 3 => exact absurd hv h13 | 3, 1 => exact absurd hv.symm h13
    | 1, 4 => exact absurd hv h14 | 4, 1 => exact absurd hv.symm h14
    | 2, 3 => exact absurd hv h23 | 3, 2 => exact absurd hv.symm h23
    | 2, 4 => exact absurd hv h24 | 4, 2 => exact absurd hv.symm h24
    | 3, 4 => exact absurd hv h34 | 4, 3 => exact absurd hv.symm h34
    | _ + 5, _ => omega | _, _ + 5 => omega
  · intro i h
    have hv : pick5 a0 a1 a2 a3 a4 i.val = ex := congrArg Fin.val h
    rcases i with ⟨iv, hiv⟩; dsimp only at hv
    match iv with
    | 0 => exact h0e hv | 1 => exact h1e hv | 2 => exact h2e hv
    | 3 => exact h3e hv | 4 => exact h4e hv | _ + 5 => omega

theorem perms5_len : perms5.length = 120 := rfl

theorem perms5_all_valid :
    perms5.all (fun (p0, p1, p2, p3, p4) =>
      Nat.blt p0 5 && Nat.blt p1 5 && Nat.blt p2 5 && Nat.blt p3 5 && Nat.blt p4 5 &&
      (pow2_6 p0 + pow2_6 p1 + pow2_6 p2 + pow2_6 p3 + pow2_6 p4 == 31)) = true := rfl

theorem perms5_nodup :
    checkNodupNat (perms5.map (fun (p0, p1, p2, p3, p4) => p0 + 5 * (p1 + 5 * (p2 + 5 * (p3 + 5 * p4))))) = true := rfl

noncomputable def perm5OfIdx (i : Fin perms5.length) : Equiv.Perm (Fin 5) :=
  let p := perms5.get i
  have hv := List.all_eq_true.mp perms5_all_valid p (List.get_mem _ _)
  have h' : p.1 < 5 ∧ p.2.1 < 5 ∧ p.2.2.1 < 5 ∧ p.2.2.2.1 < 5 ∧ p.2.2.2.2 < 5 ∧
      pow2_6 p.1 + pow2_6 p.2.1 + pow2_6 p.2.2.1 + pow2_6 p.2.2.2.1 + pow2_6 p.2.2.2.2 = 31 := by
    simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at hv; tauto
  permOfInj (fun k : Fin 5 => ⟨apply5 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 k.val,
    by fin_cases k <;> simp [apply5] <;> omega⟩)
    (pow2_6_sum_31_inj h'.1 h'.2.1 h'.2.2.1 h'.2.2.2.1 h'.2.2.2.2.1 h'.2.2.2.2.2)

theorem perm5OfIdx_bijective : Function.Bijective perm5OfIdx := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp [Fintype.card_perm, Fintype.card_fin, perms5_len]; decide⟩
  have hinj_code := get_injective_of_map_nodup perms5
    (fun (p0, p1, p2, p3, p4) => p0 + 5 * (p1 + 5 * (p2 + 5 * (p3 + 5 * p4)))) perms5_nodup
  intro i j hij
  refine hinj_code ?_
  have hcode := congrArg perm5Code hij
  simpa [perm5Code, perm5OfIdx, apply5] using hcode

theorem sum_perm5_eq_list (F : (Nat × Nat × Nat × Nat × Nat) → ℤ) :
    (∑ σ : Equiv.Perm (Fin 5), F ((σ 0).val, (σ 1).val, (σ 2).val, (σ 3).val, (σ 4).val)) =
    (perms5.map F).sum := by
  rw [← sum_fin_length_eq_list_map_sum perms5 F]
  refine (Fintype.sum_equiv (Equiv.ofBijective perm5OfIdx perm5OfIdx_bijective) _ _ fun i => ?_).symm
  rfl

theorem mem_perms5_of_perm (σ : Equiv.Perm (Fin 5)) :
    ((σ 0).val, (σ 1).val, (σ 2).val, (σ 3).val, (σ 4).val) ∈ perms5 := by
  obtain ⟨i, hi⟩ := perm5OfIdx_bijective.2 σ
  have heq : ((σ 0).val, (σ 1).val, (σ 2).val, (σ 3).val, (σ 4).val) = perms5.get i := by rw [← hi]; rfl
  rw [heq]; exact List.get_mem perms5 i

theorem canon5Code_perm_inv (g1 g2 : G6) (σ : Equiv.Perm (Fin 5))
    (hiso : ∀ u v : Fin 5, g1.edge u.val v.val = g2.edge (σ u).val (σ v).val) :
    canon5Code g1 = canon5Code g2 := by
  have hfold_min : ∀ (l : List (Nat × Nat × Nat × Nat × Nat)) (f : (Nat × Nat × Nat × Nat × Nat) → Nat) (init : Nat),
      (l.foldl (fun acc x => Nat.min acc (f x)) init ≤ init) ∧
      (∀ x ∈ l, l.foldl (fun acc y => Nat.min acc (f y)) init ≤ f x) ∧
      (l.foldl (fun acc y => Nat.min acc (f y)) init = init ∨ ∃ x ∈ l, l.foldl (fun acc y => Nat.min acc (f y)) init = f x) := by
    intro l f
    induction l with
    | nil => intro init; exact ⟨le_refl _, (fun _ h => by cases h), Or.inl rfl⟩
    | cons a xs ih =>
      intro init
      have ⟨h1, h2, h3⟩ := ih (Nat.min init (f a))
      refine ⟨h1.trans (Nat.min_le_left _ _), ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact h1.trans (Nat.min_le_right _ _)
        · exact h2 x hmem
      · rcases h3 with hEq | ⟨x, hx, hEq⟩
        · rcases min_choice init (f a) with hm | hm
          · exact Or.inl (hEq.trans hm)
          · exact Or.inr ⟨a, List.Mem.head _, hEq.trans hm⟩
        · exact Or.inr ⟨x, List.Mem.tail _ hx, hEq⟩
  have hcode_lt : ∀ (g : G6) (p : Nat × Nat × Nat × Nat × Nat), code5 g p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 < 59049 := by
    intro g ⟨p0, p1, p2, p3, p4⟩
    unfold code5
    change ((((((((((g.trit p0 p1) * 3 + g.trit p0 p2) * 3 + g.trit p0 p3) * 3 + g.trit p0 p4) * 3 + g.trit p1 p2) * 3 + g.trit p1 p3) * 3 + g.trit p1 p4) * 3 + g.trit p2 p3) * 3 + g.trit p2 p4) * 3 + g.trit p3 p4) < 59049
    have := g6_trit_lt_three g p0 p1; have := g6_trit_lt_three g p0 p2
    have := g6_trit_lt_three g p0 p3; have := g6_trit_lt_three g p0 p4
    have := g6_trit_lt_three g p1 p2; have := g6_trit_lt_three g p1 p3
    have := g6_trit_lt_three g p1 p4; have := g6_trit_lt_three g p2 p3
    have := g6_trit_lt_three g p2 p4; have := g6_trit_lt_three g p3 p4
    omega
  have hle : ∀ (ga gb : G6) (ρ : Equiv.Perm (Fin 5)),
      (∀ u v : Fin 5, ga.edge u.val v.val = gb.edge (ρ u).val (ρ v).val) →
      canon5Code ga ≤ canon5Code gb := by
    intro ga gb ρ hρ
    unfold canon5Code
    have ⟨_, h2a, _⟩ := hfold_min perms5 (fun p => code5 ga p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) 59049
    have ⟨_, h2b, h3b⟩ := hfold_min perms5 (fun p => code5 gb p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) 59049
    rcases h3b with hinit | ⟨p, hp, hpeq⟩
    · have h0 := h2b (0, 1, 2, 3, 4) (mem_perms5_of_perm 1)
      have hlt := hcode_lt gb (0, 1, 2, 3, 4)
      omega
    · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
      let τ := perm5OfIdx i
      have hτ : perms5.get i = ((τ 0).val, (τ 1).val, (τ 2).val, (τ 3).val, (τ 4).val) := rfl
      rw [hpeq, hτ]
      have hmem := mem_perms5_of_perm (ρ⁻¹ * τ)
      have hle' := h2a _ hmem
      have hce : code5 ga ((ρ⁻¹ * τ) 0).val ((ρ⁻¹ * τ) 1).val ((ρ⁻¹ * τ) 2).val ((ρ⁻¹ * τ) 3).val ((ρ⁻¹ * τ) 4).val =
          code5 gb (τ 0).val (τ 1).val (τ 2).val (τ 3).val (τ 4).val := by
        unfold code5 G6.trit
        have hinv : ∀ x : Fin 5, ρ (ρ⁻¹ x) = x := fun x => Equiv.apply_symm_apply ρ x
        simp only [Equiv.Perm.mul_apply, hρ, hinv]
      rw [← hce]; exact hle'
  exact Nat.le_antisymm (hle g1 g2 σ hiso) (hle g2 g1 σ⁻¹ fun u v => by
    have h := hiso (σ⁻¹ u) (σ⁻¹ v); simpa using h.symm)

theorem f5_pairwise_noniso {i j : Fin 317} (σ : Equiv.Perm (Fin 5))
    (hiso : ∀ u v : Fin 5, (getF5G i.val).edge u.val v.val = (getF5G j.val).edge (σ u).val (σ v).val) :
    i = j := by
  by_contra hne
  have hc := canon5Code_perm_inv (getF5G i.val) (getF5G j.val) σ hiso
  rw [canon5_match_all i, canon5_match_all j] at hc
  exact canon5_distinct_all hne hc

private theorem isAut5_of_perm (g : G6) (α : Equiv.Perm (Fin 5))
    (h : ∀ u v : Fin 5, g.edge (α u).val (α v).val = g.edge u.val v.val) :
    isAut5 g (α 0).val (α 1).val (α 2).val (α 3).val (α 4).val = true := by
  have happ : ∀ u : Fin 5, apply5 (α 0).val (α 1).val (α 2).val (α 3).val (α 4).val u.val = (α u).val := by
    intro u; fin_cases u <;> rfl
  unfold isAut5
  have hc : ∀ u v : Fin 5, (g.edge (apply5 (α 0).val (α 1).val (α 2).val (α 3).val (α 4).val u.val)
      (apply5 (α 0).val (α 1).val (α 2).val (α 3).val (α 4).val v.val) == g.edge u.val v.val) = true := by
    intro u v; rw [happ u, happ v, beq_iff_eq]; exact h u v
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc 0 1, hc 0 2⟩, hc 0 3⟩, hc 0 4⟩, hc 1 0⟩, hc 1 2⟩, hc 1 3⟩, hc 1 4⟩, hc 2 0⟩, hc 2 1⟩, hc 2 3⟩, hc 2 4⟩, hc 3 0⟩, hc 3 1⟩, hc 3 2⟩, hc 3 4⟩, hc 4 0⟩, hc 4 1⟩, hc 4 2⟩, hc 4 3⟩


 
theorem f5Weights_of_iso (h5 : Fin 317) (σ : Equiv.Perm (Fin 5)) :
    let G : Fin 5 → Fin 5 → Bool := fun u v => (getF5G h5.val).toRel (σ u).castSucc (σ v).castSucc
    wLam5 G = lookupF5Lam (R8Tree.get3 [] F5LamTree h5.val) (σ 0).val ∧
    wBeta5 G = lookupF5Beta (R8Tree.get3 [] F5BetaTree h5.val) (σ 0).val (σ 1).val ∧
    wT3_5 G = (lookupF5T3 (R8Tree.get3 [] F5T3Tree h5.val) (σ 0).val (σ 1).val (σ 2).val).2.1 := by
  intro G
  have hex : ∃ h5' : Fin 317, ∃ τ : Equiv.Perm (Fin 5),
      ∀ u v : Fin 5, G u v = (getF5G h5'.val).toRel (τ u).castSucc (τ v).castSucc := ⟨h5, σ, fun _ _ => rfl⟩
  unfold wLam5 wBeta5 wT3_5 f5Rep
  simp only [hex, ↓reduceDIte]
  let h5' := Classical.choose hex
  let τ := Classical.choose (Classical.choose_spec hex)
  have hspec : ∀ u v : Fin 5, G u v = (getF5G h5'.val).toRel (τ u).castSucc (τ v).castSucc :=
    Classical.choose_spec (Classical.choose_spec hex)
  have hEq : h5 = h5' := f5_pairwise_noniso (τ * σ⁻¹) fun u v => by
    have h := hspec (σ⁻¹ u) (σ⁻¹ v)
    simpa [G, G6.toRel, Equiv.Perm.mul_apply] using h
  have hspec' : ∀ u v : Fin 5, (getF5G h5.val).edge ((τ * σ⁻¹) u).val ((τ * σ⁻¹) v).val =
      (getF5G h5.val).edge u.val v.val := by
    intro u v
    have h := hspec (σ⁻¹ u) (σ⁻¹ v)
    rw [← hEq] at h
    simpa [G, G6.toRel, Equiv.Perm.mul_apply] using h.symm
  let α : Equiv.Perm (Fin 5) := τ * σ⁻¹
  have hα_aut := isAut5_of_perm (getF5G h5.val) α hspec'
  have hαinv_aut := isAut5_of_perm (getF5G h5.val) α⁻¹ fun u v => by
    have h := hspec' (α⁻¹ u) (α⁻¹ v)
    have hαi : ∀ x : Fin 5, (τ * σ⁻¹) (α⁻¹ x) = x := fun x => Equiv.apply_symm_apply α x
    rw [hαi u, hαi v] at h
    exact h.symm
  have hok := f5_tables_ok_all h5
  unfold checkF5TablesOne at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  have haut := List.all_eq_true.mp hok.2 _ (mem_perms5_of_perm α)
  simp only [hα_aut, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at haut
  have hauti := List.all_eq_true.mp hok.2 _ (mem_perms5_of_perm α⁻¹)
  simp only [hαinv_aut, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hauti
  have happ : ∀ u : Fin 5, apply5 (α 0).val (α 1).val (α 2).val (α 3).val (α 4).val (σ u).val = (τ u).val := by
    intro u; have hα : α (σ u) = τ u := by simp [α]
    rw [← hα]; generalize σ u = x; fin_cases x <;> rfl
  have happi : ∀ u : Fin 5, apply5 (α⁻¹ 0).val (α⁻¹ 1).val (α⁻¹ 2).val (α⁻¹ 3).val (α⁻¹ 4).val (τ u).val = (σ u).val := by
    intro u; have hαi : α⁻¹ (τ u) = σ u := by simp [α]
    rw [← hαi]; generalize τ u = x; fin_cases x <;> rfl
  have hbeta_nd := (f5_nodup_beta_t3 h5).1
  have hbeta_lt : ∀ x ∈ R8Tree.get3 [] F5BetaTree h5.val, x.1 < 5 ∧ x.2.1 < 5 := by
    intro ⟨a, b, y⟩ hm
    have h := List.all_eq_true.mp hok.1.1.1.1.2.1 _ hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1.1, h.1.2⟩
  have ht3_nd := (f5_nodup_beta_t3 h5).2
  have ht3_lt : ∀ x ∈ R8Tree.get3 [] F5T3Tree h5.val, x.2.1 < 5 ∧ x.2.2.1 < 5 ∧ x.2.2.2.1 < 5 := by
    intro ⟨t, a, b, c, y, ic⟩ hm
    have h := List.all_eq_true.mp hok.1.1.1.2.1 _ hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2⟩
  change lookupF5Lam (R8Tree.get3 [] F5LamTree h5'.val) (τ 0).val = _ ∧
         lookupF5Beta (R8Tree.get3 [] F5BetaTree h5'.val) (τ 0).val (τ 1).val = _ ∧
         (lookupF5T3 (R8Tree.get3 [] F5T3Tree h5'.val) (τ 0).val (τ 1).val (τ 2).val).2.1 = _
  rw [← hEq]
  refine ⟨?_, ?_, ?_⟩
  · have h0 : (σ 0).val ∈ ([0, 1, 2, 3, 4] : List Nat) := by generalize hx : σ 0 = x; fin_cases x <;> simp
    have hinv := List.all_eq_true.mp haut.1.1.1 _ h0
    simp only [beq_iff_eq] at hinv
    rw [happ 0] at hinv; exact hinv
  · by_cases hs : lookupF5Beta (R8Tree.get3 [] F5BetaTree h5.val) (σ 0).val (σ 1).val = 0
    · rw [hs]; by_contra hne
      obtain ⟨yv, hmem_b⟩ := lookupF5Beta_mem_of_ne_zero hne
      have hinv := List.all_eq_true.mp hauti.1.1.2 _ hmem_b
      simp only [beq_iff_eq] at hinv
      rw [happi 0, happi 1, hs] at hinv
      have heq_y := lookupF5Beta_eq_of_mem hbeta_nd hbeta_lt hmem_b
      omega
    · obtain ⟨yv, hmem_b⟩ := lookupF5Beta_mem_of_ne_zero hs
      have hinv := List.all_eq_true.mp haut.1.1.2 _ hmem_b
      simp only [beq_iff_eq] at hinv
      rw [happ 0, happ 1] at hinv
      rw [hinv, lookupF5Beta_eq_of_mem hbeta_nd hbeta_lt hmem_b]
  · by_cases hs : (lookupF5T3 (R8Tree.get3 [] F5T3Tree h5.val) (σ 0).val (σ 1).val (σ 2).val).2.1 = 0
    · rw [hs]; by_contra hne
      obtain ⟨t, yv, ic, hmem_t⟩ := lookupF5T3_mem_of_ne_zero hne
      have hinv := List.all_eq_true.mp hauti.1.2 _ hmem_t
      simp only [beq_iff_eq] at hinv
      rw [happi 0, happi 1, happi 2] at hinv
      have hy0 : yv = 0 := by
        have h2 := congrArg (fun x : Nat × Nat × Bool => x.2.1) hinv
        simpa [hs] using h2.symm
      have heq_t := lookupF5T3_eq_of_mem ht3_nd ht3_lt hmem_t
      rw [heq_t] at hne; exact hne hy0
    · obtain ⟨t, yv, ic, hmem_t⟩ := lookupF5T3_mem_of_ne_zero hs
      have hinv := List.all_eq_true.mp haut.1.2 _ hmem_t
      simp only [beq_iff_eq] at hinv
      rw [happ 0, happ 1, happ 2] at hinv
      rw [hinv, lookupF5T3_eq_of_mem ht3_nd ht3_lt hmem_t]

end F5CanonUniq

end HknPort.CH96a
