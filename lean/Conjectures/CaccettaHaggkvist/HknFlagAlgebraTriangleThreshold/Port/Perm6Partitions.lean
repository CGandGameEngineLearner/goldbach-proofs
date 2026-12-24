import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.PermListBridge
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

section Perm6Helpers

 
set_option maxRecDepth 4096 in
def isPerm6Tuple (t : Nat × Nat × Nat × Nat × Nat × Nat) : Bool :=
  let (a, b, c, d, e, f) := t
  a < 6 && b < 6 && c < 6 && d < 6 && e < 6 && f < 6 &&
  (pow2_6 a + pow2_6 b + pow2_6 c + pow2_6 d + pow2_6 e + pow2_6 f == 63)

set_option maxRecDepth 4096 in
def apply6 (a b c d e f i : Nat) : Nat :=
  match i with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem pow2_6_sum_63_inj6 {a b c d e f : Nat}
    (h : isPerm6Tuple (a, b, c, d, e, f) = true) :
    (a < 6 ∧ b < 6 ∧ c < 6 ∧ d < 6 ∧ e < 6 ∧ f < 6) ∧
    Function.Injective (fun i : Fin 6 => (⟨apply6 a b c d e f i.val, by
      unfold isPerm6Tuple at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      fin_cases i <;> simp [apply6] <;> omega⟩ : Fin 6)) := by
  unfold isPerm6Tuple at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have ⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩, hf⟩, hsum⟩ := h
  refine ⟨⟨ha, hb, hc, hd, he, hf⟩, ?_⟩
  have ⟨hinj5, hne5⟩ := pow2_6_sum_63_bij ha hb hc hd he hf hsum
  have hinj_v : ∀ u v : Fin 5, pick5 a b c d e u.val = pick5 a b c d e v.val → u.val = v.val :=
    fun u v h => congrArg Fin.val (hinj5 (Fin.ext h))
  have hne_v : ∀ u : Fin 5, pick5 a b c d e u.val ≠ f :=
    fun u h => hne5 u (Fin.ext h)
  have h01 : a ≠ b := fun h => by have := hinj_v 0 1 h; simp at this
  have h02 : a ≠ c := fun h => by have := hinj_v 0 2 h; simp at this
  have h03 : a ≠ d := fun h => by have := hinj_v 0 3 h; simp at this
  have h04 : a ≠ e := fun h => by have := hinj_v 0 4 h; simp at this
  have h12 : b ≠ c := fun h => by have := hinj_v 1 2 h; simp at this
  have h13 : b ≠ d := fun h => by have := hinj_v 1 3 h; simp at this
  have h14 : b ≠ e := fun h => by have := hinj_v 1 4 h; simp at this
  have h23 : c ≠ d := fun h => by have := hinj_v 2 3 h; simp at this
  have h24 : c ≠ e := fun h => by have := hinj_v 2 4 h; simp at this
  have h34 : d ≠ e := fun h => by have := hinj_v 3 4 h; simp at this
  have h05 : a ≠ f := hne_v 0
  have h15 : b ≠ f := hne_v 1
  have h25 : c ≠ f := hne_v 2
  have h35 : d ≠ f := hne_v 3
  have h45 : e ≠ f := hne_v 4
  intro i j hij
  have hv := congrArg Fin.val hij
  fin_cases i <;> fin_cases j <;> simp [apply6] at hv ⊢ <;> omega

 
set_option maxRecDepth 4096 in
noncomputable def perm6OfTuple (t : Nat × Nat × Nat × Nat × Nat × Nat)
    (h : isPerm6Tuple t = true) : Equiv.Perm (Fin 6) :=
  let (a, b, c, d, e, f) := t
  have h' := pow2_6_sum_63_inj6 h
  permOfInj (fun i : Fin 6 => ⟨apply6 a b c d e f i.val, by
    fin_cases i <;> simp [apply6] <;> omega⟩) h'.2

set_option maxRecDepth 4096 in
@[simp] theorem perm6OfTuple_val (t : Nat × Nat × Nat × Nat × Nat × Nat)
    (h : isPerm6Tuple t = true) (i : Fin 6) :
    (perm6OfTuple t h i).val = apply6 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2 i.val := rfl

 
set_option maxRecDepth 4096 in
def mask2 (a b : Nat) : Nat := pow2_6 a + pow2_6 b
set_option maxRecDepth 4096 in
def mask3 (a b c : Nat) : Nat := pow2_6 a + pow2_6 b + pow2_6 c
set_option maxRecDepth 4096 in
def mask4 (a b c d : Nat) : Nat := pow2_6 a + pow2_6 b + pow2_6 c + pow2_6 d

 
set_option maxRecDepth 4096 in
theorem mask3_perm_inv (f : Fin 3 → Fin 6) (p : Equiv.Perm (Fin 3)) :
    mask3 (f (p 0)).val (f (p 1)).val (f (p 2)).val = mask3 (f 0).val (f 1).val (f 2).val := by
  have h : (∑ i : Fin 3, pow2_6 (f (p i)).val) = ∑ i : Fin 3, pow2_6 (f i).val :=
    Fintype.sum_equiv p _ _ (fun _ => rfl)
  simpa [mask3, Fin.sum_univ_three, add_assoc] using h

set_option maxRecDepth 4096 in
theorem mask2_perm_inv (f : Fin 2 → Fin 6) (p : Equiv.Perm (Fin 2)) :
    mask2 (f (p 0)).val (f (p 1)).val = mask2 (f 0).val (f 1).val := by
  have h : (∑ i : Fin 2, pow2_6 (f (p i)).val) = ∑ i : Fin 2, pow2_6 (f i).val :=
    Fintype.sum_equiv p _ _ (fun _ => rfl)
  simpa [mask2, Fin.sum_univ_two] using h

set_option maxRecDepth 4096 in
theorem mask4_perm_inv (f : Fin 4 → Fin 6) (p : Equiv.Perm (Fin 4)) :
    mask4 (f (p 0)).val (f (p 1)).val (f (p 2)).val (f (p 3)).val =
    mask4 (f 0).val (f 1).val (f 2).val (f 3).val := by
  have h : (∑ i : Fin 4, pow2_6 (f (p i)).val) = ∑ i : Fin 4, pow2_6 (f i).val :=
    Fintype.sum_equiv p _ _ (fun _ => rfl)
  simpa [mask4, Fin.sum_univ_four, add_assoc] using h

 
set_option maxRecDepth 4096 in
def block33Perm (p q : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 6) where
  toFun i := if h : i.val < 3 then ⟨(p ⟨i.val, h⟩).val, by omega⟩ else ⟨(q ⟨i.val - 3, by omega⟩).val + 3, by omega⟩
  invFun i := if h : i.val < 3 then ⟨(p⁻¹ ⟨i.val, h⟩).val, by omega⟩ else ⟨(q⁻¹ ⟨i.val - 3, by omega⟩).val + 3, by omega⟩
  left_inv i := by
    by_cases h : i.val < 3
    · have hp : (p ⟨i.val, h⟩).val < 3 := (p ⟨i.val, h⟩).isLt
      simp [h]
    · have hq : ¬ ((q ⟨i.val - 3, by omega⟩).val + 3 < 3) := by omega
      simp only [h, hq, ↓reduceDIte]
      apply Fin.ext; simp; omega
  right_inv i := by
    by_cases h : i.val < 3
    · have hp : (p⁻¹ ⟨i.val, h⟩).val < 3 := (p⁻¹ ⟨i.val, h⟩).isLt
      simp [h]
    · have hq : ¬ ((q⁻¹ ⟨i.val - 3, by omega⟩).val + 3 < 3) := by omega
      simp only [h, hq, ↓reduceDIte]
      apply Fin.ext; simp; omega

set_option maxRecDepth 4096 in
def swap33Perm : Equiv.Perm (Fin 6) where
  toFun i := if h : i.val < 3 then ⟨i.val + 3, by omega⟩ else ⟨i.val - 3, by omega⟩
  invFun i := if h : i.val < 3 then ⟨i.val + 3, by omega⟩ else ⟨i.val - 3, by omega⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

set_option maxRecDepth 4096 in
def block132Perm (p : Equiv.Perm (Fin 3)) (q : Equiv.Perm (Fin 2)) : Equiv.Perm (Fin 6) where
  toFun i :=
    if i.val = 0 then 0
    else if h : i.val < 4 then ⟨(p ⟨i.val - 1, by omega⟩).val + 1, by omega⟩
    else ⟨(q ⟨i.val - 4, by omega⟩).val + 4, by omega⟩
  invFun i :=
    if i.val = 0 then 0
    else if h : i.val < 4 then ⟨(p⁻¹ ⟨i.val - 1, by omega⟩).val + 1, by omega⟩
    else ⟨(q⁻¹ ⟨i.val - 4, by omega⟩).val + 4, by omega⟩
  left_inv i := by
    by_cases h0 : i.val = 0
    · apply Fin.ext; simp [h0]
    · by_cases h4 : i.val < 4
      · have hp : (p ⟨i.val - 1, by omega⟩).val < 3 := (p ⟨i.val - 1, by omega⟩).isLt
        have hne : (p ⟨i.val - 1, by omega⟩).val + 1 ≠ 0 := by omega
        have hlt : (p ⟨i.val - 1, by omega⟩).val + 1 < 4 := by omega
        simp only [h0, h4, hne, hlt, ↓reduceIte, ↓reduceDIte]
        apply Fin.ext; simp; omega
      · have hne : (q ⟨i.val - 4, by omega⟩).val + 4 ≠ 0 := by omega
        have hnl : ¬ ((q ⟨i.val - 4, by omega⟩).val + 4 < 4) := by omega
        simp only [h0, h4, hne, hnl, ↓reduceIte, ↓reduceDIte]
        apply Fin.ext; simp; omega
  right_inv i := by
    by_cases h0 : i.val = 0
    · apply Fin.ext; simp [h0]
    · by_cases h4 : i.val < 4
      · have hp : (p⁻¹ ⟨i.val - 1, by omega⟩).val < 3 := (p⁻¹ ⟨i.val - 1, by omega⟩).isLt
        have hne : (p⁻¹ ⟨i.val - 1, by omega⟩).val + 1 ≠ 0 := by omega
        have hlt : (p⁻¹ ⟨i.val - 1, by omega⟩).val + 1 < 4 := by omega
        simp only [h0, h4, hne, hlt, ↓reduceIte, ↓reduceDIte]
        apply Fin.ext; simp; omega
      · have hne : (q⁻¹ ⟨i.val - 4, by omega⟩).val + 4 ≠ 0 := by omega
        have hnl : ¬ ((q⁻¹ ⟨i.val - 4, by omega⟩).val + 4 < 4) := by omega
        simp only [h0, h4, hne, hnl, ↓reduceIte, ↓reduceDIte]
        apply Fin.ext; simp; omega

set_option maxRecDepth 4096 in
def block222Perm (p q : Equiv.Perm (Fin 2)) : Equiv.Perm (Fin 6) where
  toFun i :=
    if i.val < 2 then i
    else if h : i.val < 4 then ⟨(p ⟨i.val - 2, by omega⟩).val + 2, by omega⟩
    else ⟨(q ⟨i.val - 4, by omega⟩).val + 4, by omega⟩
  invFun i :=
    if i.val < 2 then i
    else if h : i.val < 4 then ⟨(p⁻¹ ⟨i.val - 2, by omega⟩).val + 2, by omega⟩
    else ⟨(q⁻¹ ⟨i.val - 4, by omega⟩).val + 4, by omega⟩
  left_inv i := by
    by_cases h2 : i.val < 2
    · simp [h2]
    · by_cases h4 : i.val < 4
      · have hp := (p ⟨i.val - 2, by omega⟩).isLt
        have hn2 : ¬ ((p ⟨i.val - 2, by omega⟩).val + 2 < 2) := by omega
        have hl4 : (p ⟨i.val - 2, by omega⟩).val + 2 < 4 := by omega
        simp only [h2, h4, hn2, hl4, ↓reduceIte, ↓reduceDIte]
        apply Fin.ext; simp; omega
      · have hn2 : ¬ ((q ⟨i.val - 4, by omega⟩).val + 4 < 2) := by omega
        have hn4 : ¬ ((q ⟨i.val - 4, by omega⟩).val + 4 < 4) := by omega
        simp only [h2, h4, hn2, hn4, ↓reduceIte, ↓reduceDIte]
        apply Fin.ext; simp; omega
  right_inv i := by
    by_cases h2 : i.val < 2
    · simp [h2]
    · by_cases h4 : i.val < 4
      · have hp := (p⁻¹ ⟨i.val - 2, by omega⟩).isLt
        have hn2 : ¬ ((p⁻¹ ⟨i.val - 2, by omega⟩).val + 2 < 2) := by omega
        have hl4 : (p⁻¹ ⟨i.val - 2, by omega⟩).val + 2 < 4 := by omega
        simp only [h2, h4, hn2, hl4, ↓reduceIte, ↓reduceDIte]
        apply Fin.ext; simp; omega
      · have hn2 : ¬ ((q⁻¹ ⟨i.val - 4, by omega⟩).val + 4 < 2) := by omega
        have hn4 : ¬ ((q⁻¹ ⟨i.val - 4, by omega⟩).val + 4 < 4) := by omega
        simp only [h2, h4, hn2, hn4, ↓reduceIte, ↓reduceDIte]
        apply Fin.ext; simp; omega

set_option maxRecDepth 4096 in
def block42Perm (p : Equiv.Perm (Fin 4)) (q : Equiv.Perm (Fin 2)) : Equiv.Perm (Fin 6) where
  toFun i := if h : i.val < 4 then ⟨(p ⟨i.val, h⟩).val, by omega⟩ else ⟨(q ⟨i.val - 4, by omega⟩).val + 4, by omega⟩
  invFun i := if h : i.val < 4 then ⟨(p⁻¹ ⟨i.val, h⟩).val, by omega⟩ else ⟨(q⁻¹ ⟨i.val - 4, by omega⟩).val + 4, by omega⟩
  left_inv i := by
    by_cases h : i.val < 4
    · simp [h]
    · have hq : ¬ ((q ⟨i.val - 4, by omega⟩).val + 4 < 4) := by omega
      simp only [h, hq, ↓reduceDIte]; apply Fin.ext; simp; omega
  right_inv i := by
    by_cases h : i.val < 4
    · simp [h]
    · have hq : ¬ ((q⁻¹ ⟨i.val - 4, by omega⟩).val + 4 < 4) := by omega
      simp only [h, hq, ↓reduceDIte]; apply Fin.ext; simp; omega

end Perm6Helpers

section FivePartitions


set_option maxRecDepth 4096 in
private theorem e33Splits_len : e33Splits.length = 20 := rfl
set_option maxRecDepth 4096 in
theorem e33Splits_valid : e33Splits.all isPerm6Tuple = true := rfl
set_option maxRecDepth 4096 in
private theorem e33Splits_nodup : checkNodupNat (e33Splits.map (fun (a,b,c,_,_,_) => mask3 a b c)) = true := rfl

set_option maxRecDepth 4096 in
theorem sum_perm6_by_e33 (F : Equiv.Perm (Fin 6) → ℤ) :
    ∑ π : Equiv.Perm (Fin 6), F π =
      ∑ i : Fin e33Splits.length, ∑ pq : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3),
        F (perm6OfTuple (e33Splits.get i) (List.all_eq_true.mp e33Splits_valid _ (List.get_mem _ _)) * block33Perm pq.1 pq.2) := by
  refine sum_partition_list e33Splits
    (fun i (pq : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) =>
      perm6OfTuple (e33Splits.get i) (List.all_eq_true.mp e33Splits_valid _ (List.get_mem _ _)) * block33Perm pq.1 pq.2)
    ?_ (by simp [e33Splits_len, Fintype.card_perm, Fintype.card_fin]; decide) F
  have hinj_m := get_injective_of_map_nodup e33Splits (fun (a,b,c,_,_,_) => mask3 a b c) e33Splits_nodup
  intro ⟨i1, p1, q1⟩ ⟨i2, p2, q2⟩ heq
  have hm : mask3 (e33Splits.get i1).1 (e33Splits.get i1).2.1 (e33Splits.get i1).2.2.1 =
      mask3 (e33Splits.get i2).1 (e33Splits.get i2).2.1 (e33Splits.get i2).2.2.1 := by
    let π1 := perm6OfTuple (e33Splits.get i1) (List.all_eq_true.mp e33Splits_valid _ (List.get_mem _ _))
    let π2 := perm6OfTuple (e33Splits.get i2) (List.all_eq_true.mp e33Splits_valid _ (List.get_mem _ _))
    have h0 := congrArg (fun ρ : Equiv.Perm (Fin 6) => (ρ 0).val) heq
    have h1 := congrArg (fun ρ : Equiv.Perm (Fin 6) => (ρ 1).val) heq
    have h2 := congrArg (fun ρ : Equiv.Perm (Fin 6) => (ρ 2).val) heq
    have hm1 := mask3_perm_inv (fun k : Fin 3 => π1 ⟨k.val, by omega⟩) p1
    have hm2 := mask3_perm_inv (fun k : Fin 3 => π2 ⟨k.val, by omega⟩) p2
    have hleft : mask3 (π1 ⟨(p1 0).val, by omega⟩).val (π1 ⟨(p1 1).val, by omega⟩).val (π1 ⟨(p1 2).val, by omega⟩).val =
        mask3 (π2 ⟨(p2 0).val, by omega⟩).val (π2 ⟨(p2 1).val, by omega⟩).val (π2 ⟨(p2 2).val, by omega⟩).val := by
      simp only [Equiv.Perm.mul_apply, block33Perm, Equiv.coe_fn_mk] at h0 h1 h2
      unfold mask3; exact congrArg₂ (fun a b => a + b) (congrArg₂ (fun a b => pow2_6 a + pow2_6 b) h0 h1) (congrArg pow2_6 h2)
    rw [hm1, hm2] at hleft
    simpa [π1, π2, apply6] using hleft
  have hi : i1 = i2 := hinj_m hm
  subst hi
  have hblk : block33Perm p1 q1 = block33Perm p2 q2 := mul_left_cancel heq
  have hp : p1 = p2 := by
    ext k
    have hk := congrArg (fun ρ : Equiv.Perm (Fin 6) => (ρ ⟨k.val, by omega⟩).val) hblk
    simpa [block33Perm, k.isLt] using hk
  have hq : q1 = q2 := by
    ext k
    have hk := congrArg (fun ρ : Equiv.Perm (Fin 6) => (ρ ⟨k.val + 3, by omega⟩).val) hblk
    have hge : ¬ (k.val + 3 < 3) := by omega
    simp only [block33Perm, Equiv.coe_fn_mk, hge, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta] at hk
    omega
  exact Prod.ext rfl (Prod.ext hp hq)


set_option maxRecDepth 4096 in
private theorem e33HalfSplits_len : e33HalfSplits.length = 10 := rfl
set_option maxRecDepth 4096 in
theorem e33HalfSplits_valid : e33HalfSplits.all isPerm6Tuple = true := rfl
set_option maxRecDepth 4096 in
private theorem e33HalfSplits_nodup :
    checkNodupNat ((e33HalfSplits.map (fun (a,b,c,_,_,_) => mask3 a b c)) ++
                   (e33HalfSplits.map (fun (_,_,_,d,e,f) => mask3 d e f))) = true := rfl

set_option maxRecDepth 4096 in
theorem sum_perm6_by_e33Half (F : Equiv.Perm (Fin 6) → ℤ)
    (hinv : ∀ (π : Equiv.Perm (Fin 6)) (p q : Equiv.Perm (Fin 3)), F (π * block33Perm p q) = F π)
    (hswap : ∀ π : Equiv.Perm (Fin 6), F (π * swap33Perm) = F π) :
    ∑ π : Equiv.Perm (Fin 6), F π =
      72 * ∑ i : Fin e33HalfSplits.length,
        F (perm6OfTuple (e33HalfSplits.get i) (List.all_eq_true.mp e33HalfSplits_valid _ (List.get_mem _ _))) := by
  have hpart :
      ∑ π : Equiv.Perm (Fin 6), F π =
      ∑ i : Fin e33HalfSplits.length, ∑ g : Bool × Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3),
        F (perm6OfTuple (e33HalfSplits.get i) (List.all_eq_true.mp e33HalfSplits_valid _ (List.get_mem _ _)) *
          (if g.1 then swap33Perm else 1) * block33Perm g.2.1 g.2.2) := by
    refine sum_partition_list e33HalfSplits
      (fun i (g : Bool × Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) =>
        perm6OfTuple (e33HalfSplits.get i) (List.all_eq_true.mp e33HalfSplits_valid _ (List.get_mem _ _)) *
          (if g.1 then swap33Perm else 1) * block33Perm g.2.1 g.2.2)
      ?_ (by simp [e33HalfSplits_len, Fintype.card_perm, Fintype.card_fin]; decide) F
    have hnd := checkNodupNat_sound e33HalfSplits_nodup
    intro ⟨i1, b1, p1, q1⟩ ⟨i2, b2, p2, q2⟩ heq
    let π1 := perm6OfTuple (e33HalfSplits.get i1) (List.all_eq_true.mp e33HalfSplits_valid _ (List.get_mem _ _))
    let π2 := perm6OfTuple (e33HalfSplits.get i2) (List.all_eq_true.mp e33HalfSplits_valid _ (List.get_mem _ _))
    let ρ1 := π1 * (if b1 then swap33Perm else 1)
    let ρ2 := π2 * (if b2 then swap33Perm else 1)
    have h0 := congrArg (fun ρ : Equiv.Perm (Fin 6) => (ρ 0).val) heq
    have h1 := congrArg (fun ρ : Equiv.Perm (Fin 6) => (ρ 1).val) heq
    have h2 := congrArg (fun ρ : Equiv.Perm (Fin 6) => (ρ 2).val) heq
    have hm1 := mask3_perm_inv (fun k : Fin 3 => ρ1 ⟨k.val, by omega⟩) p1
    have hm2 := mask3_perm_inv (fun k : Fin 3 => ρ2 ⟨k.val, by omega⟩) p2
    have hmask : mask3 (ρ1 0).val (ρ1 1).val (ρ1 2).val = mask3 (ρ2 0).val (ρ2 1).val (ρ2 2).val := by
      have hleft : mask3 (ρ1 ⟨(p1 0).val, by omega⟩).val (ρ1 ⟨(p1 1).val, by omega⟩).val (ρ1 ⟨(p1 2).val, by omega⟩).val =
          mask3 (ρ2 ⟨(p2 0).val, by omega⟩).val (ρ2 ⟨(p2 1).val, by omega⟩).val (ρ2 ⟨(p2 2).val, by omega⟩).val := by
        simp only [Equiv.Perm.mul_apply, block33Perm, Equiv.coe_fn_mk] at h0 h1 h2
        have h0' : (ρ1 ⟨(p1 0).val, by omega⟩).val = (ρ2 ⟨(p2 0).val, by omega⟩).val := by cases b1 <;> cases b2 <;> simpa [ρ1, ρ2, π1, π2, Equiv.Perm.mul_apply] using h0
        have h1' : (ρ1 ⟨(p1 1).val, by omega⟩).val = (ρ2 ⟨(p2 1).val, by omega⟩).val := by cases b1 <;> cases b2 <;> simpa [ρ1, ρ2, π1, π2, Equiv.Perm.mul_apply] using h1
        have h2' : (ρ1 ⟨(p1 2).val, by omega⟩).val = (ρ2 ⟨(p2 2).val, by omega⟩).val := by cases b1 <;> cases b2 <;> simpa [ρ1, ρ2, π1, π2, Equiv.Perm.mul_apply] using h2
        unfold mask3; rw [h0', h1', h2']
      rw [hm1, hm2] at hleft; exact hleft
    
    let L := (e33HalfSplits.map (fun (a,b,c,_,_,_) => mask3 a b c)) ++ (e33HalfSplits.map (fun (_,_,_,d,e,f) => mask3 d e f))
    have hLlen : L.length = 20 := by simp [L, e33HalfSplits_len]
    have hi1_lt : i1.val < 10 := e33HalfSplits_len ▸ i1.isLt
    have hi2_lt : i2.val < 10 := e33HalfSplits_len ▸ i2.isLt
    let idx1 : Fin L.length := ⟨i1.val + (if b1 then 10 else 0), by cases b1 <;> simp only [hLlen, ↓reduceIte, Bool.false_eq_true] <;> omega⟩
    let idx2 : Fin L.length := ⟨i2.val + (if b2 then 10 else 0), by cases b2 <;> simp only [hLlen, ↓reduceIte, Bool.false_eq_true] <;> omega⟩
    have hget1 : L.get idx1 = mask3 (ρ1 0).val (ρ1 1).val (ρ1 2).val := by
      cases b1
      · simp [L, idx1, List.get_eq_getElem, List.getElem_append_left, e33HalfSplits_len, hi1_lt, ρ1, π1, apply6]
      · simp [L, idx1, List.get_eq_getElem, List.getElem_append_right, e33HalfSplits_len, ρ1, π1, swap33Perm, apply6]
    have hget2 : L.get idx2 = mask3 (ρ2 0).val (ρ2 1).val (ρ2 2).val := by
      cases b2
      · simp [L, idx2, List.get_eq_getElem, List.getElem_append_left, e33HalfSplits_len, hi2_lt, ρ2, π2, apply6]
      · simp [L, idx2, List.get_eq_getElem, List.getElem_append_right, e33HalfSplits_len, ρ2, π2, swap33Perm, apply6]
    have hidx_eq : idx1 = idx2 := (List.nodup_iff_injective_get.mp hnd) (hget1.trans (hmask.trans hget2.symm))
    have hval := congrArg Fin.val hidx_eq
    dsimp only [idx1, idx2] at hval
    have hb : b1 = b2 := by cases b1 <;> cases b2 <;> simp only [↓reduceIte, Bool.false_eq_true] at hval ⊢ <;> omega
    subst hb
    have hi : i1 = i2 := Fin.ext (by cases b1 <;> simp only [↓reduceIte, Bool.false_eq_true] at hval <;> omega)
    subst hi
    have hblk : block33Perm p1 q1 = block33Perm p2 q2 := mul_left_cancel heq
    have hp : p1 = p2 := by
      ext k; have hk := congrArg (fun ρ : Equiv.Perm (Fin 6) => (ρ ⟨k.val, by omega⟩).val) hblk
      simpa [block33Perm, k.isLt] using hk
    have hq : q1 = q2 := by
      ext k; have hk := congrArg (fun ρ : Equiv.Perm (Fin 6) => (ρ ⟨k.val + 3, by omega⟩).val) hblk
      have hge : ¬ (k.val + 3 < 3) := by omega
      simp only [block33Perm, Equiv.coe_fn_mk, hge, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta] at hk; omega
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext hp hq))
  rw [hpart, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hconst : ∀ g : Bool × Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3),
      F (perm6OfTuple (e33HalfSplits.get i) (List.all_eq_true.mp e33HalfSplits_valid _ (List.get_mem _ _)) *
          (if g.1 then swap33Perm else 1) * block33Perm g.2.1 g.2.2) =
      F (perm6OfTuple (e33HalfSplits.get i) (List.all_eq_true.mp e33HalfSplits_valid _ (List.get_mem _ _))) := by
    intro ⟨b, p, q⟩
    rw [hinv]
    cases b <;> simp [hswap]
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rfl


set_option maxRecDepth 4096 in
def lam43All : List (Nat × Nat × Nat × Nat × Nat × Nat) := lam43List_0 ++ lam43List_1
set_option maxRecDepth 4096 in
private theorem lam43All_len : lam43All.length = 60 := rfl
set_option maxRecDepth 4096 in
theorem lam43All_valid : lam43All.all isPerm6Tuple = true := rfl
set_option maxRecDepth 4096 in
private theorem lam43All_nodup :
    checkNodupNat (lam43All.map (fun (r,a,b,c,_,_) => r + 8 * mask3 a b c)) = true := rfl

set_option maxRecDepth 4096 in
theorem sum_perm6_by_lam43 (F : Equiv.Perm (Fin 6) → ℤ)
    (hinv : ∀ (π : Equiv.Perm (Fin 6)) (p : Equiv.Perm (Fin 3)) (q : Equiv.Perm (Fin 2)),
      F (π * block132Perm p q) = F π) :
    ∑ π : Equiv.Perm (Fin 6), F π =
      12 * ∑ i : Fin lam43All.length,
        F (perm6OfTuple (lam43All.get i) (List.all_eq_true.mp lam43All_valid _ (List.get_mem _ _))) := by
  have hpart :
      ∑ π : Equiv.Perm (Fin 6), F π =
      ∑ i : Fin lam43All.length, ∑ pq : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 2),
        F (perm6OfTuple (lam43All.get i) (List.all_eq_true.mp lam43All_valid _ (List.get_mem _ _)) * block132Perm pq.1 pq.2) := by
    refine sum_partition_list lam43All
      (fun i (pq : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 2)) =>
        perm6OfTuple (lam43All.get i) (List.all_eq_true.mp lam43All_valid _ (List.get_mem _ _)) * block132Perm pq.1 pq.2)
      ?_ (by simp [lam43All_len, Fintype.card_perm, Fintype.card_fin]; decide) F
    have hinj := get_injective_of_map_nodup lam43All (fun (r,a,b,c,_,_) => r + 8 * mask3 a b c) lam43All_nodup
    intro ⟨i1, p1, q1⟩ ⟨i2, p2, q2⟩ heq
    let π1 := perm6OfTuple (lam43All.get i1) (List.all_eq_true.mp lam43All_valid _ (List.get_mem _ _))
    let π2 := perm6OfTuple (lam43All.get i2) (List.all_eq_true.mp lam43All_valid _ (List.get_mem _ _))
    have h0 := congrArg (fun ρ : Equiv.Perm (Fin 6) => (ρ 0).val) heq
    have h1 := congrArg (fun ρ : Equiv.Perm (Fin 6) => (ρ 1).val) heq
    have h2 := congrArg (fun ρ : Equiv.Perm (Fin 6) => (ρ 2).val) heq
    have h3 := congrArg (fun ρ : Equiv.Perm (Fin 6) => (ρ 3).val) heq
    have hm1 := mask3_perm_inv (fun k : Fin 3 => π1 ⟨k.val + 1, by omega⟩) p1
    have hm2 := mask3_perm_inv (fun k : Fin 3 => π2 ⟨k.val + 1, by omega⟩) p2
    have hkey : (lam43All.get i1).1 + 8 * mask3 (lam43All.get i1).2.1 (lam43All.get i1).2.2.1 (lam43All.get i1).2.2.2.1 =
        (lam43All.get i2).1 + 8 * mask3 (lam43All.get i2).2.1 (lam43All.get i2).2.2.1 (lam43All.get i2).2.2.2.1 := by
      have hr : (π1 0).val = (π2 0).val := by simp only [Equiv.Perm.mul_apply, block132Perm, Equiv.coe_fn_mk, Fin.val_zero, ↓reduceIte] at h0; exact h0
      have hleft : mask3 (π1 ⟨(p1 0).val + 1, by omega⟩).val (π1 ⟨(p1 1).val + 1, by omega⟩).val (π1 ⟨(p1 2).val + 1, by omega⟩).val =
          mask3 (π2 ⟨(p2 0).val + 1, by omega⟩).val (π2 ⟨(p2 1).val + 1, by omega⟩).val (π2 ⟨(p2 2).val + 1, by omega⟩).val := by
        simp only [Equiv.Perm.mul_apply, block132Perm, Equiv.coe_fn_mk] at h1 h2 h3
        unfold mask3; exact congrArg₂ (fun a b => a + b) (congrArg₂ (fun a b => pow2_6 a + pow2_6 b) h1 h2) (congrArg pow2_6 h3)
      rw [hm1, hm2] at hleft
      simpa [π1, π2, apply6] using congrArg₂ (fun a b => a + 8 * b) hr hleft
    have hi : i1 = i2 := hinj hkey
    subst hi
    have hblk : block132Perm p1 q1 = block132Perm p2 q2 := mul_left_cancel heq
    have hp : p1 = p2 := by
      ext k; have hk := congrArg (fun ρ : Equiv.Perm (Fin 6) => (ρ ⟨k.val + 1, by omega⟩).val) hblk
      have hne : k.val + 1 ≠ 0 := by omega
      have hlt : k.val + 1 < 4 := by omega
      simp only [block132Perm, Equiv.coe_fn_mk, hne, hlt, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta] at hk; omega
    have hq : q1 = q2 := by
      ext k; have hk := congrArg (fun ρ : Equiv.Perm (Fin 6) => (ρ ⟨k.val + 4, by omega⟩).val) hblk
      have hne : k.val + 4 ≠ 0 := by omega
      have hnl : ¬ (k.val + 4 < 4) := by omega
      simp only [block132Perm, Equiv.coe_fn_mk, hne, hnl, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta] at hk; omega
    exact Prod.ext rfl (Prod.ext hp hq)
  rw [hpart, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hconst : ∀ pq : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 2),
      F (perm6OfTuple (lam43All.get i) (List.all_eq_true.mp lam43All_valid _ (List.get_mem _ _)) * block132Perm pq.1 pq.2) =
      F (perm6OfTuple (lam43All.get i) (List.all_eq_true.mp lam43All_valid _ (List.get_mem _ _))) :=
    fun ⟨p, q⟩ => hinv _ p q
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rfl


set_option maxRecDepth 4096 in
def ord2Splits180 : List (Nat × Nat × Nat × Nat × Nat × Nat) :=
  ord2Pairs.flatMap (fun (r0, r1, x0, x1, x2, x3) =>
    [(r0, r1, x0, x1, x2, x3), (r0, r1, x2, x3, x0, x1),
     (r0, r1, x0, x2, x1, x3), (r0, r1, x1, x3, x0, x2),
     (r0, r1, x0, x3, x1, x2), (r0, r1, x1, x2, x0, x3)])
set_option maxRecDepth 4096 in
private theorem ord2Splits180_len : ord2Splits180.length = 180 := rfl
set_option maxRecDepth 4096 in
theorem ord2Splits180_valid : ord2Splits180.all isPerm6Tuple = true := rfl
set_option maxRecDepth 4096 in
private theorem ord2Splits180_nodup :
    checkNodupNat (ord2Splits180.map (fun (r0,r1,a,b,_,_) => r0 + 8 * (r1 + 8 * mask2 a b))) = true := rfl

set_option maxRecDepth 4096 in
theorem sum_perm6_by_ord2 (F : Equiv.Perm (Fin 6) → ℤ)
    (hinv : ∀ (π : Equiv.Perm (Fin 6)) (p q : Equiv.Perm (Fin 2)), F (π * block222Perm p q) = F π) :
    ∑ π : Equiv.Perm (Fin 6), F π =
      4 * ∑ i : Fin ord2Splits180.length,
        F (perm6OfTuple (ord2Splits180.get i) (List.all_eq_true.mp ord2Splits180_valid _ (List.get_mem _ _))) := by
  have hpart :
      ∑ π : Equiv.Perm (Fin 6), F π =
      ∑ i : Fin ord2Splits180.length, ∑ pq : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2),
        F (perm6OfTuple (ord2Splits180.get i) (List.all_eq_true.mp ord2Splits180_valid _ (List.get_mem _ _)) * block222Perm pq.1 pq.2) := by
    refine sum_partition_list ord2Splits180
      (fun i (pq : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2)) =>
        perm6OfTuple (ord2Splits180.get i) (List.all_eq_true.mp ord2Splits180_valid _ (List.get_mem _ _)) * block222Perm pq.1 pq.2)
      ?_ (by simp [ord2Splits180_len, Fintype.card_perm, Fintype.card_fin]; decide) F
    have hinj := get_injective_of_map_nodup ord2Splits180
      (fun (r0,r1,a,b,_,_) => r0 + 8 * (r1 + 8 * mask2 a b)) ord2Splits180_nodup
    intro ⟨i1, p1, q1⟩ ⟨i2, p2, q2⟩ heq
    let π1 := perm6OfTuple (ord2Splits180.get i1) (List.all_eq_true.mp ord2Splits180_valid _ (List.get_mem _ _))
    let π2 := perm6OfTuple (ord2Splits180.get i2) (List.all_eq_true.mp ord2Splits180_valid _ (List.get_mem _ _))
    have h0 := congrArg (fun ρ : Equiv.Perm (Fin 6) => (ρ 0).val) heq
    have h1 := congrArg (fun ρ : Equiv.Perm (Fin 6) => (ρ 1).val) heq
    have h2 := congrArg (fun ρ : Equiv.Perm (Fin 6) => (ρ 2).val) heq
    have h3 := congrArg (fun ρ : Equiv.Perm (Fin 6) => (ρ 3).val) heq
    have hm1 := mask2_perm_inv (fun k : Fin 2 => π1 ⟨k.val + 2, by omega⟩) p1
    have hm2 := mask2_perm_inv (fun k : Fin 2 => π2 ⟨k.val + 2, by omega⟩) p2
    have hkey : (ord2Splits180.get i1).1 + 8 * ((ord2Splits180.get i1).2.1 + 8 * mask2 (ord2Splits180.get i1).2.2.1 (ord2Splits180.get i1).2.2.2.1) =
        (ord2Splits180.get i2).1 + 8 * ((ord2Splits180.get i2).2.1 + 8 * mask2 (ord2Splits180.get i2).2.2.1 (ord2Splits180.get i2).2.2.2.1) := by
      have hr0 : (π1 0).val = (π2 0).val := by simp only [Equiv.Perm.mul_apply, block222Perm, Equiv.coe_fn_mk, Fin.val_zero, show (0 : Nat) < 2 by decide] at h0; exact h0
      have hr1 : (π1 1).val = (π2 1).val := by simp only [Equiv.Perm.mul_apply, block222Perm, Equiv.coe_fn_mk, Fin.val_one, show (1 : Nat) < 2 by decide] at h1; exact h1
      have hleft : mask2 (π1 ⟨(p1 0).val + 2, by omega⟩).val (π1 ⟨(p1 1).val + 2, by omega⟩).val =
          mask2 (π2 ⟨(p2 0).val + 2, by omega⟩).val (π2 ⟨(p2 1).val + 2, by omega⟩).val := by
        simp only [Equiv.Perm.mul_apply, block222Perm, Equiv.coe_fn_mk] at h2 h3
        unfold mask2; exact congrArg₂ (fun a b => pow2_6 a + pow2_6 b) h2 h3
      rw [hm1, hm2] at hleft
      simpa [π1, π2, apply6] using congrArg₂ (fun a b => a + 8 * b) hr0 (congrArg₂ (fun a b => a + 8 * b) hr1 hleft)
    have hi : i1 = i2 := hinj hkey
    subst hi
    have hblk : block222Perm p1 q1 = block222Perm p2 q2 := mul_left_cancel heq
    have hp : p1 = p2 := by
      ext k; have hk := congrArg (fun ρ : Equiv.Perm (Fin 6) => (ρ ⟨k.val + 2, by omega⟩).val) hblk
      have hn2 : ¬ (k.val + 2 < 2) := by omega
      have hl4 : k.val + 2 < 4 := by omega
      simp only [block222Perm, Equiv.coe_fn_mk, hn2, hl4, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta] at hk; omega
    have hq : q1 = q2 := by
      ext k; have hk := congrArg (fun ρ : Equiv.Perm (Fin 6) => (ρ ⟨k.val + 4, by omega⟩).val) hblk
      have hn2 : ¬ (k.val + 4 < 2) := by omega
      have hn4 : ¬ (k.val + 4 < 4) := by omega
      simp only [block222Perm, Equiv.coe_fn_mk, hn2, hn4, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta] at hk; omega
    exact Prod.ext rfl (Prod.ext hp hq)
  rw [hpart, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hconst : ∀ pq : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2),
      F (perm6OfTuple (ord2Splits180.get i) (List.all_eq_true.mp ord2Splits180_valid _ (List.get_mem _ _)) * block222Perm pq.1 pq.2) =
      F (perm6OfTuple (ord2Splits180.get i) (List.all_eq_true.mp ord2Splits180_valid _ (List.get_mem _ _))) :=
    fun ⟨p, q⟩ => hinv _ p q
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rfl


set_option maxRecDepth 4096 in
private theorem sub4Splits_len : sub4Splits.length = 15 := rfl
set_option maxRecDepth 4096 in
theorem sub4Splits_valid : sub4Splits.all isPerm6Tuple = true := rfl
set_option maxRecDepth 4096 in
private theorem sub4Splits_nodup :
    checkNodupNat (sub4Splits.map (fun (a,b,c,d,_,_) => mask4 a b c d)) = true := rfl

set_option maxRecDepth 4096 in
theorem sum_perm6_by_sub4 (F : Equiv.Perm (Fin 6) → ℤ) :
    ∑ π : Equiv.Perm (Fin 6), F π =
      ∑ i : Fin sub4Splits.length, ∑ pq : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 2),
        F (perm6OfTuple (sub4Splits.get i) (List.all_eq_true.mp sub4Splits_valid _ (List.get_mem _ _)) * block42Perm pq.1 pq.2) := by
  refine sum_partition_list sub4Splits
    (fun i (pq : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 2)) =>
      perm6OfTuple (sub4Splits.get i) (List.all_eq_true.mp sub4Splits_valid _ (List.get_mem _ _)) * block42Perm pq.1 pq.2)
    ?_ (by simp [sub4Splits_len, Fintype.card_perm, Fintype.card_fin]; decide) F
  have hinj := get_injective_of_map_nodup sub4Splits (fun (a,b,c,d,_,_) => mask4 a b c d) sub4Splits_nodup
  intro ⟨i1, p1, q1⟩ ⟨i2, p2, q2⟩ heq
  let π1 := perm6OfTuple (sub4Splits.get i1) (List.all_eq_true.mp sub4Splits_valid _ (List.get_mem _ _))
  let π2 := perm6OfTuple (sub4Splits.get i2) (List.all_eq_true.mp sub4Splits_valid _ (List.get_mem _ _))
  have h0 := congrArg (fun ρ : Equiv.Perm (Fin 6) => (ρ 0).val) heq
  have h1 := congrArg (fun ρ : Equiv.Perm (Fin 6) => (ρ 1).val) heq
  have h2 := congrArg (fun ρ : Equiv.Perm (Fin 6) => (ρ 2).val) heq
  have h3 := congrArg (fun ρ : Equiv.Perm (Fin 6) => (ρ 3).val) heq
  have hm1 := mask4_perm_inv (fun k : Fin 4 => π1 ⟨k.val, by omega⟩) p1
  have hm2 := mask4_perm_inv (fun k : Fin 4 => π2 ⟨k.val, by omega⟩) p2
  have hmask : mask4 (sub4Splits.get i1).1 (sub4Splits.get i1).2.1 (sub4Splits.get i1).2.2.1 (sub4Splits.get i1).2.2.2.1 =
      mask4 (sub4Splits.get i2).1 (sub4Splits.get i2).2.1 (sub4Splits.get i2).2.2.1 (sub4Splits.get i2).2.2.2.1 := by
    have hleft : mask4 (π1 ⟨(p1 0).val, by omega⟩).val (π1 ⟨(p1 1).val, by omega⟩).val
        (π1 ⟨(p1 2).val, by omega⟩).val (π1 ⟨(p1 3).val, by omega⟩).val =
        mask4 (π2 ⟨(p2 0).val, by omega⟩).val (π2 ⟨(p2 1).val, by omega⟩).val
        (π2 ⟨(p2 2).val, by omega⟩).val (π2 ⟨(p2 3).val, by omega⟩).val := by
      simp only [Equiv.Perm.mul_apply, block42Perm, Equiv.coe_fn_mk] at h0 h1 h2 h3
      unfold mask4; exact congrArg₂ (fun a b => a + b)
        (congrArg₂ (fun a b => a + b) (congrArg₂ (fun a b => pow2_6 a + pow2_6 b) h0 h1) (congrArg pow2_6 h2))
        (congrArg pow2_6 h3)
    rw [hm1, hm2] at hleft
    simpa [π1, π2, apply6] using hleft
  have hi : i1 = i2 := hinj hmask
  subst hi
  have hblk : block42Perm p1 q1 = block42Perm p2 q2 := mul_left_cancel heq
  have hp : p1 = p2 := by
    ext k; have hk := congrArg (fun ρ : Equiv.Perm (Fin 6) => (ρ ⟨k.val, by omega⟩).val) hblk
    simpa [block42Perm, k.isLt] using hk
  have hq : q1 = q2 := by
    ext k; have hk := congrArg (fun ρ : Equiv.Perm (Fin 6) => (ρ ⟨k.val + 4, by omega⟩).val) hblk
    have hge : ¬ (k.val + 4 < 4) := by omega
    simp only [block42Perm, Equiv.coe_fn_mk, hge, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta] at hk; omega
  exact Prod.ext rfl (Prod.ext hp hq)

end FivePartitions

end HknPort.CH96a
