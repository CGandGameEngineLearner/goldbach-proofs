import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.CertBridgeEval1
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

section Code4Decoders

private theorem bit6_row0 (b1 b2 b3 : Bool) (j : Fin 4) :
    bit6 ((if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0)) j.val =
      ![false, b1, b2, b3] j := by
  revert b1 b2 b3 j; decide

private theorem bit6_row1 (b0 b2 b3 : Bool) (j : Fin 4) :
    bit6 ((if b0 then 1 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0)) j.val =
      ![b0, false, b2, b3] j := by
  revert b0 b2 b3 j; decide

private theorem bit6_row2 (b0 b1 b3 : Bool) (j : Fin 4) :
    bit6 ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b3 then 8 else 0)) j.val =
      ![b0, b1, false, b3] j := by
  revert b0 b1 b3 j; decide

private theorem bit6_row3 (b0 b1 b2 : Bool) (j : Fin 4) :
    bit6 ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0)) j.val =
      ![b0, b1, b2, false] j := by
  revert b0 b1 b2 j; decide

private theorem g6_hirr (h : G6)
    (hasymm : ∀ u v : Fin 6, h.edge u.val v.val = true → h.edge v.val u.val = false)
    (x : Fin 6) : h.edge x.val x.val = false := by
  cases hx : h.edge x.val x.val
  · rfl
  · exact absurd (hasymm x x hx) (by simp [hx])

private theorem g6_trit_eq1 (h : G6)
    (x y : Fin 6) : (h.trit x.val y.val == 1) = h.edge x.val y.val := by
  unfold G6.trit pairTrit
  cases hxy : h.edge x.val y.val
  · cases hyx : h.edge y.val x.val <;> rfl
  · simp

private theorem g6_trit_eq2 (h : G6)
    (hasymm : ∀ u v : Fin 6, h.edge u.val v.val = true → h.edge v.val u.val = false)
    (x y : Fin 6) : (h.trit x.val y.val == 2) = h.edge y.val x.val := by
  unfold G6.trit pairTrit
  cases hxy : h.edge x.val y.val
  · cases hyx : h.edge y.val x.val <;> rfl
  · simp [hasymm x y hxy]

 
theorem g6OfCode4_edge (h : G6)
    (hasymm : ∀ u v : Fin 6, h.edge u.val v.val = true → h.edge v.val u.val = false)
    (a b c d : Fin 6) :
    ∀ u v : Fin 4, (g6OfCode4 (h.code4 a.val b.val c.val d.val)).edge u.val v.val =
      h.edge (![a, b, c, d] u).val (![a, b, c, d] v).val := by
  let c4 := h.code4 a.val b.val c.val d.val
  have htr :
      c4 % 3 = h.trit a.val b.val ∧
      (c4 / 3) % 3 = h.trit a.val c.val ∧
      (c4 / 3 / 3) % 3 = h.trit a.val d.val ∧
      (c4 / 3 / 3 / 3) % 3 = h.trit b.val c.val ∧
      (c4 / 3 / 3 / 3 / 3) % 3 = h.trit b.val d.val ∧
      (c4 / 3 / 3 / 3 / 3 / 3) % 3 = h.trit c.val d.val := by
    dsimp only [c4]; unfold G6.code4
    have hadd : ∀ x y : Nat, x.add y = x + y := fun _ _ => rfl
    have hmul : ∀ x y : Nat, x.mul y = x * y := fun _ _ => rfl
    simp only [hadd, hmul]
    have := g6_trit_lt_three h a.val b.val; have := g6_trit_lt_three h a.val c.val
    have := g6_trit_lt_three h a.val d.val; have := g6_trit_lt_three h b.val c.val
    have := g6_trit_lt_three h b.val d.val; have := g6_trit_lt_three h c.val d.val
    omega
  intro u v
  fin_cases u
  · change bit6 ((if c4 % 3 == 1 then 2 else 0) + (if (c4 / 3) % 3 == 1 then 4 else 0) + (if (c4 / 3 / 3) % 3 == 1 then 8 else 0)) v.val = _
    rw [bit6_row0 _ _ _ v, htr.1, htr.2.1, htr.2.2.1,
      g6_trit_eq1 h a b, g6_trit_eq1 h a c, g6_trit_eq1 h a d]
    fin_cases v <;> simp [g6_hirr h hasymm]
  · change bit6 ((if c4 % 3 == 2 then 1 else 0) + (if (c4 / 3 / 3 / 3) % 3 == 1 then 4 else 0) + (if (c4 / 3 / 3 / 3 / 3) % 3 == 1 then 8 else 0)) v.val = _
    rw [bit6_row1 _ _ _ v, htr.1, htr.2.2.2.1, htr.2.2.2.2.1,
      g6_trit_eq2 h hasymm a b, g6_trit_eq1 h b c, g6_trit_eq1 h b d]
    fin_cases v <;> simp [g6_hirr h hasymm]
  · change bit6 ((if (c4 / 3) % 3 == 2 then 1 else 0) + (if (c4 / 3 / 3 / 3) % 3 == 2 then 2 else 0) + (if (c4 / 3 / 3 / 3 / 3 / 3) % 3 == 1 then 8 else 0)) v.val = _
    rw [bit6_row2 _ _ _ v, htr.2.1, htr.2.2.2.1, htr.2.2.2.2.2,
      g6_trit_eq2 h hasymm a c, g6_trit_eq2 h hasymm b c, g6_trit_eq1 h c d]
    fin_cases v <;> simp [g6_hirr h hasymm]
  · change bit6 ((if (c4 / 3 / 3) % 3 == 2 then 1 else 0) + (if (c4 / 3 / 3 / 3 / 3) % 3 == 2 then 2 else 0) + (if (c4 / 3 / 3 / 3 / 3 / 3) % 3 == 2 then 4 else 0)) v.val = _
    rw [bit6_row3 _ _ _ v, htr.2.2.1, htr.2.2.2.2.1, htr.2.2.2.2.2,
      g6_trit_eq2 h hasymm a d, g6_trit_eq2 h hasymm b d, g6_trit_eq2 h hasymm c d]
    fin_cases v <;> simp [g6_hirr h hasymm]

 
theorem g6OfCode4_2_edge (h : G6)
    (hasymm : ∀ u v : Fin 6, h.edge u.val v.val = true → h.edge v.val u.val = false)
    (r0 r1 a b : Fin 6) (rt : Nat) (hrt : h.trit r0.val r1.val = rt) :
    ∀ u v : Fin 4, (g6OfCode4_2 rt (h.code4_2 r0.val r1.val a.val b.val)).edge u.val v.val =
      h.edge (![r0, r1, a, b] u).val (![r0, r1, a, b] v).val := by
  let c := h.code4_2 r0.val r1.val a.val b.val
  have htr :
      c % 3 = h.trit r0.val a.val ∧
      (c / 3) % 3 = h.trit r0.val b.val ∧
      (c / 3 / 3) % 3 = h.trit r1.val a.val ∧
      (c / 3 / 3 / 3) % 3 = h.trit r1.val b.val ∧
      (c / 3 / 3 / 3 / 3) % 3 = h.trit a.val b.val := by
    dsimp only [c]; unfold G6.code4_2
    have hadd : ∀ x y : Nat, x.add y = x + y := fun _ _ => rfl
    have hmul : ∀ x y : Nat, x.mul y = x * y := fun _ _ => rfl
    simp only [hadd, hmul]
    have := g6_trit_lt_three h r0.val a.val; have := g6_trit_lt_three h r0.val b.val
    have := g6_trit_lt_three h r1.val a.val; have := g6_trit_lt_three h r1.val b.val
    have := g6_trit_lt_three h a.val b.val
    omega
  intro u v
  fin_cases u
  · change bit6 ((if rt == 1 then 2 else 0) + (if c % 3 == 1 then 4 else 0) + (if (c / 3) % 3 == 1 then 8 else 0)) v.val = _
    rw [bit6_row0 _ _ _ v, ← hrt, htr.1, htr.2.1,
      g6_trit_eq1 h r0 r1, g6_trit_eq1 h r0 a, g6_trit_eq1 h r0 b]
    fin_cases v <;> simp [g6_hirr h hasymm]
  · change bit6 ((if rt == 2 then 1 else 0) + (if (c / 3 / 3) % 3 == 1 then 4 else 0) + (if (c / 3 / 3 / 3) % 3 == 1 then 8 else 0)) v.val = _
    rw [bit6_row1 _ _ _ v, ← hrt, htr.2.2.1, htr.2.2.2.1,
      g6_trit_eq2 h hasymm r0 r1, g6_trit_eq1 h r1 a, g6_trit_eq1 h r1 b]
    fin_cases v <;> simp [g6_hirr h hasymm]
  · change bit6 ((if c % 3 == 2 then 1 else 0) + (if (c / 3 / 3) % 3 == 2 then 2 else 0) + (if (c / 3 / 3 / 3 / 3) % 3 == 1 then 8 else 0)) v.val = _
    rw [bit6_row2 _ _ _ v, htr.1, htr.2.2.1, htr.2.2.2.2,
      g6_trit_eq2 h hasymm r0 a, g6_trit_eq2 h hasymm r1 a, g6_trit_eq1 h a b]
    fin_cases v <;> simp [g6_hirr h hasymm]
  · change bit6 ((if (c / 3) % 3 == 2 then 1 else 0) + (if (c / 3 / 3 / 3) % 3 == 2 then 2 else 0) + (if (c / 3 / 3 / 3 / 3) % 3 == 2 then 4 else 0)) v.val = _
    rw [bit6_row3 _ _ _ v, htr.2.1, htr.2.2.2.1, htr.2.2.2.2,
      g6_trit_eq2 h hasymm r0 b, g6_trit_eq2 h hasymm r1 b, g6_trit_eq2 h hasymm a b]
    fin_cases v <;> simp [g6_hirr h hasymm]

end Code4Decoders

section Part2Lam4

 
def rawChiLam4 (m : ℕ) (H : Fin 6 → Fin 6 → Bool) : ℤ :=
  let g := G6.ofRel H
  if H 0 4 && H 0 5 && !H 4 5 && !H 5 4 then
    (m : ℤ) * ((R8Tree.get4 (0 : Nat) G2Lam4Tree (g.code4 0 1 2 3) : Nat) : ℤ)
  else 0

private theorem checkG2Lam4PermInvRange_sound {lo n : Nat} (h : checkG2Lam4PermInvRange lo n = true) :
    ∀ c, lo ≤ c → c < lo + n → isC3FreeSmall 4 (g6OfCode4 c) = true →
      ∀ q ∈ perms3, R8Tree.get4 0 G2Lam4Tree ((g6OfCode4 c).code4 0 (q.1 + 1) (q.2.1 + 1) (q.2.2 + 1)) =
        R8Tree.get4 0 G2Lam4Tree c := by
  unfold checkG2Lam4PermInvRange at h
  induction n generalizing lo with
  | zero => intro c hlo hhi; omega
  | succ k ih =>
    unfold checkG2Lam4PermInvRange.go at h
    simp only [Bool.and_eq_true] at h
    intro c hlo hhi hfree q hq
    by_cases heq : c = lo
    · subst heq
      have h1 := h.1
      simp only [hfree, ↓reduceIte] at h1
      exact beq_iff_eq.mp (List.all_eq_true.mp h1 q hq)
    · exact ih h.2 c (by omega) (by omega) hfree q hq

private theorem g2Lam4_perm_inv (h : G6)
    (hasymm : ∀ u v : Fin 6, h.edge u.val v.val = true → h.edge v.val u.val = false)
    (hc3 : ∀ u v w : Fin 6, h.edge u.val v.val = true → h.edge v.val w.val = true → h.edge w.val u.val = false)
    (r a b c : Fin 6) (p : Equiv.Perm (Fin 3)) :
    R8Tree.get4 0 G2Lam4Tree (h.code4 r.val (![a, b, c] (p 0)).val (![a, b, c] (p 1)).val (![a, b, c] (p 2)).val) =
      R8Tree.get4 0 G2Lam4Tree (h.code4 r.val a.val b.val c.val) := by
  have hlt := code4_lt h r.val a.val b.val c.val
  have hedge := g6OfCode4_edge h hasymm r a b c
  have hfree : isC3FreeSmall 4 (g6OfCode4 (h.code4 r.val a.val b.val c.val)) = true := by
    refine isC3FreeSmall_of_no_tri 4 _ fun i j k hi hj hk hij hjk => ?_
    rw [hedge ⟨i, hi⟩ ⟨j, hj⟩] at hij; rw [hedge ⟨j, hj⟩ ⟨k, hk⟩] at hjk; rw [hedge ⟨k, hk⟩ ⟨i, hi⟩]
    exact hc3 _ _ _ hij hjk
  have hcode_eq : (g6OfCode4 (h.code4 r.val a.val b.val c.val)).code4 0 ((p 0).val + 1) ((p 1).val + 1) ((p 2).val + 1) =
      h.code4 r.val (![a, b, c] (p 0)).val (![a, b, c] (p 1)).val (![a, b, c] (p 2)).val := by
    have htr : ∀ u v : Fin 4, (g6OfCode4 (h.code4 r.val a.val b.val c.val)).trit u.val v.val =
        h.trit (![r, a, b, c] u).val (![r, a, b, c] v).val := fun u v => by
      unfold G6.trit; rw [hedge u v, hedge v u]
    have hs : ∀ i : Fin 3, ![r, a, b, c] ⟨(p i).val + 1, by omega⟩ = ![a, b, c] (p i) := fun i => by
      have hsub : ∀ x : Fin 3, ![r, a, b, c] ⟨x.val + 1, by omega⟩ = ![a, b, c] x := fun x => by
        fin_cases x <;> rfl
      exact hsub (p i)
    let c4 := h.code4 r.val a.val b.val c.val
    change (g6OfCode4 c4).code4 (0 : Fin 4).val (⟨(p 0).val + 1, by omega⟩ : Fin 4).val
      (⟨(p 1).val + 1, by omega⟩ : Fin 4).val (⟨(p 2).val + 1, by omega⟩ : Fin 4).val = _
    unfold G6.code4
    rw [htr 0 ⟨(p 0).val + 1, by omega⟩, htr 0 ⟨(p 1).val + 1, by omega⟩, htr 0 ⟨(p 2).val + 1, by omega⟩,
        htr ⟨(p 0).val + 1, by omega⟩ ⟨(p 1).val + 1, by omega⟩,
        htr ⟨(p 0).val + 1, by omega⟩ ⟨(p 2).val + 1, by omega⟩,
        htr ⟨(p 1).val + 1, by omega⟩ ⟨(p 2).val + 1, by omega⟩,
        hs 0, hs 1, hs 2]
    rfl
  rw [← hcode_eq]
  have hmem := mem_perms3_of_perm p
  clear hedge hcode_eq
  generalize h.code4 r.val a.val b.val c.val = c4 at hlt hfree ⊢
  if h0 : c4 < 125 then
    exact checkG2Lam4PermInvRange_sound g2Lam4_perm_inv_0 c4 (by omega) h0 hfree ((p 0).val, (p 1).val, (p 2).val) hmem
  else if h1 : c4 < 250 then
    exact checkG2Lam4PermInvRange_sound g2Lam4_perm_inv_125 c4 (by omega) h1 hfree ((p 0).val, (p 1).val, (p 2).val) hmem
  else if h2 : c4 < 375 then
    exact checkG2Lam4PermInvRange_sound g2Lam4_perm_inv_250 c4 (by omega) h2 hfree ((p 0).val, (p 1).val, (p 2).val) hmem
  else if h3 : c4 < 500 then
    exact checkG2Lam4PermInvRange_sound g2Lam4_perm_inv_375 c4 (by omega) h3 hfree ((p 0).val, (p 1).val, (p 2).val) hmem
  else if h4 : c4 < 625 then
    exact checkG2Lam4PermInvRange_sound g2Lam4_perm_inv_500 c4 (by omega) h4 hfree ((p 0).val, (p 1).val, (p 2).val) hmem
  else
    exact checkG2Lam4PermInvRange_sound g2Lam4_perm_inv_625 c4 (by omega) (by omega) hfree ((p 0).val, (p 1).val, (p 2).val) hmem

 
theorem sym_chiLam4_eq (m d : ℕ) (h : G6)
    (hasymm : ∀ u v : Fin 6, h.edge u.val v.val = true → h.edge v.val u.val = false)
    (hc3 : ∀ u v w : Fin 6, h.edge u.val v.val = true → h.edge v.val w.val = true → h.edge w.val u.val = false) :
    let stepLam (st : ABVal) (q : Nat × Nat × Nat × Nat × Nat × Nat) : ABVal :=
      let (r, a, b, c, x, y) := q
      if h.edge r x && h.edge r y && !h.edge x y && !h.edge y x then
        st.addApos (12 * R8Tree.get4 0 G2Lam4Tree (h.code4 r a b c))
      else st
    ∑ π : Equiv.Perm (Fin 6), rawChiLam4 m (fun u v => h.toRel (π u) (π v)) =
      evalAB m d (lam43List_1.foldl stepLam (lam43List_0.foldl stepLam ABVal.zero)) := by
  intro stepLam
  have hfold : evalAB m d (lam43List_1.foldl stepLam (lam43List_0.foldl stepLam ABVal.zero)) =
      evalAB m d (lam43All.foldl stepLam ABVal.zero) := by
    rw [lam43All, List.foldl_append]
  rw [hfold]
  rw [sum_perm6_by_lam43 (fun π => rawChiLam4 m (fun u v => h.toRel (π u) (π v)))]
  · rw [evalAB_foldl m d stepLam (fun (r, a, b, c, x, y) =>
        if h.edge r x && h.edge r y && !h.edge x y && !h.edge y x then
          (m : ℤ) * ((12 * R8Tree.get4 0 G2Lam4Tree (h.code4 r a b c) : Nat) : ℤ)
        else 0)
      (fun st ⟨r, a, b, c, x, y⟩ => by
        dsimp only [stepLam]
        cases h.edge r x && h.edge r y && !h.edge x y && !h.edge y x <;> simp [evalAB_addApos])]
    rw [evalAB_zero, zero_add, ← sum_fin_length_eq_list_map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold rawChiLam4
    let π := perm6OfTuple (lam43All.get i) (List.all_eq_true.mp lam43All_valid _ (List.get_mem _ _))
    have hc4 : (G6.ofRel (fun u v => h.toRel (π u) (π v))).code4 0 1 2 3 =
        h.code4 (lam43All.get i).1 (lam43All.get i).2.1 (lam43All.get i).2.2.1 (lam43All.get i).2.2.2.1 := by
      simpa [π, perm6OfTuple_val, apply6] using ofRel_perm_code4 h π 0 1 2 3
    have h04 : h.toRel (π 0) (π 4) = h.edge (lam43All.get i).1 (lam43All.get i).2.2.2.2.1 := by
      simp [π, G6.toRel, apply6]
    have h05 : h.toRel (π 0) (π 5) = h.edge (lam43All.get i).1 (lam43All.get i).2.2.2.2.2 := by
      simp [π, G6.toRel, apply6]
    have h45 : h.toRel (π 4) (π 5) = h.edge (lam43All.get i).2.2.2.2.1 (lam43All.get i).2.2.2.2.2 := by
      simp [π, G6.toRel, apply6]
    have h54 : h.toRel (π 5) (π 4) = h.edge (lam43All.get i).2.2.2.2.2 (lam43All.get i).2.2.2.2.1 := by
      simp [π, G6.toRel, apply6]
    dsimp only [π] at hc4 h04 h05 h45 h54
    dsimp only
    simp only [hc4, h04, h05, h45, h54]
    split_ifs <;> first | (push_cast; ring) | rfl
  · 
    intro π p q
    unfold rawChiLam4; dsimp only
    have hc4 : (G6.ofRel (fun u v => h.toRel ((π * block132Perm p q) u) ((π * block132Perm p q) v))).code4 0 1 2 3 =
        h.code4 ((π * block132Perm p q) 0).val ((π * block132Perm p q) 1).val
                ((π * block132Perm p q) 2).val ((π * block132Perm p q) 3).val :=
      ofRel_perm_code4 h (π * block132Perm p q) 0 1 2 3
    have hc4' : (G6.ofRel (fun u v => h.toRel (π u) (π v))).code4 0 1 2 3 =
        h.code4 (π 0).val (π 1).val (π 2).val (π 3).val :=
      ofRel_perm_code4 h π 0 1 2 3
    rw [hc4, hc4']
    have hr : (π * block132Perm p q) 0 = π 0 := by simp [Equiv.Perm.mul_apply, block132Perm]
    have h1 : ![π 1, π 2, π 3] (p 0) = (π * block132Perm p q) 1 := by
      generalize h' : p 0 = x; fin_cases x <;> simp [Equiv.Perm.mul_apply, block132Perm, h']
    have h2 : ![π 1, π 2, π 3] (p 1) = (π * block132Perm p q) 2 := by
      generalize h' : p 1 = x; fin_cases x <;> simp [Equiv.Perm.mul_apply, block132Perm, h']
    have h3 : ![π 1, π 2, π 3] (p 2) = (π * block132Perm p q) 3 := by
      generalize h' : p 2 = x; fin_cases x <;> simp [Equiv.Perm.mul_apply, block132Perm, h']
    have hval : R8Tree.get4 0 G2Lam4Tree (h.code4 ((π * block132Perm p q) 0).val ((π * block132Perm p q) 1).val
        ((π * block132Perm p q) 2).val ((π * block132Perm p q) 3).val) =
        R8Tree.get4 0 G2Lam4Tree (h.code4 (π 0).val (π 1).val (π 2).val (π 3).val) := by
      rw [congrArg Fin.val hr, ← congrArg Fin.val h1, ← congrArg Fin.val h2, ← congrArg Fin.val h3]
      exact g2Lam4_perm_inv h hasymm hc3 (π 0) (π 1) (π 2) (π 3) p
    have hq_cases : (q 0 = 0 ∧ q 1 = 1) ∨ (q 0 = 1 ∧ q 1 = 0) := by
      generalize h0 : q 0 = x; generalize h1' : q 1 = y
      have hne : x ≠ y := fun heq => by have := q.injective (h0.trans (heq.trans h1'.symm)); simp at this
      fin_cases x <;> fin_cases y <;> simp_all
    have hcond :
        (h.toRel ((π * block132Perm p q) 0) ((π * block132Perm p q) 4) &&
         h.toRel ((π * block132Perm p q) 0) ((π * block132Perm p q) 5) &&
         !h.toRel ((π * block132Perm p q) 4) ((π * block132Perm p q) 5) &&
         !h.toRel ((π * block132Perm p q) 5) ((π * block132Perm p q) 4)) =
        (h.toRel (π 0) (π 4) && h.toRel (π 0) (π 5) && !h.toRel (π 4) (π 5) && !h.toRel (π 5) (π 4)) := by
      rcases hq_cases with ⟨hq0, hq1⟩ | ⟨hq0, hq1⟩
      · have h4 : (π * block132Perm p q) 4 = π 4 := by simp [Equiv.Perm.mul_apply, block132Perm, hq0]
        have h5 : (π * block132Perm p q) 5 = π 5 := by simp [Equiv.Perm.mul_apply, block132Perm, hq1]
        rw [hr, h4, h5]
      · have h4 : (π * block132Perm p q) 4 = π 5 := by simp [Equiv.Perm.mul_apply, block132Perm, hq0]
        have h5 : (π * block132Perm p q) 5 = π 4 := by simp [Equiv.Perm.mul_apply, block132Perm, hq1]
        rw [hr, h4, h5]
        cases h.toRel (π 0) (π 4) <;> cases h.toRel (π 0) (π 5) <;>
        cases h.toRel (π 4) (π 5) <;> cases h.toRel (π 5) (π 4) <;> rfl
    rw [hcond, hval]

end Part2Lam4

section Part3BetaNe

 
def rawChiBeta4 (m : ℕ) (H : Fin 6 → Fin 6 → Bool) : ℤ :=
  let g := G6.ofRel H
  if H 1 0 && H 0 4 && H 0 5 && H 1 4 && H 1 5 && !H 4 5 && !H 5 4 then
    (m : ℤ) * ((R8Tree.get3 (0 : Nat) G2Beta4Tree (R8Tree.get3 0 F4BetaIdxTree (g.code4_2 0 1 2 3)) : Nat) : ℤ)
  else 0

private theorem checkF4_2SwapInv_sound {rt : Nat} {tr : R8Tree Nat} (h : checkF4_2SwapInv rt tr = true) :
    ∀ c < 243, isC3FreeSmall 4 (g6OfCode4_2 rt c) = true →
      R8Tree.get3 0 tr ((g6OfCode4_2 rt c).code4_2 0 1 3 2) = R8Tree.get3 0 tr c := by
  unfold checkF4_2SwapInv at h
  have hgo : ∀ k, checkF4_2SwapInv.go rt tr k = true → ∀ c < k, isC3FreeSmall 4 (g6OfCode4_2 rt c) = true →
      R8Tree.get3 0 tr ((g6OfCode4_2 rt c).code4_2 0 1 3 2) = R8Tree.get3 0 tr c := by
    intro k; induction k with
    | zero => intro _ c hc; omega
    | succ m ih =>
      intro hm c hc hf
      unfold checkF4_2SwapInv.go at hm; simp only [Bool.and_eq_true] at hm
      by_cases heq : c = m
      · subst heq; have h1 := hm.1; simp only [hf, ↓reduceIte] at h1; exact beq_iff_eq.mp h1
      · exact ih hm.2 c (by omega) hf
  exact hgo 243 h

private theorem f4_2_swap_inv (h : G6)
    (hasymm : ∀ u v : Fin 6, h.edge u.val v.val = true → h.edge v.val u.val = false)
    (hc3 : ∀ u v w : Fin 6, h.edge u.val v.val = true → h.edge v.val w.val = true → h.edge w.val u.val = false)
    (r0 r1 a b : Fin 6) (rt : Nat) (hrt : h.trit r0.val r1.val = rt)
    (tr : R8Tree Nat) (hok : checkF4_2SwapInv rt tr = true) :
    R8Tree.get3 0 tr (h.code4_2 r0.val r1.val b.val a.val) =
      R8Tree.get3 0 tr (h.code4_2 r0.val r1.val a.val b.val) := by
  have hedge := g6OfCode4_2_edge h hasymm r0 r1 a b rt hrt
  have hfree : isC3FreeSmall 4 (g6OfCode4_2 rt (h.code4_2 r0.val r1.val a.val b.val)) = true := by
    refine isC3FreeSmall_of_no_tri 4 _ fun i j k hi hj hk hij hjk => ?_
    rw [hedge ⟨i, hi⟩ ⟨j, hj⟩] at hij; rw [hedge ⟨j, hj⟩ ⟨k, hk⟩] at hjk; rw [hedge ⟨k, hk⟩ ⟨i, hi⟩]
    exact hc3 _ _ _ hij hjk
  have hcode : (g6OfCode4_2 rt (h.code4_2 r0.val r1.val a.val b.val)).code4_2 0 1 3 2 =
      h.code4_2 r0.val r1.val b.val a.val := by
    have htr : ∀ u v : Fin 4, (g6OfCode4_2 rt (h.code4_2 r0.val r1.val a.val b.val)).trit u.val v.val =
        h.trit (![r0, r1, a, b] u).val (![r0, r1, a, b] v).val := fun u v => by
      unfold G6.trit; rw [hedge u v, hedge v u]
    let c := h.code4_2 r0.val r1.val a.val b.val
    change (g6OfCode4_2 rt c).code4_2 (0 : Fin 4).val (1 : Fin 4).val (3 : Fin 4).val (2 : Fin 4).val = _
    unfold G6.code4_2
    rw [htr 0 3, htr 0 2, htr 1 3, htr 1 2, htr 3 2]
    rfl
  rw [← hcode]
  exact checkF4_2SwapInv_sound hok _ (code4_2_lt h r0.val r1.val a.val b.val) hfree

private theorem f4Beta_chibar_eq (h : G6)
    (hasymm : ∀ u v : Fin 6, h.edge u.val v.val = true → h.edge v.val u.val = false)
    (hc3 : ∀ u v w : Fin 6, h.edge u.val v.val = true → h.edge v.val w.val = true → h.edge w.val u.val = false)
    (r0 r1 a b : Fin 6) (h10 : h.edge r1.val r0.val = true) :
    (R8Tree.get3 0 F4BetaIdxTree (h.code4_2 r0.val r1.val a.val b.val) == idxChibarBeta) =
      (h.edge r0.val a.val && h.edge r0.val b.val && h.edge r1.val a.val && h.edge r1.val b.val &&
       !h.edge a.val b.val && !h.edge b.val a.val) := by
  have hrt : h.trit r0.val r1.val = 2 := by
    unfold G6.trit pairTrit; rw [hasymm r1 r0 h10, h10]; rfl
  have hedge := g6OfCode4_2_edge h hasymm r0 r1 a b 2 hrt
  have hfree : isC3FreeSmall 4 (g6OfCode4_2 2 (h.code4_2 r0.val r1.val a.val b.val)) = true := by
    refine isC3FreeSmall_of_no_tri 4 _ fun i j k hi hj hk hij hjk => ?_
    rw [hedge ⟨i, hi⟩ ⟨j, hj⟩] at hij; rw [hedge ⟨j, hj⟩ ⟨k, hk⟩] at hjk; rw [hedge ⟨k, hk⟩ ⟨i, hi⟩]
    exact hc3 _ _ _ hij hjk
  have hgo : ∀ k, checkF4BetaChibar.go k = true → ∀ c < k, isC3FreeSmall 4 (g6OfCode4_2 2 c) = true →
      (R8Tree.get3 0 F4BetaIdxTree c == idxChibarBeta) =
      ((g6OfCode4_2 2 c).edge 0 2 && (g6OfCode4_2 2 c).edge 0 3 &&
       (g6OfCode4_2 2 c).edge 1 2 && (g6OfCode4_2 2 c).edge 1 3 &&
       !(g6OfCode4_2 2 c).edge 2 3 && !(g6OfCode4_2 2 c).edge 3 2) := by
    intro k; induction k with
    | zero => intro _ c hc; omega
    | succ m ih =>
      intro hm c hc hf
      unfold checkF4BetaChibar.go at hm; simp only [Bool.and_eq_true] at hm
      by_cases heq : c = m
      · subst heq; have h1 := hm.1; simp only [hf, ↓reduceIte] at h1; exact beq_iff_eq.mp h1
      · exact ih hm.2 c (by omega) hf
  have hres := hgo 243 f4Beta_chibar_ok _ (code4_2_lt h r0.val r1.val a.val b.val) hfree
  rw [hres]
  have e02 : (g6OfCode4_2 2 (h.code4_2 r0.val r1.val a.val b.val)).edge 0 2 = h.edge r0.val a.val := hedge 0 2
  have e03 : (g6OfCode4_2 2 (h.code4_2 r0.val r1.val a.val b.val)).edge 0 3 = h.edge r0.val b.val := hedge 0 3
  have e12 : (g6OfCode4_2 2 (h.code4_2 r0.val r1.val a.val b.val)).edge 1 2 = h.edge r1.val a.val := hedge 1 2
  have e13 : (g6OfCode4_2 2 (h.code4_2 r0.val r1.val a.val b.val)).edge 1 3 = h.edge r1.val b.val := hedge 1 3
  have e23 : (g6OfCode4_2 2 (h.code4_2 r0.val r1.val a.val b.val)).edge 2 3 = h.edge a.val b.val := hedge 2 3
  have e32 : (g6OfCode4_2 2 (h.code4_2 r0.val r1.val a.val b.val)).edge 3 2 = h.edge b.val a.val := hedge 3 2
  rw [e02, e03, e12, e13, e23, e32]

private theorem evalAB_evalBetaNeSplit (m d : ℕ) (h : G6)
    (hasymm : ∀ u v : Fin 6, h.edge u.val v.val = true → h.edge v.val u.val = false)
    (hc3 : ∀ u v w : Fin 6, h.edge u.val v.val = true → h.edge v.val w.val = true → h.edge w.val u.val = false)
    (r0 r1 a b c d' : Fin 6) (isBeta : Bool) (hβ : isBeta = h.edge r1.val r0.val)
    (hne : isBeta = true ∨ h.edge r0.val r1.val = false) (st : ABVal) :
    evalAB m d (evalBetaNeSplit h r0.val r1.val a.val b.val c.val d'.val isBeta st) =
      evalAB m d st +
      4 * ((if h.edge r1.val r0.val then
              (m : ℤ) * (PSD.Qfn_beta44 (R8Tree.get3 0 F4BetaIdxTree (h.code4_2 r0.val r1.val a.val b.val))
                                        (R8Tree.get3 0 F4BetaIdxTree (h.code4_2 r0.val r1.val c.val d'.val))).toInt
            else if !h.edge r0.val r1.val then
              (m : ℤ) * (PSD.Qfn_ne44 (R8Tree.get3 0 F4NeIdxTree (h.code4_2 r0.val r1.val a.val b.val))
                                      (R8Tree.get3 0 F4NeIdxTree (h.code4_2 r0.val r1.val c.val d'.val))).toInt
            else 0) +
           (if h.edge r1.val r0.val && h.edge r0.val c.val && h.edge r0.val d'.val &&
               h.edge r1.val c.val && h.edge r1.val d'.val && !h.edge c.val d'.val && !h.edge d'.val c.val then
              (m : ℤ) * ((R8Tree.get3 (0 : Nat) G2Beta4Tree (R8Tree.get3 0 F4BetaIdxTree (h.code4_2 r0.val r1.val a.val b.val)) : Nat) : ℤ)
            else 0)) +
      4 * ((if h.edge r1.val r0.val then
              (m : ℤ) * (PSD.Qfn_beta44 (R8Tree.get3 0 F4BetaIdxTree (h.code4_2 r0.val r1.val c.val d'.val))
                                        (R8Tree.get3 0 F4BetaIdxTree (h.code4_2 r0.val r1.val a.val b.val))).toInt
            else if !h.edge r0.val r1.val then
              (m : ℤ) * (PSD.Qfn_ne44 (R8Tree.get3 0 F4NeIdxTree (h.code4_2 r0.val r1.val c.val d'.val))
                                      (R8Tree.get3 0 F4NeIdxTree (h.code4_2 r0.val r1.val a.val b.val))).toInt
            else 0) +
           (if h.edge r1.val r0.val && h.edge r0.val a.val && h.edge r0.val b.val &&
               h.edge r1.val a.val && h.edge r1.val b.val && !h.edge a.val b.val && !h.edge b.val a.val then
              (m : ℤ) * ((R8Tree.get3 (0 : Nat) G2Beta4Tree (R8Tree.get3 0 F4BetaIdxTree (h.code4_2 r0.val r1.val c.val d'.val)) : Nat) : ℤ)
            else 0)) := by
  have hltB : ∀ x, R8Tree.get3 0 F4BetaIdxTree x < 89 := fun x =>
    Nat.blt_eq.mp (R8Tree.get3_ok (p := fun v => Nat.blt v 89) (by decide) f4BetaIdx_lt x)
  have hltN : ∀ x, R8Tree.get3 0 F4NeIdxTree x < 109 := fun x =>
    Nat.blt_eq.mp (R8Tree.get3_ok (p := fun v => Nat.blt v 109) (by decide) f4NeIdx_lt x)
  subst hβ
  unfold evalBetaNeSplit
  cases h10 : h.edge r1.val r0.val
  · have h01 : h.edge r0.val r1.val = false := by rcases hne with h' | h'; simp [h10] at h'; exact h'
    simp only [h01, Bool.false_eq_true, Bool.false_and, Bool.not_false, ↓reduceIte, evalAB_addA, SVal.toInt_scale]
    have hsym := q_symm_of_vvt PSD.Q_eq_VVT_ne44
      ⟨_, hltN (h.code4_2 r0.val r1.val a.val b.val)⟩ ⟨_, hltN (h.code4_2 r0.val r1.val c.val d'.val)⟩
    dsimp only at hsym; rw [← hsym]; ring
  · simp only [↓reduceIte, Bool.true_and]
    have hsym := q_symm_of_vvt PSD.Q_eq_VVT_beta44
      ⟨_, hltB (h.code4_2 r0.val r1.val a.val b.val)⟩ ⟨_, hltB (h.code4_2 r0.val r1.val c.val d'.val)⟩
    dsimp only at hsym
    have hchi1 := f4Beta_chibar_eq h hasymm hc3 r0 r1 a b h10
    have hchi2 := f4Beta_chibar_eq h hasymm hc3 r0 r1 c d' h10
    rw [← hchi1, ← hchi2]
    cases (R8Tree.get3 0 F4BetaIdxTree (h.code4_2 r0.val r1.val a.val b.val) == idxChibarBeta) <;>
    cases (R8Tree.get3 0 F4BetaIdxTree (h.code4_2 r0.val r1.val c.val d'.val) == idxChibarBeta) <;>
    simp only [↓reduceIte, Bool.false_eq_true, evalAB_addApos, evalAB_addA, SVal.toInt_scale, Nat.cast_mul, Nat.cast_ofNat] <;>
    rw [← hsym] <;> ring

private theorem ord2Pairs_valid : ord2Pairs.all isPerm6Tuple = true := rfl

set_option maxHeartbeats 400000 in
 
theorem sym_betaNe44_and_chiBeta4_eq (m d : ℕ) (h : G6)
    (hasymm : ∀ u v : Fin 6, h.edge u.val v.val = true → h.edge v.val u.val = false)
    (hc3 : ∀ u v w : Fin 6, h.edge u.val v.val = true → h.edge v.val w.val = true → h.edge w.val u.val = false) :
    ∑ π : Equiv.Perm (Fin 6),
        (rawBetaNe44 m (fun u v => h.toRel (π u) (π v)) + rawChiBeta4 m (fun u v => h.toRel (π u) (π v))) =
      evalAB m d (ord2Pairs.foldl (fun st (r0, r1, x0, x1, x2, x3) =>
        let isBeta := h.edge r1 r0
        if isBeta || !h.edge r0 r1 then
          let st := evalBetaNeSplit h r0 r1 x0 x1 x2 x3 isBeta st
          let st := evalBetaNeSplit h r0 r1 x0 x2 x1 x3 isBeta st
          evalBetaNeSplit h r0 r1 x0 x3 x1 x2 isBeta st
        else st) ABVal.zero) := by
  let F : Equiv.Perm (Fin 6) → ℤ := fun π =>
    rawBetaNe44 m (fun u v => h.toRel (π u) (π v)) + rawChiBeta4 m (fun u v => h.toRel (π u) (π v))
  let G6T (t : Nat × Nat × Nat × Nat × Nat × Nat) : ℤ :=
    let (r0, r1, a, b, c, d') := t
    (if h.edge r1 r0 then
      (m : ℤ) * (PSD.Qfn_beta44 (R8Tree.get3 0 F4BetaIdxTree (h.code4_2 r0 r1 a b))
                                (R8Tree.get3 0 F4BetaIdxTree (h.code4_2 r0 r1 c d'))).toInt
     else if !h.edge r0 r1 then
      (m : ℤ) * (PSD.Qfn_ne44 (R8Tree.get3 0 F4NeIdxTree (h.code4_2 r0 r1 a b))
                              (R8Tree.get3 0 F4NeIdxTree (h.code4_2 r0 r1 c d'))).toInt
     else 0) +
    (if h.edge r1 r0 && h.edge r0 c && h.edge r0 d' && h.edge r1 c && h.edge r1 d' && !h.edge c d' && !h.edge d' c then
      (m : ℤ) * ((R8Tree.get3 (0 : Nat) G2Beta4Tree (R8Tree.get3 0 F4BetaIdxTree (h.code4_2 r0 r1 a b)) : Nat) : ℤ)
     else 0)
  have hF_tup : ∀ (t : Nat × Nat × Nat × Nat × Nat × Nat) (ht : isPerm6Tuple t = true),
      F (perm6OfTuple t ht) = G6T t := by
    intro ⟨r0, r1, a, b, c, d'⟩ ht
    dsimp only [F, G6T]; unfold rawBetaNe44 rawChiBeta4; dsimp only
    let π := perm6OfTuple (r0, r1, a, b, c, d') ht
    have h01 : h.toRel (π 0) (π 1) = h.edge r0 r1 := by simp [π, G6.toRel, apply6]
    have h10 : h.toRel (π 1) (π 0) = h.edge r1 r0 := by simp [π, G6.toRel, apply6]
    have h04 : h.toRel (π 0) (π 4) = h.edge r0 c := by simp [π, G6.toRel, apply6]
    have h05 : h.toRel (π 0) (π 5) = h.edge r0 d' := by simp [π, G6.toRel, apply6]
    have h14 : h.toRel (π 1) (π 4) = h.edge r1 c := by simp [π, G6.toRel, apply6]
    have h15 : h.toRel (π 1) (π 5) = h.edge r1 d' := by simp [π, G6.toRel, apply6]
    have h45 : h.toRel (π 4) (π 5) = h.edge c d' := by simp [π, G6.toRel, apply6]
    have h54 : h.toRel (π 5) (π 4) = h.edge d' c := by simp [π, G6.toRel, apply6]
    have hc1 : (G6.ofRel (fun u v => h.toRel (π u) (π v))).code4_2 0 1 2 3 = h.code4_2 r0 r1 a b := by
      simpa [π, perm6OfTuple_val, apply6] using ofRel_perm_code4_2 h π 0 1 2 3
    have hc2 : (G6.ofRel (fun u v => h.toRel (π u) (π v))).code4_2 0 1 4 5 = h.code4_2 r0 r1 c d' := by
      simpa [π, perm6OfTuple_val, apply6] using ofRel_perm_code4_2 h π 0 1 4 5
    dsimp only [π] at h01 h10 h04 h05 h14 h15 h45 h54 hc1 hc2
    simp only [h01, h10, h04, h05, h14, h15, h45, h54, hc1, hc2]
  have hpart : ∑ π : Equiv.Perm (Fin 6), F π = 4 * (ord2Splits180.map G6T).sum := by
    rw [sum_perm6_by_ord2 F]
    · rw [← sum_fin_length_eq_list_map_sum]
      exact congrArg (4 * ·) (Finset.sum_congr rfl fun i _ => hF_tup (ord2Splits180.get i) (List.all_eq_true.mp ord2Splits180_valid _ (List.get_mem _ _)))
    · intro π p q
      dsimp only [F]; unfold rawBetaNe44 rawChiBeta4; dsimp only
      have hc1 : (G6.ofRel (fun u v => h.toRel ((π * block222Perm p q) u) ((π * block222Perm p q) v))).code4_2 0 1 2 3 =
          h.code4_2 ((π * block222Perm p q) 0).val ((π * block222Perm p q) 1).val
                    ((π * block222Perm p q) 2).val ((π * block222Perm p q) 3).val :=
        ofRel_perm_code4_2 h (π * block222Perm p q) 0 1 2 3
      have hc2 : (G6.ofRel (fun u v => h.toRel ((π * block222Perm p q) u) ((π * block222Perm p q) v))).code4_2 0 1 4 5 =
          h.code4_2 ((π * block222Perm p q) 0).val ((π * block222Perm p q) 1).val
                    ((π * block222Perm p q) 4).val ((π * block222Perm p q) 5).val :=
        ofRel_perm_code4_2 h (π * block222Perm p q) 0 1 4 5
      have hc1' : (G6.ofRel (fun u v => h.toRel (π u) (π v))).code4_2 0 1 2 3 =
          h.code4_2 (π 0).val (π 1).val (π 2).val (π 3).val := ofRel_perm_code4_2 h π 0 1 2 3
      have hc2' : (G6.ofRel (fun u v => h.toRel (π u) (π v))).code4_2 0 1 4 5 =
          h.code4_2 (π 0).val (π 1).val (π 4).val (π 5).val := ofRel_perm_code4_2 h π 0 1 4 5
      rw [hc1, hc2, hc1', hc2']
      have hr0 : (π * block222Perm p q) 0 = π 0 := by simp [Equiv.Perm.mul_apply, block222Perm]
      have hr1 : (π * block222Perm p q) 1 = π 1 := by simp [Equiv.Perm.mul_apply, block222Perm]
      have hp_cases : (p 0 = 0 ∧ p 1 = 1) ∨ (p 0 = 1 ∧ p 1 = 0) := by
        generalize h0 : p 0 = x; generalize h1' : p 1 = y
        have hne : x ≠ y := fun heq => by have := p.injective (h0.trans (heq.trans h1'.symm)); simp at this
        fin_cases x <;> fin_cases y <;> simp_all
      have hq_cases : (q 0 = 0 ∧ q 1 = 1) ∨ (q 0 = 1 ∧ q 1 = 0) := by
        generalize h0 : q 0 = x; generalize h1' : q 1 = y
        have hne : x ≠ y := fun heq => by have := q.injective (h0.trans (heq.trans h1'.symm)); simp at this
        fin_cases x <;> fin_cases y <;> simp_all
      have hp23 : ((π * block222Perm p q) 2 = π 2 ∧ (π * block222Perm p q) 3 = π 3) ∨
          ((π * block222Perm p q) 2 = π 3 ∧ (π * block222Perm p q) 3 = π 2) := by
        rcases hp_cases with ⟨hp0, hp1⟩ | ⟨hp0, hp1⟩
        · exact Or.inl ⟨by simp [Equiv.Perm.mul_apply, block222Perm, hp0], by simp [Equiv.Perm.mul_apply, block222Perm, hp1]⟩
        · exact Or.inr ⟨by simp [Equiv.Perm.mul_apply, block222Perm, hp0], by simp [Equiv.Perm.mul_apply, block222Perm, hp1]⟩
      have hq45 : ((π * block222Perm p q) 4 = π 4 ∧ (π * block222Perm p q) 5 = π 5) ∨
          ((π * block222Perm p q) 4 = π 5 ∧ (π * block222Perm p q) 5 = π 4) := by
        rcases hq_cases with ⟨hq0, hq1⟩ | ⟨hq0, hq1⟩
        · exact Or.inl ⟨by simp [Equiv.Perm.mul_apply, block222Perm, hq0], by simp [Equiv.Perm.mul_apply, block222Perm, hq1]⟩
        · exact Or.inr ⟨by simp [Equiv.Perm.mul_apply, block222Perm, hq0], by simp [Equiv.Perm.mul_apply, block222Perm, hq1]⟩
      have hr0v := congrArg Fin.val hr0; have hr1v := congrArg Fin.val hr1
      simp only [hr0, hr1]
      have hchi_cond :
          (h.toRel (π 1) (π 0) && h.toRel (π 0) ((π * block222Perm p q) 4) && h.toRel (π 0) ((π * block222Perm p q) 5) &&
           h.toRel (π 1) ((π * block222Perm p q) 4) && h.toRel (π 1) ((π * block222Perm p q) 5) &&
           !h.toRel ((π * block222Perm p q) 4) ((π * block222Perm p q) 5) &&
           !h.toRel ((π * block222Perm p q) 5) ((π * block222Perm p q) 4)) =
          (h.toRel (π 1) (π 0) && h.toRel (π 0) (π 4) && h.toRel (π 0) (π 5) &&
           h.toRel (π 1) (π 4) && h.toRel (π 1) (π 5) && !h.toRel (π 4) (π 5) && !h.toRel (π 5) (π 4)) := by
        rcases hq45 with ⟨h4, h5⟩ | ⟨h4, h5⟩
        · rw [h4, h5]
        · rw [h4, h5]
          cases h.toRel (π 1) (π 0) <;> cases h.toRel (π 0) (π 4) <;> cases h.toRel (π 0) (π 5) <;>
          cases h.toRel (π 1) (π 4) <;> cases h.toRel (π 1) (π 5) <;>
          cases h.toRel (π 4) (π 5) <;> cases h.toRel (π 5) (π 4) <;> rfl
      rw [hchi_cond]
      by_cases h10t : h.toRel (π 1) (π 0) = true
      · simp only [h10t, ↓reduceIte, Bool.true_and]
        have hrt2 : h.trit (π 0).val (π 1).val = 2 := by
          unfold G6.trit pairTrit; simp only [G6.toRel] at h10t; rw [hasymm (π 1) (π 0) h10t, h10t]; rfl
        have hi1 : R8Tree.get3 0 F4BetaIdxTree (h.code4_2 (π 0).val (π 1).val ((π * block222Perm p q) 2).val ((π * block222Perm p q) 3).val) =
            R8Tree.get3 0 F4BetaIdxTree (h.code4_2 (π 0).val (π 1).val (π 2).val (π 3).val) := by
          rcases hp23 with ⟨h2, h3⟩ | ⟨h2, h3⟩
          · rw [h2, h3]
          · rw [h2, h3]; exact f4_2_swap_inv h hasymm hc3 (π 0) (π 1) (π 2) (π 3) 2 hrt2 F4BetaIdxTree f4BetaIdx_swap_inv_ok
        have hi2 : R8Tree.get3 0 F4BetaIdxTree (h.code4_2 (π 0).val (π 1).val ((π * block222Perm p q) 4).val ((π * block222Perm p q) 5).val) =
            R8Tree.get3 0 F4BetaIdxTree (h.code4_2 (π 0).val (π 1).val (π 4).val (π 5).val) := by
          rcases hq45 with ⟨h4, h5⟩ | ⟨h4, h5⟩
          · rw [h4, h5]
          · rw [h4, h5]; exact f4_2_swap_inv h hasymm hc3 (π 0) (π 1) (π 4) (π 5) 2 hrt2 F4BetaIdxTree f4BetaIdx_swap_inv_ok
        rw [hi1, hi2]
      · have h10 : h.toRel (π 1) (π 0) = false := Bool.eq_false_iff.mpr h10t
        simp only [h10, Bool.false_eq_true, Bool.false_and, ↓reduceIte, add_zero]
        by_cases h01t : h.toRel (π 0) (π 1) = true
        · simp [h01t]
        · have h01 : h.toRel (π 0) (π 1) = false := Bool.eq_false_iff.mpr h01t
          simp only [h01, Bool.not_false, ↓reduceIte]
          have hrt0 : h.trit (π 0).val (π 1).val = 0 := by
            unfold G6.trit pairTrit; simp only [G6.toRel] at h10 h01; rw [h01, h10]; rfl
          have hi1 : R8Tree.get3 0 F4NeIdxTree (h.code4_2 (π 0).val (π 1).val ((π * block222Perm p q) 2).val ((π * block222Perm p q) 3).val) =
              R8Tree.get3 0 F4NeIdxTree (h.code4_2 (π 0).val (π 1).val (π 2).val (π 3).val) := by
            rcases hp23 with ⟨h2, h3⟩ | ⟨h2, h3⟩
            · rw [h2, h3]
            · rw [h2, h3]; exact f4_2_swap_inv h hasymm hc3 (π 0) (π 1) (π 2) (π 3) 0 hrt0 F4NeIdxTree f4NeIdx_swap_inv_ok
          have hi2 : R8Tree.get3 0 F4NeIdxTree (h.code4_2 (π 0).val (π 1).val ((π * block222Perm p q) 4).val ((π * block222Perm p q) 5).val) =
              R8Tree.get3 0 F4NeIdxTree (h.code4_2 (π 0).val (π 1).val (π 4).val (π 5).val) := by
            rcases hq45 with ⟨h4, h5⟩ | ⟨h4, h5⟩
            · rw [h4, h5]
            · rw [h4, h5]; exact f4_2_swap_inv h hasymm hc3 (π 0) (π 1) (π 4) (π 5) 0 hrt0 F4NeIdxTree f4NeIdx_swap_inv_ok
          rw [hi1, hi2]
  change ∑ π, F π = _
  rw [hpart]
  have hfold_ord : ∀ (L : List (Nat × Nat × Nat × Nat × Nat × Nat)) (init : ABVal),
      L.all isPerm6Tuple = true →
      evalAB m d (L.foldl (fun st (r0, r1, x0, x1, x2, x3) =>
        let isBeta := h.edge r1 r0
        if isBeta || !h.edge r0 r1 then
          let st := evalBetaNeSplit h r0 r1 x0 x1 x2 x3 isBeta st
          let st := evalBetaNeSplit h r0 r1 x0 x2 x1 x3 isBeta st
          evalBetaNeSplit h r0 r1 x0 x3 x1 x2 isBeta st
        else st) init) =
      evalAB m d init + 4 * ((L.flatMap (fun (r0, r1, x0, x1, x2, x3) =>
        [(r0, r1, x0, x1, x2, x3), (r0, r1, x2, x3, x0, x1),
         (r0, r1, x0, x2, x1, x3), (r0, r1, x1, x3, x0, x2),
         (r0, r1, x0, x3, x1, x2), (r0, r1, x1, x2, x0, x3)])).map G6T).sum := by
    intro L; induction L with
    | nil => intro init _; simp
    | cons t rest ih =>
      intro init hval
      rcases t with ⟨r0, r1, x0, x1, x2, x3⟩
      simp only [List.all_cons, Bool.and_eq_true] at hval
      have ⟨hbounds, _⟩ := pow2_6_sum_63_inj6 hval.1
      rcases hbounds with ⟨hr0, hr1, hx0, hx1, hx2, hx3⟩
      simp only [List.foldl_cons, List.flatMap_cons, List.map_append, List.sum_append]
      rw [ih _ hval.2]
      dsimp only
      by_cases hcond : (h.edge r1 r0 || !h.edge r0 r1) = true
      · simp only [hcond, ↓reduceIte]
        have hne : h.edge r1 r0 = true ∨ h.edge r0 r1 = false := by
          simp only [Bool.or_eq_true, Bool.not_eq_true'] at hcond; exact hcond
        rw [evalAB_evalBetaNeSplit m d h hasymm hc3 ⟨r0, hr0⟩ ⟨r1, hr1⟩ ⟨x0, hx0⟩ ⟨x3, hx3⟩ ⟨x1, hx1⟩ ⟨x2, hx2⟩ _ rfl hne,
            evalAB_evalBetaNeSplit m d h hasymm hc3 ⟨r0, hr0⟩ ⟨r1, hr1⟩ ⟨x0, hx0⟩ ⟨x2, hx2⟩ ⟨x1, hx1⟩ ⟨x3, hx3⟩ _ rfl hne,
            evalAB_evalBetaNeSplit m d h hasymm hc3 ⟨r0, hr0⟩ ⟨r1, hr1⟩ ⟨x0, hx0⟩ ⟨x1, hx1⟩ ⟨x2, hx2⟩ ⟨x3, hx3⟩ _ rfl hne]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, G6T]
        ring
      · simp only [hcond]
        have h10 : h.edge r1 r0 = false := by
          cases h1 : h.edge r1 r0; rfl; simp [h1] at hcond
        have h01 : h.edge r0 r1 = true := by
          cases h0 : h.edge r0 r1; simp [h0] at hcond; rfl
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, G6T, h10, h01,
          Bool.false_eq_true, Bool.false_and, Bool.not_true, ↓reduceIte]
        ring
  rw [hfold_ord ord2Pairs ABVal.zero ord2Pairs_valid, evalAB_zero, zero_add]
  rfl

end Part3BetaNe

section Part4WSOS

private theorem evalAB_addSinkWeighted (m d : ℕ) (st : ABVal) (q : SVal) (anyIn allOut : Bool)
    (hdisj : ¬ (anyIn = true ∧ allOut = true)) :
    evalAB m d (addSinkWeighted st q anyIn allOut) =
      evalAB m d st + q.toInt * sinkWeight m d anyIn allOut := by
  unfold addSinkWeighted sinkWeight
  have hneg : q.neg'.toInt = -q.toInt := by rcases q with ⟨p, n⟩; dsimp only [SVal.neg', SVal.toInt]; ring
  cases anyIn <;> cases allOut
  · simp [evalAB_addA, evalAB_addB, hneg]; ring
  · simp
  · simp [evalAB_addB, hneg]; ring
  · exact absurd ⟨rfl, rfl⟩ hdisj

private theorem disj_in_out2 (h : G6)
    (hasymm : ∀ u v : Fin 6, h.edge u.val v.val = true → h.edge v.val u.val = false)
    {r0 r1 x : Nat} (hr0 : r0 < 6) (hr1 : r1 < 6) (hx : x < 6) :
    ¬ ((h.edge x r0 || h.edge x r1) = true ∧ (h.edge r0 x && h.edge r1 x) = true) := by
  rintro ⟨hin, hout⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hin hout
  rcases hin with h0 | h1
  · exact Bool.false_ne_true ((hasymm ⟨r0, hr0⟩ ⟨x, hx⟩ hout.1).symm.trans h0)
  · exact Bool.false_ne_true ((hasymm ⟨r1, hr1⟩ ⟨x, hx⟩ hout.2).symm.trans h1)

private theorem disj_in_out3 (h : G6)
    (hasymm : ∀ u v : Fin 6, h.edge u.val v.val = true → h.edge v.val u.val = false)
    {r0 r1 r2 x : Nat} (hr0 : r0 < 6) (hr1 : r1 < 6) (hr2 : r2 < 6) (hx : x < 6) :
    ¬ ((h.edge x r0 || h.edge x r1 || h.edge x r2) = true ∧
       (h.edge r0 x && h.edge r1 x && h.edge r2 x) = true) := by
  rintro ⟨hin, hout⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hin hout
  rcases hin with (h0 | h1) | h2
  · exact Bool.false_ne_true ((hasymm ⟨r0, hr0⟩ ⟨x, hx⟩ hout.1.1).symm.trans h0)
  · exact Bool.false_ne_true ((hasymm ⟨r1, hr1⟩ ⟨x, hx⟩ hout.1.2).symm.trans h1)
  · exact Bool.false_ne_true ((hasymm ⟨r2, hr2⟩ ⟨x, hx⟩ hout.2).symm.trans h2)

private theorem sum_perm3_explicit (f : Fin 3 → Fin 3 → Fin 3 → ℤ) :
    ∑ q : Equiv.Perm (Fin 3), f (q 0) (q 1) (q 2) =
      f 0 1 2 + f 1 0 2 + f 0 2 1 + f 1 2 0 + f 2 0 1 + f 2 1 0 := by
  let e0 : Equiv.Perm (Fin 3) := 1
  let e1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let e2 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let e3 : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 0 1
  let e4 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2
  let e5 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {e0, e1, e2, e3, e4, e5} := by decide
  rw [huniv,
    Finset.sum_insert (by decide : e0 ∉ ({e1, e2, e3, e4, e5} : Finset _)),
    Finset.sum_insert (by decide : e1 ∉ ({e2, e3, e4, e5} : Finset _)),
    Finset.sum_insert (by decide : e2 ∉ ({e3, e4, e5} : Finset _)),
    Finset.sum_insert (by decide : e3 ∉ ({e4, e5} : Finset _)),
    Finset.sum_insert (by decide : e4 ∉ ({e5} : Finset _)),
    Finset.sum_singleton]
  have h0 : e0 0 = 0 ∧ e0 1 = 1 ∧ e0 2 = 2 := by decide
  have h1 : e1 0 = 1 ∧ e1 1 = 0 ∧ e1 2 = 2 := by decide
  have h2 : e2 0 = 0 ∧ e2 1 = 2 ∧ e2 2 = 1 := by decide
  have h3 : e3 0 = 1 ∧ e3 1 = 2 ∧ e3 2 = 0 := by decide
  have h4 : e4 0 = 2 ∧ e4 1 = 0 ∧ e4 2 = 1 := by decide
  have h5 : e5 0 = 2 ∧ e5 1 = 1 ∧ e5 2 = 0 := by decide
  rw [h0.1, h0.2.1, h0.2.2, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2,
      h3.1, h3.2.1, h3.2.2, h4.1, h4.2.1, h4.2.2, h5.1, h5.2.1, h5.2.2]
  ring

private theorem evalAB_evalWSOSBlock3 (m d : ℕ) (h : G6)
    (hasymm : ∀ u v : Fin 6, h.edge u.val v.val = true → h.edge v.val u.val = false)
    (r0 r1 r2 a b c : Nat)
    (hr0 : r0 < 6) (hr1 : r1 < 6) (hr2 : r2 < 6) (ha : a < 6) (hb : b < 6) (hc : c < 6)
    (ia ib ic : Nat)
    (Q : Nat → Nat → SVal) (hQa : (Q ia ib).toInt = (Q ib ia).toInt)
    (hQb : (Q ia ic).toInt = (Q ic ia).toInt) (hQc : (Q ib ic).toInt = (Q ic ib).toInt)
    (st : ABVal) :
    evalAB m d (evalWSOSBlock3 h r0 r1 r2 a b c ia ib ic Q st) =
      evalAB m d st +
      ∑ q : Equiv.Perm (Fin 3),
        (Q (![ia, ib, ic] (q 0)) (![ia, ib, ic] (q 1))).toInt *
        sinkWeight m d
          (h.edge (![a, b, c] (q 2)) r0 || h.edge (![a, b, c] (q 2)) r1 || h.edge (![a, b, c] (q 2)) r2)
          (h.edge r0 (![a, b, c] (q 2)) && h.edge r1 (![a, b, c] (q 2)) && h.edge r2 (![a, b, c] (q 2))) := by
  unfold evalWSOSBlock3
  rw [evalAB_addSinkWeighted _ _ _ _ _ _ (disj_in_out3 h hasymm hr0 hr1 hr2 ha),
      evalAB_addSinkWeighted _ _ _ _ _ _ (disj_in_out3 h hasymm hr0 hr1 hr2 hb),
      evalAB_addSinkWeighted _ _ _ _ _ _ (disj_in_out3 h hasymm hr0 hr1 hr2 hc)]
  simp only [SVal.toInt_scale]
  rw [sum_perm3_explicit (fun x y z =>
    (Q (![ia, ib, ic] x) (![ia, ib, ic] y)).toInt *
    sinkWeight m d (h.edge (![a, b, c] z) r0 || h.edge (![a, b, c] z) r1 || h.edge (![a, b, c] z) r2)
                   (h.edge r0 (![a, b, c] z) && h.edge r1 (![a, b, c] z) && h.edge r2 (![a, b, c] z)))]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [hQa, hQb, hQc]
  ring

private theorem evalAB_evalWSOSBlock2 (m d : ℕ) (h : G6)
    (hasymm : ∀ u v : Fin 6, h.edge u.val v.val = true → h.edge v.val u.val = false)
    (u v a b c : Nat)
    (hu : u < 6) (hv : v < 6) (ha : a < 6) (hb : b < 6) (hc : c < 6)
    (ia ib ic : Nat)
    (Q : Nat → Nat → SVal) (hQa : (Q ia ib).toInt = (Q ib ia).toInt)
    (hQb : (Q ia ic).toInt = (Q ic ia).toInt) (hQc : (Q ib ic).toInt = (Q ic ib).toInt)
    (st : ABVal) :
    evalAB m d (evalWSOSBlock2 h u v a b c ia ib ic Q st) =
      evalAB m d st +
      ∑ q : Equiv.Perm (Fin 3),
        (Q (![ia, ib, ic] (q 0)) (![ia, ib, ic] (q 1))).toInt *
        sinkWeight m d (h.edge (![a, b, c] (q 2)) u || h.edge (![a, b, c] (q 2)) v)
                       (h.edge u (![a, b, c] (q 2)) && h.edge v (![a, b, c] (q 2))) := by
  unfold evalWSOSBlock2
  rw [evalAB_addSinkWeighted _ _ _ _ _ _ (disj_in_out2 h hasymm hu hv ha),
      evalAB_addSinkWeighted _ _ _ _ _ _ (disj_in_out2 h hasymm hu hv hb),
      evalAB_addSinkWeighted _ _ _ _ _ _ (disj_in_out2 h hasymm hu hv hc)]
  simp only [SVal.toInt_scale]
  rw [sum_perm3_explicit (fun x y z =>
    (Q (![ia, ib, ic] x) (![ia, ib, ic] y)).toInt *
    sinkWeight m d (h.edge (![a, b, c] z) u || h.edge (![a, b, c] z) v)
                   (h.edge u (![a, b, c] z) && h.edge v (![a, b, c] z)))]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [hQa, hQb, hQc]
  ring

private theorem t3Match_exact (c : Nat) (hc : c < 27) :
    R8Tree.get2 [] T3MatchTree c = expectedT3Matches c := by
  have hgo : ∀ k, checkT3MatchExact.go k = true → ∀ c < k, R8Tree.get2 [] T3MatchTree c = expectedT3Matches c := by
    intro k; induction k with
    | zero => intro _ c hc; omega
    | succ m ih =>
      intro hm c hc
      unfold checkT3MatchExact.go at hm; simp only [Bool.and_eq_true] at hm
      by_cases heq : c = m
      · subst heq; exact beq_iff_eq.mp hm.1
      · exact ih hm.2 c (by omega)
  exact hgo 27 t3Match_exact_ok c hc

 
theorem sym_rawWSOS_eq (m d : ℕ) (h : G6)
    (hasymm : ∀ u v : Fin 6, h.edge u.val v.val = true → h.edge v.val u.val = false)
    (hc3 : ∀ u v w : Fin 6, h.edge u.val v.val = true → h.edge v.val w.val = true → h.edge w.val u.val = false) :
    ∑ π : Equiv.Perm (Fin 6), rawWSOS m d (fun u v => h.toRel (π u) (π v)) =
      evalAB m d (e33Splits.foldl (fun st (x0, x1, x2, a, b, c) =>
        (R8Tree.get2 [] T3MatchTree (h.code3 x0 x1 x2)).foldl (fun st' mt =>
          let t := mt % 8
          let r0 := pick3 x0 x1 x2 ((mt / 8) % 8)
          let r1 := pick3 x0 x1 x2 ((mt / 64) % 8)
          let r2 := pick3 x0 x1 x2 ((mt / 512) % 8)
          if t == 2 then
            let ia := R8Tree.get2 0 T3FlagIdxTree_2 (h.code4_3 r0 r1 r2 a)
            let ib := R8Tree.get2 0 T3FlagIdxTree_2 (h.code4_3 r0 r1 r2 b)
            let ic := R8Tree.get2 0 T3FlagIdxTree_2 (h.code4_3 r0 r1 r2 c)
            let st' := evalWSOSBlock3 h r0 r1 r2 a b c ia ib ic PSD.Qfn_wsos_t3_2_fsig st'
            evalWSOSBlock2 h r0 r2 a b c ia ib ic PSD.Qfn_wsos_t3_2_fbeta_0to2 st'
          else if t == 3 then
            let ia := R8Tree.get2 0 T3FlagIdxTree_3 (h.code4_3 r0 r1 r2 a)
            let ib := R8Tree.get2 0 T3FlagIdxTree_3 (h.code4_3 r0 r1 r2 b)
            let ic := R8Tree.get2 0 T3FlagIdxTree_3 (h.code4_3 r0 r1 r2 c)
            let st' := evalWSOSBlock2 h r0 r2 a b c ia ib ic PSD.Qfn_wsos_t3_3_fbeta_0to2 st'
            evalWSOSBlock2 h r2 r1 a b c ia ib ic PSD.Qfn_wsos_t3_3_fbeta_2to1 st'
          else if t == 4 then
            let ia := R8Tree.get2 0 T3FlagIdxTree_4 (h.code4_3 r0 r1 r2 a)
            let ib := R8Tree.get2 0 T3FlagIdxTree_4 (h.code4_3 r0 r1 r2 b)
            let ic := R8Tree.get2 0 T3FlagIdxTree_4 (h.code4_3 r0 r1 r2 c)
            evalWSOSBlock2 h r2 r0 a b c ia ib ic PSD.Qfn_wsos_t3_4_fbeta_2to0 st'
          else
            let ia := R8Tree.get2 0 T3FlagIdxTree_5 (h.code4_3 r0 r1 r2 a)
            let ib := R8Tree.get2 0 T3FlagIdxTree_5 (h.code4_3 r0 r1 r2 b)
            let ic := R8Tree.get2 0 T3FlagIdxTree_5 (h.code4_3 r0 r1 r2 c)
            let st' := evalWSOSBlock3 h r0 r1 r2 a b c ia ib ic PSD.Qfn_wsos_t3_5_fsig st'
            evalWSOSBlock2 h r0 r2 a b c ia ib ic PSD.Qfn_wsos_t3_5_fbeta_0to2 st') st) ABVal.zero) := by
  have hlt2 : ∀ x, R8Tree.get2 0 T3FlagIdxTree_2 x < 22 := fun x =>
    Nat.blt_eq.mp (R8Tree.get2_ok (p := fun v => Nat.blt v 22) (by decide) t3FlagIdx_2_lt x)
  have hlt3 : ∀ x, R8Tree.get2 0 T3FlagIdxTree_3 x < 21 := fun x =>
    Nat.blt_eq.mp (R8Tree.get2_ok (p := fun v => Nat.blt v 21) (by decide) t3FlagIdx_3_lt x)
  have hlt4 : ∀ x, R8Tree.get2 0 T3FlagIdxTree_4 x < 22 := fun x =>
    Nat.blt_eq.mp (R8Tree.get2_ok (p := fun v => Nat.blt v 22) (by decide) t3FlagIdx_4_lt x)
  have hlt5 : ∀ x, R8Tree.get2 0 T3FlagIdxTree_5 x < 20 := fun x =>
    Nat.blt_eq.mp (R8Tree.get2_ok (p := fun v => Nat.blt v 20) (by decide) t3FlagIdx_5_lt x)
  let wsosTerm (r0 r1 r2 a b c : Nat) : ℤ :=
    let cc := h.code3 r0 r1 r2
    if cc = 12 then
      let ia := R8Tree.get2 0 T3FlagIdxTree_2 (h.code4_3 r0 r1 r2 a)
      let ib := R8Tree.get2 0 T3FlagIdxTree_2 (h.code4_3 r0 r1 r2 b)
      let ic := R8Tree.get2 0 T3FlagIdxTree_2 (h.code4_3 r0 r1 r2 c)
      ∑ q : Equiv.Perm (Fin 3),
        ((PSD.Qfn_wsos_t3_2_fsig (![ia, ib, ic] (q 0)) (![ia, ib, ic] (q 1))).toInt *
          sinkWeight m d (h.edge (![a, b, c] (q 2)) r0 || h.edge (![a, b, c] (q 2)) r1 || h.edge (![a, b, c] (q 2)) r2)
                         (h.edge r0 (![a, b, c] (q 2)) && h.edge r1 (![a, b, c] (q 2)) && h.edge r2 (![a, b, c] (q 2))) +
         (PSD.Qfn_wsos_t3_2_fbeta_0to2 (![ia, ib, ic] (q 0)) (![ia, ib, ic] (q 1))).toInt *
          sinkWeight m d (h.edge (![a, b, c] (q 2)) r0 || h.edge (![a, b, c] (q 2)) r2)
                         (h.edge r0 (![a, b, c] (q 2)) && h.edge r2 (![a, b, c] (q 2))))
    else if cc = 21 then
      let ia := R8Tree.get2 0 T3FlagIdxTree_3 (h.code4_3 r0 r1 r2 a)
      let ib := R8Tree.get2 0 T3FlagIdxTree_3 (h.code4_3 r0 r1 r2 b)
      let ic := R8Tree.get2 0 T3FlagIdxTree_3 (h.code4_3 r0 r1 r2 c)
      ∑ q : Equiv.Perm (Fin 3),
        ((PSD.Qfn_wsos_t3_3_fbeta_0to2 (![ia, ib, ic] (q 0)) (![ia, ib, ic] (q 1))).toInt *
          sinkWeight m d (h.edge (![a, b, c] (q 2)) r0 || h.edge (![a, b, c] (q 2)) r2)
                         (h.edge r0 (![a, b, c] (q 2)) && h.edge r2 (![a, b, c] (q 2))) +
         (PSD.Qfn_wsos_t3_3_fbeta_2to1 (![ia, ib, ic] (q 0)) (![ia, ib, ic] (q 1))).toInt *
          sinkWeight m d (h.edge (![a, b, c] (q 2)) r2 || h.edge (![a, b, c] (q 2)) r1)
                         (h.edge r2 (![a, b, c] (q 2)) && h.edge r1 (![a, b, c] (q 2))))
    else if cc = 24 then
      let ia := R8Tree.get2 0 T3FlagIdxTree_4 (h.code4_3 r0 r1 r2 a)
      let ib := R8Tree.get2 0 T3FlagIdxTree_4 (h.code4_3 r0 r1 r2 b)
      let ic := R8Tree.get2 0 T3FlagIdxTree_4 (h.code4_3 r0 r1 r2 c)
      ∑ q : Equiv.Perm (Fin 3),
        (PSD.Qfn_wsos_t3_4_fbeta_2to0 (![ia, ib, ic] (q 0)) (![ia, ib, ic] (q 1))).toInt *
          sinkWeight m d (h.edge (![a, b, c] (q 2)) r2 || h.edge (![a, b, c] (q 2)) r0)
                         (h.edge r2 (![a, b, c] (q 2)) && h.edge r0 (![a, b, c] (q 2)))
    else if cc = 13 then
      let ia := R8Tree.get2 0 T3FlagIdxTree_5 (h.code4_3 r0 r1 r2 a)
      let ib := R8Tree.get2 0 T3FlagIdxTree_5 (h.code4_3 r0 r1 r2 b)
      let ic := R8Tree.get2 0 T3FlagIdxTree_5 (h.code4_3 r0 r1 r2 c)
      ∑ q : Equiv.Perm (Fin 3),
        ((PSD.Qfn_wsos_t3_5_fsig (![ia, ib, ic] (q 0)) (![ia, ib, ic] (q 1))).toInt *
          sinkWeight m d (h.edge (![a, b, c] (q 2)) r0 || h.edge (![a, b, c] (q 2)) r1 || h.edge (![a, b, c] (q 2)) r2)
                         (h.edge r0 (![a, b, c] (q 2)) && h.edge r1 (![a, b, c] (q 2)) && h.edge r2 (![a, b, c] (q 2))) +
         (PSD.Qfn_wsos_t3_5_fbeta_0to2 (![ia, ib, ic] (q 0)) (![ia, ib, ic] (q 1))).toInt *
          sinkWeight m d (h.edge (![a, b, c] (q 2)) r0 || h.edge (![a, b, c] (q 2)) r2)
                         (h.edge r0 (![a, b, c] (q 2)) && h.edge r2 (![a, b, c] (q 2))))
    else 0
  rw [sum_perm6_by_e33]
  have hinner_step : ∀ (x0 x1 x2 a b c : Nat) (hx0 : x0 < 6) (hx1 : x1 < 6) (hx2 : x2 < 6) (ha : a < 6) (hb : b < 6) (hc : c < 6) (st : ABVal),
      evalAB m d ((R8Tree.get2 [] T3MatchTree (h.code3 x0 x1 x2)).foldl (fun st' mt =>
          let t := mt % 8
          let r0 := pick3 x0 x1 x2 ((mt / 8) % 8)
          let r1 := pick3 x0 x1 x2 ((mt / 64) % 8)
          let r2 := pick3 x0 x1 x2 ((mt / 512) % 8)
          if t == 2 then
            let ia := R8Tree.get2 0 T3FlagIdxTree_2 (h.code4_3 r0 r1 r2 a)
            let ib := R8Tree.get2 0 T3FlagIdxTree_2 (h.code4_3 r0 r1 r2 b)
            let ic := R8Tree.get2 0 T3FlagIdxTree_2 (h.code4_3 r0 r1 r2 c)
            let st' := evalWSOSBlock3 h r0 r1 r2 a b c ia ib ic PSD.Qfn_wsos_t3_2_fsig st'
            evalWSOSBlock2 h r0 r2 a b c ia ib ic PSD.Qfn_wsos_t3_2_fbeta_0to2 st'
          else if t == 3 then
            let ia := R8Tree.get2 0 T3FlagIdxTree_3 (h.code4_3 r0 r1 r2 a)
            let ib := R8Tree.get2 0 T3FlagIdxTree_3 (h.code4_3 r0 r1 r2 b)
            let ic := R8Tree.get2 0 T3FlagIdxTree_3 (h.code4_3 r0 r1 r2 c)
            let st' := evalWSOSBlock2 h r0 r2 a b c ia ib ic PSD.Qfn_wsos_t3_3_fbeta_0to2 st'
            evalWSOSBlock2 h r2 r1 a b c ia ib ic PSD.Qfn_wsos_t3_3_fbeta_2to1 st'
          else if t == 4 then
            let ia := R8Tree.get2 0 T3FlagIdxTree_4 (h.code4_3 r0 r1 r2 a)
            let ib := R8Tree.get2 0 T3FlagIdxTree_4 (h.code4_3 r0 r1 r2 b)
            let ic := R8Tree.get2 0 T3FlagIdxTree_4 (h.code4_3 r0 r1 r2 c)
            evalWSOSBlock2 h r2 r0 a b c ia ib ic PSD.Qfn_wsos_t3_4_fbeta_2to0 st'
          else
            let ia := R8Tree.get2 0 T3FlagIdxTree_5 (h.code4_3 r0 r1 r2 a)
            let ib := R8Tree.get2 0 T3FlagIdxTree_5 (h.code4_3 r0 r1 r2 b)
            let ic := R8Tree.get2 0 T3FlagIdxTree_5 (h.code4_3 r0 r1 r2 c)
            let st' := evalWSOSBlock3 h r0 r1 r2 a b c ia ib ic PSD.Qfn_wsos_t3_5_fsig st'
            evalWSOSBlock2 h r0 r2 a b c ia ib ic PSD.Qfn_wsos_t3_5_fbeta_0to2 st') st) =
      evalAB m d st +
      (perms3.map (fun (p0, p1, p2) => wsosTerm (pick3 x0 x1 x2 p0) (pick3 x0 x1 x2 p1) (pick3 x0 x1 x2 p2) a b c)).sum := by
    intro x0 x1 x2 a b c hx0 hx1 hx2 ha hb hc st
    rw [t3Match_exact _ (code3_lt h x0 x1 x2)]
    have hedge := g6OfCode3_edge h hasymm ⟨x0, hx0⟩ ⟨x1, hx1⟩ ⟨x2, hx2⟩
    have hfree : isC3FreeSmall 3 (g6OfCode3 (h.code3 x0 x1 x2)) = true := by
      refine isC3FreeSmall_of_no_tri 3 _ fun i j k hi hj hk hij hjk => ?_
      rw [hedge ⟨i, hi⟩ ⟨j, hj⟩] at hij; rw [hedge ⟨j, hj⟩ ⟨k, hk⟩] at hjk; rw [hedge ⟨k, hk⟩ ⟨i, hi⟩]
      exact hc3 _ _ _ hij hjk
    unfold expectedT3Matches
    simp only [hfree, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hcode_eq : ∀ p0 p1 p2, p0 < 3 → p1 < 3 → p2 < 3 →
        (g6OfCode3 (h.code3 x0 x1 x2)).code3 p0 p1 p2 = h.code3 (pick3 x0 x1 x2 p0) (pick3 x0 x1 x2 p1) (pick3 x0 x1 x2 p2) := by
      intro p0 p1 p2 hp0 hp1 hp2
      have hp_eq : ∀ k (hk : k < 3), (![(⟨x0, hx0⟩ : Fin 6), ⟨x1, hx1⟩, ⟨x2, hx2⟩] ⟨k, hk⟩).val = pick3 x0 x1 x2 k := by
        intro k hk; have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases this with rfl | rfl | rfl <;> rfl
      have htr : ∀ u v : Fin 3, (g6OfCode3 (h.code3 x0 x1 x2)).trit u.val v.val =
          h.trit (pick3 x0 x1 x2 u.val) (pick3 x0 x1 x2 v.val) := fun u v => by
        unfold G6.trit; rw [hedge u v, hedge v u, hp_eq u.val u.isLt, hp_eq v.val v.isLt]
      let c3 := h.code3 x0 x1 x2
      change (g6OfCode3 c3).code3 (⟨p0, hp0⟩ : Fin 3).val (⟨p1, hp1⟩ : Fin 3).val (⟨p2, hp2⟩ : Fin 3).val = _
      unfold G6.code3
      rw [htr ⟨p0, hp0⟩ ⟨p1, hp1⟩, htr ⟨p0, hp0⟩ ⟨p2, hp2⟩, htr ⟨p1, hp1⟩ ⟨p2, hp2⟩]
    have hfold_p3 : ∀ (L : List (Nat × Nat × Nat)) (init : ABVal),
        (∀ p ∈ L, p.1 < 3 ∧ p.2.1 < 3 ∧ p.2.2 < 3) →
        evalAB m d ((L.foldr (fun (p0, p1, p2) acc =>
          let cc := (g6OfCode3 (h.code3 x0 x1 x2)).code3 p0 p1 p2
          let m' := if cc == 12 then [2 + 8*p0 + 64*p1 + 512*p2]
                    else if cc == 21 then [3 + 8*p0 + 64*p1 + 512*p2]
                    else if cc == 24 then [4 + 8*p0 + 64*p1 + 512*p2]
                    else if cc == 13 then [5 + 8*p0 + 64*p1 + 512*p2]
                    else []
          m' ++ acc) []).foldl (fun st' mt =>
            let t := mt % 8
            let r0 := pick3 x0 x1 x2 ((mt / 8) % 8)
            let r1 := pick3 x0 x1 x2 ((mt / 64) % 8)
            let r2 := pick3 x0 x1 x2 ((mt / 512) % 8)
            if t == 2 then
              let ia := R8Tree.get2 0 T3FlagIdxTree_2 (h.code4_3 r0 r1 r2 a)
              let ib := R8Tree.get2 0 T3FlagIdxTree_2 (h.code4_3 r0 r1 r2 b)
              let ic := R8Tree.get2 0 T3FlagIdxTree_2 (h.code4_3 r0 r1 r2 c)
              let st' := evalWSOSBlock3 h r0 r1 r2 a b c ia ib ic PSD.Qfn_wsos_t3_2_fsig st'
              evalWSOSBlock2 h r0 r2 a b c ia ib ic PSD.Qfn_wsos_t3_2_fbeta_0to2 st'
            else if t == 3 then
              let ia := R8Tree.get2 0 T3FlagIdxTree_3 (h.code4_3 r0 r1 r2 a)
              let ib := R8Tree.get2 0 T3FlagIdxTree_3 (h.code4_3 r0 r1 r2 b)
              let ic := R8Tree.get2 0 T3FlagIdxTree_3 (h.code4_3 r0 r1 r2 c)
              let st' := evalWSOSBlock2 h r0 r2 a b c ia ib ic PSD.Qfn_wsos_t3_3_fbeta_0to2 st'
              evalWSOSBlock2 h r2 r1 a b c ia ib ic PSD.Qfn_wsos_t3_3_fbeta_2to1 st'
            else if t == 4 then
              let ia := R8Tree.get2 0 T3FlagIdxTree_4 (h.code4_3 r0 r1 r2 a)
              let ib := R8Tree.get2 0 T3FlagIdxTree_4 (h.code4_3 r0 r1 r2 b)
              let ic := R8Tree.get2 0 T3FlagIdxTree_4 (h.code4_3 r0 r1 r2 c)
              evalWSOSBlock2 h r2 r0 a b c ia ib ic PSD.Qfn_wsos_t3_4_fbeta_2to0 st'
            else
              let ia := R8Tree.get2 0 T3FlagIdxTree_5 (h.code4_3 r0 r1 r2 a)
              let ib := R8Tree.get2 0 T3FlagIdxTree_5 (h.code4_3 r0 r1 r2 b)
              let ic := R8Tree.get2 0 T3FlagIdxTree_5 (h.code4_3 r0 r1 r2 c)
              let st' := evalWSOSBlock3 h r0 r1 r2 a b c ia ib ic PSD.Qfn_wsos_t3_5_fsig st'
              evalWSOSBlock2 h r0 r2 a b c ia ib ic PSD.Qfn_wsos_t3_5_fbeta_0to2 st') init) =
        evalAB m d init + (L.map (fun (p0, p1, p2) => wsosTerm (pick3 x0 x1 x2 p0) (pick3 x0 x1 x2 p1) (pick3 x0 x1 x2 p2) a b c)).sum := by
      intro L; induction L with
      | nil => intro init _; simp
      | cons p rest ih =>
        intro init hL
        rcases p with ⟨p0, p1, p2⟩
        have ⟨hp0, hp1, hp2⟩ := hL (p0, p1, p2) (List.Mem.head _)
        dsimp only at hp0 hp1 hp2
        simp only [List.foldr_cons, List.foldl_append, List.map_cons, List.sum_cons]
        rw [ih _ (fun q hq => hL q (List.Mem.tail _ hq))]
        have hcc := hcode_eq p0 p1 p2 hp0 hp1 hp2
        let r0 := pick3 x0 x1 x2 p0; let r1 := pick3 x0 x1 x2 p1; let r2 := pick3 x0 x1 x2 p2
        have hr0 : r0 < 6 := by dsimp only [r0, pick3]; split <;> omega
        have hr1 : r1 < 6 := by dsimp only [r1, pick3]; split <;> omega
        have hr2 : r2 < 6 := by dsimp only [r2, pick3]; split <;> omega
        have hd : ∀ t : Nat, t < 8 →
            (t + 8*p0 + 64*p1 + 512*p2) % 8 = t ∧
            ((t + 8*p0 + 64*p1 + 512*p2) / 8) % 8 = p0 ∧
            ((t + 8*p0 + 64*p1 + 512*p2) / 64) % 8 = p1 ∧
            ((t + 8*p0 + 64*p1 + 512*p2) / 512) % 8 = p2 := fun t ht => by omega
        dsimp only
        rw [hcc]
        dsimp only [wsosTerm]
        by_cases h12 : h.code3 (pick3 x0 x1 x2 p0) (pick3 x0 x1 x2 p1) (pick3 x0 x1 x2 p2) = 12
        · have ⟨d0, d1, d2, d3⟩ := hd 2 (by omega)
          simp only [h12, beq_self_eq_true, ↓reduceIte, List.foldl_cons, List.foldl_nil, d0, d1, d2, d3]
          rw [evalAB_evalWSOSBlock2 m d h hasymm r0 r2 a b c hr0 hr2 ha hb hc _ _ _ _
                (q_symm_of_vvt PSD.Q_eq_VVT_wsos_t3_2_fbeta_0to2 ⟨_, hlt2 _⟩ ⟨_, hlt2 _⟩)
                (q_symm_of_vvt PSD.Q_eq_VVT_wsos_t3_2_fbeta_0to2 ⟨_, hlt2 _⟩ ⟨_, hlt2 _⟩)
                (q_symm_of_vvt PSD.Q_eq_VVT_wsos_t3_2_fbeta_0to2 ⟨_, hlt2 _⟩ ⟨_, hlt2 _⟩),
              evalAB_evalWSOSBlock3 m d h hasymm r0 r1 r2 a b c hr0 hr1 hr2 ha hb hc _ _ _ _
                (q_symm_of_vvt PSD.Q_eq_VVT_wsos_t3_2_fsig ⟨_, hlt2 _⟩ ⟨_, hlt2 _⟩)
                (q_symm_of_vvt PSD.Q_eq_VVT_wsos_t3_2_fsig ⟨_, hlt2 _⟩ ⟨_, hlt2 _⟩)
                (q_symm_of_vvt PSD.Q_eq_VVT_wsos_t3_2_fsig ⟨_, hlt2 _⟩ ⟨_, hlt2 _⟩)]
          rw [Finset.sum_add_distrib]; ring
        · by_cases h21 : h.code3 (pick3 x0 x1 x2 p0) (pick3 x0 x1 x2 p1) (pick3 x0 x1 x2 p2) = 21
          · have ⟨d0, d1, d2, d3⟩ := hd 3 (by omega)
            simp only [h21, show (21 == 12) = false by rfl, show ¬ ((21 : Nat) = 12) by decide,
              show (3 == 2) = false by rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
              List.foldl_cons, List.foldl_nil, d0, d1, d2, d3]
            rw [evalAB_evalWSOSBlock2 m d h hasymm r2 r1 a b c hr2 hr1 ha hb hc _ _ _ _
                  (q_symm_of_vvt PSD.Q_eq_VVT_wsos_t3_3_fbeta_2to1 ⟨_, hlt3 _⟩ ⟨_, hlt3 _⟩)
                  (q_symm_of_vvt PSD.Q_eq_VVT_wsos_t3_3_fbeta_2to1 ⟨_, hlt3 _⟩ ⟨_, hlt3 _⟩)
                  (q_symm_of_vvt PSD.Q_eq_VVT_wsos_t3_3_fbeta_2to1 ⟨_, hlt3 _⟩ ⟨_, hlt3 _⟩),
                evalAB_evalWSOSBlock2 m d h hasymm r0 r2 a b c hr0 hr2 ha hb hc _ _ _ _
                  (q_symm_of_vvt PSD.Q_eq_VVT_wsos_t3_3_fbeta_0to2 ⟨_, hlt3 _⟩ ⟨_, hlt3 _⟩)
                  (q_symm_of_vvt PSD.Q_eq_VVT_wsos_t3_3_fbeta_0to2 ⟨_, hlt3 _⟩ ⟨_, hlt3 _⟩)
                  (q_symm_of_vvt PSD.Q_eq_VVT_wsos_t3_3_fbeta_0to2 ⟨_, hlt3 _⟩ ⟨_, hlt3 _⟩)]
            rw [Finset.sum_add_distrib]; ring
          · by_cases h24 : h.code3 (pick3 x0 x1 x2 p0) (pick3 x0 x1 x2 p1) (pick3 x0 x1 x2 p2) = 24
            · have ⟨d0, d1, d2, d3⟩ := hd 4 (by omega)
              simp only [h24, show (24 == 12) = false by rfl, show (24 == 21) = false by rfl,
                show ¬ ((24 : Nat) = 12) by decide, show ¬ ((24 : Nat) = 21) by decide,
                show (4 == 2) = false by rfl, show (4 == 3) = false by rfl,
                beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
                List.foldl_cons, List.foldl_nil, d0, d1, d2, d3]
              rw [evalAB_evalWSOSBlock2 m d h hasymm r2 r0 a b c hr2 hr0 ha hb hc _ _ _ _
                    (q_symm_of_vvt PSD.Q_eq_VVT_wsos_t3_4_fbeta_2to0 ⟨_, hlt4 _⟩ ⟨_, hlt4 _⟩)
                    (q_symm_of_vvt PSD.Q_eq_VVT_wsos_t3_4_fbeta_2to0 ⟨_, hlt4 _⟩ ⟨_, hlt4 _⟩)
                    (q_symm_of_vvt PSD.Q_eq_VVT_wsos_t3_4_fbeta_2to0 ⟨_, hlt4 _⟩ ⟨_, hlt4 _⟩)]
              ring
            · by_cases h13 : h.code3 (pick3 x0 x1 x2 p0) (pick3 x0 x1 x2 p1) (pick3 x0 x1 x2 p2) = 13
              · have ⟨d0, d1, d2, d3⟩ := hd 5 (by omega)
                simp only [h13, show (13 == 12) = false by rfl, show (13 == 21) = false by rfl,
                  show (13 == 24) = false by rfl, show ¬ ((13 : Nat) = 12) by decide,
                  show ¬ ((13 : Nat) = 21) by decide, show ¬ ((13 : Nat) = 24) by decide,
                  show (5 == 2) = false by rfl, show (5 == 3) = false by rfl, show (5 == 4) = false by rfl,
                  beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
                  List.foldl_cons, List.foldl_nil, d0, d1, d2, d3]
                rw [evalAB_evalWSOSBlock2 m d h hasymm r0 r2 a b c hr0 hr2 ha hb hc _ _ _ _
                      (q_symm_of_vvt PSD.Q_eq_VVT_wsos_t3_5_fbeta_0to2 ⟨_, hlt5 _⟩ ⟨_, hlt5 _⟩)
                      (q_symm_of_vvt PSD.Q_eq_VVT_wsos_t3_5_fbeta_0to2 ⟨_, hlt5 _⟩ ⟨_, hlt5 _⟩)
                      (q_symm_of_vvt PSD.Q_eq_VVT_wsos_t3_5_fbeta_0to2 ⟨_, hlt5 _⟩ ⟨_, hlt5 _⟩),
                    evalAB_evalWSOSBlock3 m d h hasymm r0 r1 r2 a b c hr0 hr1 hr2 ha hb hc _ _ _ _
                      (q_symm_of_vvt PSD.Q_eq_VVT_wsos_t3_5_fsig ⟨_, hlt5 _⟩ ⟨_, hlt5 _⟩)
                      (q_symm_of_vvt PSD.Q_eq_VVT_wsos_t3_5_fsig ⟨_, hlt5 _⟩ ⟨_, hlt5 _⟩)
                      (q_symm_of_vvt PSD.Q_eq_VVT_wsos_t3_5_fsig ⟨_, hlt5 _⟩ ⟨_, hlt5 _⟩)]
                rw [Finset.sum_add_distrib]; ring
              · have b12 : (h.code3 (pick3 x0 x1 x2 p0) (pick3 x0 x1 x2 p1) (pick3 x0 x1 x2 p2) == 12) = false := beq_false_of_ne h12
                have b21 : (h.code3 (pick3 x0 x1 x2 p0) (pick3 x0 x1 x2 p1) (pick3 x0 x1 x2 p2) == 21) = false := beq_false_of_ne h21
                have b24 : (h.code3 (pick3 x0 x1 x2 p0) (pick3 x0 x1 x2 p1) (pick3 x0 x1 x2 p2) == 24) = false := beq_false_of_ne h24
                have b13 : (h.code3 (pick3 x0 x1 x2 p0) (pick3 x0 x1 x2 p1) (pick3 x0 x1 x2 p2) == 13) = false := beq_false_of_ne h13
                simp only [b12, b21, b24, b13, h12, h21, h24, h13, Bool.false_eq_true, ↓reduceIte,
                  List.foldl_nil]
                ring
    exact hfold_p3 perms3 st (by decide)
  have houter : ∀ (L : List (Nat × Nat × Nat × Nat × Nat × Nat)) (init : ABVal),
      L.all isPerm6Tuple = true →
      evalAB m d (L.foldl (fun st (x0, x1, x2, a, b, c) =>
        (R8Tree.get2 [] T3MatchTree (h.code3 x0 x1 x2)).foldl (fun st' mt =>
          let t := mt % 8
          let r0 := pick3 x0 x1 x2 ((mt / 8) % 8)
          let r1 := pick3 x0 x1 x2 ((mt / 64) % 8)
          let r2 := pick3 x0 x1 x2 ((mt / 512) % 8)
          if t == 2 then
            let ia := R8Tree.get2 0 T3FlagIdxTree_2 (h.code4_3 r0 r1 r2 a)
            let ib := R8Tree.get2 0 T3FlagIdxTree_2 (h.code4_3 r0 r1 r2 b)
            let ic := R8Tree.get2 0 T3FlagIdxTree_2 (h.code4_3 r0 r1 r2 c)
            let st' := evalWSOSBlock3 h r0 r1 r2 a b c ia ib ic PSD.Qfn_wsos_t3_2_fsig st'
            evalWSOSBlock2 h r0 r2 a b c ia ib ic PSD.Qfn_wsos_t3_2_fbeta_0to2 st'
          else if t == 3 then
            let ia := R8Tree.get2 0 T3FlagIdxTree_3 (h.code4_3 r0 r1 r2 a)
            let ib := R8Tree.get2 0 T3FlagIdxTree_3 (h.code4_3 r0 r1 r2 b)
            let ic := R8Tree.get2 0 T3FlagIdxTree_3 (h.code4_3 r0 r1 r2 c)
            let st' := evalWSOSBlock2 h r0 r2 a b c ia ib ic PSD.Qfn_wsos_t3_3_fbeta_0to2 st'
            evalWSOSBlock2 h r2 r1 a b c ia ib ic PSD.Qfn_wsos_t3_3_fbeta_2to1 st'
          else if t == 4 then
            let ia := R8Tree.get2 0 T3FlagIdxTree_4 (h.code4_3 r0 r1 r2 a)
            let ib := R8Tree.get2 0 T3FlagIdxTree_4 (h.code4_3 r0 r1 r2 b)
            let ic := R8Tree.get2 0 T3FlagIdxTree_4 (h.code4_3 r0 r1 r2 c)
            evalWSOSBlock2 h r2 r0 a b c ia ib ic PSD.Qfn_wsos_t3_4_fbeta_2to0 st'
          else
            let ia := R8Tree.get2 0 T3FlagIdxTree_5 (h.code4_3 r0 r1 r2 a)
            let ib := R8Tree.get2 0 T3FlagIdxTree_5 (h.code4_3 r0 r1 r2 b)
            let ic := R8Tree.get2 0 T3FlagIdxTree_5 (h.code4_3 r0 r1 r2 c)
            let st' := evalWSOSBlock3 h r0 r1 r2 a b c ia ib ic PSD.Qfn_wsos_t3_5_fsig st'
            evalWSOSBlock2 h r0 r2 a b c ia ib ic PSD.Qfn_wsos_t3_5_fbeta_0to2 st') st) init) =
      evalAB m d init + (L.map (fun (x0, x1, x2, a, b, c) =>
        (perms3.map (fun (p0, p1, p2) => wsosTerm (pick3 x0 x1 x2 p0) (pick3 x0 x1 x2 p1) (pick3 x0 x1 x2 p2) a b c)).sum)).sum := by
    intro L; induction L with
    | nil => intro init _; simp
    | cons t rest ih =>
      intro init hval
      rcases t with ⟨x0, x1, x2, a, b, c⟩
      simp only [List.all_cons, Bool.and_eq_true] at hval
      have ⟨⟨hx0, hx1, hx2, ha, hb, hc⟩, _⟩ := pow2_6_sum_63_inj6 hval.1
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih _ hval.2, hinner_step x0 x1 x2 a b c hx0 hx1 hx2 ha hb hc]
      ring
  rw [houter e33Splits ABVal.zero e33Splits_valid, evalAB_zero, zero_add, ← sum_fin_length_eq_list_map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let t := e33Splits.get i
  let π := perm6OfTuple t (List.all_eq_true.mp e33Splits_valid _ (List.get_mem _ _))
  rw [Fintype.sum_prod_type]
  have hp3_sum : ∀ f : (Nat × Nat × Nat) → ℤ,
      ∑ p : Equiv.Perm (Fin 3), f ((p 0).val, (p 1).val, (p 2).val) = (perms3.map f).sum := by
    intro f
    let e0 : Equiv.Perm (Fin 3) := 1
    let e1 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let e2 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let e3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2
    let e4 : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 0 1
    let e5 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {e0, e1, e2, e3, e4, e5} := by decide
    rw [huniv,
      Finset.sum_insert (by decide : e0 ∉ ({e1, e2, e3, e4, e5} : Finset _)),
      Finset.sum_insert (by decide : e1 ∉ ({e2, e3, e4, e5} : Finset _)),
      Finset.sum_insert (by decide : e2 ∉ ({e3, e4, e5} : Finset _)),
      Finset.sum_insert (by decide : e3 ∉ ({e4, e5} : Finset _)),
      Finset.sum_insert (by decide : e4 ∉ ({e5} : Finset _)),
      Finset.sum_singleton]
    have h0 : ((e0 0).val, (e0 1).val, (e0 2).val) = (0, 1, 2) := by decide
    have h1 : ((e1 0).val, (e1 1).val, (e1 2).val) = (0, 2, 1) := by decide
    have h2 : ((e2 0).val, (e2 1).val, (e2 2).val) = (1, 0, 2) := by decide
    have h3 : ((e3 0).val, (e3 1).val, (e3 2).val) = (2, 0, 1) := by decide
    have h4 : ((e4 0).val, (e4 1).val, (e4 2).val) = (1, 2, 0) := by decide
    have h5 : ((e5 0).val, (e5 1).val, (e5 2).val) = (2, 1, 0) := by decide
    rw [h0, h1, h2, h3, h4, h5]
    simp only [perms3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring
  have ht_eta : e33Splits.get i = (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2) := rfl
  conv_rhs => rw [ht_eta]; dsimp only
  rw [← hp3_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hr_q : ∀ (q : Equiv.Perm (Fin 3)) (k : Fin 3),
      ((π * block33Perm p q) ⟨k.val, by omega⟩).val = pick3 t.1 t.2.1 t.2.2.1 (p k).val := fun q k => by
    have hk : k.val < 3 := k.isLt
    simp only [Equiv.Perm.mul_apply, block33Perm, Equiv.coe_fn_mk, hk, ↓reduceDIte, π, perm6OfTuple_val]
    generalize p k = x; fin_cases x <;> rfl
  have habc_q : ∀ (q : Equiv.Perm (Fin 3)) (k : Fin 3),
      ((π * block33Perm p q) ⟨k.val + 3, by omega⟩).val = ![t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2] (q k) := fun q k => by
    have hge : ¬ (k.val + 3 < 3) := by omega
    simp only [Equiv.Perm.mul_apply, block33Perm, Equiv.coe_fn_mk, hge, ↓reduceDIte, Nat.add_sub_cancel, π, perm6OfTuple_val]
    generalize q k = x; fin_cases x <;> rfl
  let r0 := pick3 t.1 t.2.1 t.2.2.1 (p 0).val
  let r1 := pick3 t.1 t.2.1 t.2.2.1 (p 1).val
  let r2 := pick3 t.1 t.2.1 t.2.2.1 (p 2).val
  have hterm : ∀ q : Equiv.Perm (Fin 3),
      rawWSOS m d (fun u v => h.toRel ((π * block33Perm p q) u) ((π * block33Perm p q) v)) =
      let cc := h.code3 r0 r1 r2
      let va := ![t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2] (q 0)
      let vb := ![t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2] (q 1)
      let vc := ![t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2] (q 2)
      let sw3 := sinkWeight m d (h.edge vc r0 || h.edge vc r1 || h.edge vc r2) (h.edge r0 vc && h.edge r1 vc && h.edge r2 vc)
      let sw02 := sinkWeight m d (h.edge vc r0 || h.edge vc r2) (h.edge r0 vc && h.edge r2 vc)
      let sw21 := sinkWeight m d (h.edge vc r2 || h.edge vc r1) (h.edge r2 vc && h.edge r1 vc)
      let sw20 := sinkWeight m d (h.edge vc r2 || h.edge vc r0) (h.edge r2 vc && h.edge r0 vc)
      if cc == 12 then
        (PSD.Qfn_wsos_t3_2_fsig (R8Tree.get2 0 T3FlagIdxTree_2 (h.code4_3 r0 r1 r2 va))
                                (R8Tree.get2 0 T3FlagIdxTree_2 (h.code4_3 r0 r1 r2 vb))).toInt * sw3 +
        (PSD.Qfn_wsos_t3_2_fbeta_0to2 (R8Tree.get2 0 T3FlagIdxTree_2 (h.code4_3 r0 r1 r2 va))
                                      (R8Tree.get2 0 T3FlagIdxTree_2 (h.code4_3 r0 r1 r2 vb))).toInt * sw02
      else if cc == 21 then
        (PSD.Qfn_wsos_t3_3_fbeta_0to2 (R8Tree.get2 0 T3FlagIdxTree_3 (h.code4_3 r0 r1 r2 va))
                                      (R8Tree.get2 0 T3FlagIdxTree_3 (h.code4_3 r0 r1 r2 vb))).toInt * sw02 +
        (PSD.Qfn_wsos_t3_3_fbeta_2to1 (R8Tree.get2 0 T3FlagIdxTree_3 (h.code4_3 r0 r1 r2 va))
                                      (R8Tree.get2 0 T3FlagIdxTree_3 (h.code4_3 r0 r1 r2 vb))).toInt * sw21
      else if cc == 24 then
        (PSD.Qfn_wsos_t3_4_fbeta_2to0 (R8Tree.get2 0 T3FlagIdxTree_4 (h.code4_3 r0 r1 r2 va))
                                      (R8Tree.get2 0 T3FlagIdxTree_4 (h.code4_3 r0 r1 r2 vb))).toInt * sw20
      else if cc == 13 then
        (PSD.Qfn_wsos_t3_5_fsig (R8Tree.get2 0 T3FlagIdxTree_5 (h.code4_3 r0 r1 r2 va))
                                (R8Tree.get2 0 T3FlagIdxTree_5 (h.code4_3 r0 r1 r2 vb))).toInt * sw3 +
        (PSD.Qfn_wsos_t3_5_fbeta_0to2 (R8Tree.get2 0 T3FlagIdxTree_5 (h.code4_3 r0 r1 r2 va))
                                      (R8Tree.get2 0 T3FlagIdxTree_5 (h.code4_3 r0 r1 r2 vb))).toInt * sw02
      else 0 := by
    intro q
    unfold rawWSOS; dsimp only
    have h0 : ((π * block33Perm p q) 0).val = r0 := hr_q q 0
    have h1 : ((π * block33Perm p q) 1).val = r1 := hr_q q 1
    have h2 : ((π * block33Perm p q) 2).val = r2 := hr_q q 2
    have h3 : ((π * block33Perm p q) 3).val = ![t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2] (q 0) := habc_q q 0
    have h4 : ((π * block33Perm p q) 4).val = ![t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2] (q 1) := habc_q q 1
    have h5 : ((π * block33Perm p q) 5).val = ![t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2] (q 2) := habc_q q 2
    have hc012 : (G6.ofRel (fun u v => h.toRel ((π * block33Perm p q) u) ((π * block33Perm p q) v))).code3 0 1 2 = h.code3 r0 r1 r2 :=
      (ofRel_perm_code3 h (π * block33Perm p q) 0 1 2).trans (by rw [h0, h1, h2])
    have hc3' : (G6.ofRel (fun u v => h.toRel ((π * block33Perm p q) u) ((π * block33Perm p q) v))).code4_3 0 1 2 3 =
        h.code4_3 r0 r1 r2 (![t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2] (q 0)) :=
      (ofRel_perm_code4_3 h (π * block33Perm p q) 0 1 2 3).trans (by rw [h0, h1, h2, h3])
    have hc4' : (G6.ofRel (fun u v => h.toRel ((π * block33Perm p q) u) ((π * block33Perm p q) v))).code4_3 0 1 2 4 =
        h.code4_3 r0 r1 r2 (![t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2] (q 1)) :=
      (ofRel_perm_code4_3 h (π * block33Perm p q) 0 1 2 4).trans (by rw [h0, h1, h2, h4])
    rw [hc012, hc3', hc4']
    simp only [G6.toRel, h0, h1, h2, h5]
  refine (Finset.sum_congr rfl fun q _ => hterm q).trans ?_
  change _ = wsosTerm r0 r1 r2 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2
  dsimp only [wsosTerm]
  have hmap_idx : ∀ (tr : R8Tree Nat) (k : Fin 3),
      R8Tree.get2 0 tr (h.code4_3 r0 r1 r2 (![t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2] k)) =
      ![R8Tree.get2 0 tr (h.code4_3 r0 r1 r2 t.2.2.2.1),
        R8Tree.get2 0 tr (h.code4_3 r0 r1 r2 t.2.2.2.2.1),
        R8Tree.get2 0 tr (h.code4_3 r0 r1 r2 t.2.2.2.2.2)] k := fun tr k => by fin_cases k <;> rfl
  by_cases h12 : h.code3 r0 r1 r2 = 12
  · simp only [h12, beq_self_eq_true, ↓reduceIte, hmap_idx]
  · by_cases h21 : h.code3 r0 r1 r2 = 21
    · simp only [h21, show (21 == 12) = false by rfl, show ¬ ((21 : Nat) = 12) by decide,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hmap_idx]
    · by_cases h24 : h.code3 r0 r1 r2 = 24
      · simp only [h24, show (24 == 12) = false by rfl, show (24 == 21) = false by rfl,
          show ¬ ((24 : Nat) = 12) by decide, show ¬ ((24 : Nat) = 21) by decide,
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hmap_idx]
      · by_cases h13 : h.code3 r0 r1 r2 = 13
        · simp only [h13, show (13 == 12) = false by rfl, show (13 == 21) = false by rfl,
            show (13 == 24) = false by rfl, show ¬ ((13 : Nat) = 12) by decide,
            show ¬ ((13 : Nat) = 21) by decide, show ¬ ((13 : Nat) = 24) by decide,
            beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hmap_idx]
        · have b12 : (h.code3 r0 r1 r2 == 12) = false := beq_false_of_ne h12
          have b21 : (h.code3 r0 r1 r2 == 21) = false := beq_false_of_ne h21
          have b24 : (h.code3 r0 r1 r2 == 24) = false := beq_false_of_ne h24
          have b13 : (h.code3 r0 r1 r2 == 13) = false := beq_false_of_ne h13
          simp only [b12, b21, b24, b13, h12, h21, h24, h13, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero]

end Part4WSOS

section Part5T4

private theorem getQt4_symm_of_idx (t : Nat) (ht : t < 32) (c1 c2 : Nat) :
    (getQt4 t (getT4FlagIdx t c1) (getT4FlagIdx t c2)).toInt =
      (getQt4 t (getT4FlagIdx t c2) (getT4FlagIdx t c1)).toInt := by
  have hlt : ∀ {M : Nat} {tr : R8Tree Nat}, 0 < M → R8Tree.allOk (fun v => Nat.blt v M) tr = true →
      ∀ x, R8Tree.get3 0 tr x < M := fun hM hok x =>
    Nat.blt_eq.mp (R8Tree.get3_ok (p := fun v => Nat.blt v _) (Nat.blt_eq.mpr hM) hok x)
  have ht_cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨
      t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨
      t = 16 ∨ t = 17 ∨ t = 18 ∨ t = 19 ∨ t = 20 ∨ t = 21 ∨ t = 22 ∨ t = 23 ∨
      t = 24 ∨ t = 25 ∨ t = 26 ∨ t = 27 ∨ t = 28 ∨ t = 29 ∨ t = 30 ∨ t = 31 := by omega
  rcases ht_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [getT4FlagIdx_eq_0, getT4FlagIdx_eq_0, getQt4_eq_0, getQt4_eq_0]; exact q_symm_of_vvt PSD.Q_eq_VVT_t4_0 ⟨_, hlt (by omega) t4FlagIdx_0_lt c1⟩ ⟨_, hlt (by omega) t4FlagIdx_0_lt c2⟩
  · rw [getT4FlagIdx_eq_1, getT4FlagIdx_eq_1, getQt4_eq_1, getQt4_eq_1]; exact q_symm_of_vvt PSD.Q_eq_VVT_t4_1 ⟨_, hlt (by omega) t4FlagIdx_1_lt c1⟩ ⟨_, hlt (by omega) t4FlagIdx_1_lt c2⟩
  · rw [getT4FlagIdx_eq_2, getT4FlagIdx_eq_2, getQt4_eq_2, getQt4_eq_2]; exact q_symm_of_vvt PSD.Q_eq_VVT_t4_2 ⟨_, hlt (by omega) t4FlagIdx_2_lt c1⟩ ⟨_, hlt (by omega) t4FlagIdx_2_lt c2⟩
  · rw [getT4FlagIdx_eq_3, getT4FlagIdx_eq_3, getQt4_eq_3, getQt4_eq_3]; exact q_symm_of_vvt PSD.Q_eq_VVT_t4_3 ⟨_, hlt (by omega) t4FlagIdx_3_lt c1⟩ ⟨_, hlt (by omega) t4FlagIdx_3_lt c2⟩
  · rw [getT4FlagIdx_eq_4, getT4FlagIdx_eq_4, getQt4_eq_4, getQt4_eq_4]; exact q_symm_of_vvt PSD.Q_eq_VVT_t4_4 ⟨_, hlt (by omega) t4FlagIdx_4_lt c1⟩ ⟨_, hlt (by omega) t4FlagIdx_4_lt c2⟩
  · rw [getT4FlagIdx_eq_5, getT4FlagIdx_eq_5, getQt4_eq_5, getQt4_eq_5]; exact q_symm_of_vvt PSD.Q_eq_VVT_t4_5 ⟨_, hlt (by omega) t4FlagIdx_5_lt c1⟩ ⟨_, hlt (by omega) t4FlagIdx_5_lt c2⟩
  · rw [getT4FlagIdx_eq_6, getT4FlagIdx_eq_6, getQt4_eq_6, getQt4_eq_6]; exact q_symm_of_vvt PSD.Q_eq_VVT_t4_6 ⟨_, hlt (by omega) t4FlagIdx_6_lt c1⟩ ⟨_, hlt (by omega) t4FlagIdx_6_lt c2⟩
  · rw [getT4FlagIdx_eq_7, getT4FlagIdx_eq_7, getQt4_eq_7, getQt4_eq_7]; exact q_symm_of_vvt PSD.Q_eq_VVT_t4_7 ⟨_, hlt (by omega) t4FlagIdx_7_lt c1⟩ ⟨_, hlt (by omega) t4FlagIdx_7_lt c2⟩
  · rw [getT4FlagIdx_eq_8, getT4FlagIdx_eq_8, getQt4_eq_8, getQt4_eq_8]; exact q_symm_of_vvt PSD.Q_eq_VVT_t4_8 ⟨_, hlt (by omega) t4FlagIdx_8_lt c1⟩ ⟨_, hlt (by omega) t4FlagIdx_8_lt c2⟩
  · rw [getT4FlagIdx_eq_9, getT4FlagIdx_eq_9, getQt4_eq_9, getQt4_eq_9]; exact q_symm_of_vvt PSD.Q_eq_VVT_t4_9 ⟨_, hlt (by omega) t4FlagIdx_9_lt c1⟩ ⟨_, hlt (by omega) t4FlagIdx_9_lt c2⟩
  · rw [getT4FlagIdx_eq_10, getT4FlagIdx_eq_10, getQt4_eq_10, getQt4_eq_10]; exact q_symm_of_vvt PSD.Q_eq_VVT_t4_10 ⟨_, hlt (by omega) t4FlagIdx_10_lt c1⟩ ⟨_, hlt (by omega) t4FlagIdx_10_lt c2⟩
  · rw [getT4FlagIdx_eq_11, getT4FlagIdx_eq_11, getQt4_eq_11, getQt4_eq_11]; exact q_symm_of_vvt PSD.Q_eq_VVT_t4_11 ⟨_, hlt (by omega) t4FlagIdx_11_lt c1⟩ ⟨_, hlt (by omega) t4FlagIdx_11_lt c2⟩
  · rw [getT4FlagIdx_eq_12, getT4FlagIdx_eq_12, getQt4_eq_12, getQt4_eq_12]; exact q_symm_of_vvt PSD.Q_eq_VVT_t4_12 ⟨_, hlt (by omega) t4FlagIdx_12_lt c1⟩ ⟨_, hlt (by omega) t4FlagIdx_12_lt c2⟩
  · rw [getT4FlagIdx_eq_13, getT4FlagIdx_eq_13, getQt4_eq_13, getQt4_eq_13]; exact q_symm_of_vvt PSD.Q_eq_VVT_t4_13 ⟨_, hlt (by omega) t4FlagIdx_13_lt c1⟩ ⟨_, hlt (by omega) t4FlagIdx_13_lt c2⟩
  · rw [getT4FlagIdx_eq_14, getT4FlagIdx_eq_14, getQt4_eq_14, getQt4_eq_14]; exact q_symm_of_vvt PSD.Q_eq_VVT_t4_14 ⟨_, hlt (by omega) t4FlagIdx_14_lt c1⟩ ⟨_, hlt (by omega) t4FlagIdx_14_lt c2⟩
  · rw [getT4FlagIdx_eq_15, getT4FlagIdx_eq_15, getQt4_eq_15, getQt4_eq_15]; exact q_symm_of_vvt PSD.Q_eq_VVT_t4_15 ⟨_, hlt (by omega) t4FlagIdx_15_lt c1⟩ ⟨_, hlt (by omega) t4FlagIdx_15_lt c2⟩
  · rw [getT4FlagIdx_eq_16, getT4FlagIdx_eq_16, getQt4_eq_16, getQt4_eq_16]; exact q_symm_of_vvt PSD.Q_eq_VVT_t4_16 ⟨_, hlt (by omega) t4FlagIdx_16_lt c1⟩ ⟨_, hlt (by omega) t4FlagIdx_16_lt c2⟩
  · rw [getT4FlagIdx_eq_17, getT4FlagIdx_eq_17, getQt4_eq_17, getQt4_eq_17]; exact q_symm_of_vvt PSD.Q_eq_VVT_t4_17 ⟨_, hlt (by omega) t4FlagIdx_17_lt c1⟩ ⟨_, hlt (by omega) t4FlagIdx_17_lt c2⟩
  · rw [getT4FlagIdx_eq_18, getT4FlagIdx_eq_18, getQt4_eq_18, getQt4_eq_18]; exact q_symm_of_vvt PSD.Q_eq_VVT_t4_18 ⟨_, hlt (by omega) t4FlagIdx_18_lt c1⟩ ⟨_, hlt (by omega) t4FlagIdx_18_lt c2⟩
  · rw [getT4FlagIdx_eq_19, getT4FlagIdx_eq_19, getQt4_eq_19, getQt4_eq_19]; exact q_symm_of_vvt PSD.Q_eq_VVT_t4_19 ⟨_, hlt (by omega) t4FlagIdx_19_lt c1⟩ ⟨_, hlt (by omega) t4FlagIdx_19_lt c2⟩
  · rw [getT4FlagIdx_eq_20, getT4FlagIdx_eq_20, getQt4_eq_20, getQt4_eq_20]; exact q_symm_of_vvt PSD.Q_eq_VVT_t4_20 ⟨_, hlt (by omega) t4FlagIdx_20_lt c1⟩ ⟨_, hlt (by omega) t4FlagIdx_20_lt c2⟩
  · rw [getT4FlagIdx_eq_21, getT4FlagIdx_eq_21, getQt4_eq_21, getQt4_eq_21]; exact q_symm_of_vvt PSD.Q_eq_VVT_t4_21 ⟨_, hlt (by omega) t4FlagIdx_21_lt c1⟩ ⟨_, hlt (by omega) t4FlagIdx_21_lt c2⟩
  · rw [getT4FlagIdx_eq_22, getT4FlagIdx_eq_22, getQt4_eq_22, getQt4_eq_22]; exact q_symm_of_vvt PSD.Q_eq_VVT_t4_22 ⟨_, hlt (by omega) t4FlagIdx_22_lt c1⟩ ⟨_, hlt (by omega) t4FlagIdx_22_lt c2⟩
  · rw [getT4FlagIdx_eq_23, getT4FlagIdx_eq_23, getQt4_eq_23, getQt4_eq_23]; exact q_symm_of_vvt PSD.Q_eq_VVT_t4_23 ⟨_, hlt (by omega) t4FlagIdx_23_lt c1⟩ ⟨_, hlt (by omega) t4FlagIdx_23_lt c2⟩
  · rw [getT4FlagIdx_eq_24, getT4FlagIdx_eq_24, getQt4_eq_24, getQt4_eq_24]; exact q_symm_of_vvt PSD.Q_eq_VVT_t4_24 ⟨_, hlt (by omega) t4FlagIdx_24_lt c1⟩ ⟨_, hlt (by omega) t4FlagIdx_24_lt c2⟩
  · rw [getT4FlagIdx_eq_25, getT4FlagIdx_eq_25, getQt4_eq_25, getQt4_eq_25]; exact q_symm_of_vvt PSD.Q_eq_VVT_t4_25 ⟨_, hlt (by omega) t4FlagIdx_25_lt c1⟩ ⟨_, hlt (by omega) t4FlagIdx_25_lt c2⟩
  · rw [getT4FlagIdx_eq_26, getT4FlagIdx_eq_26, getQt4_eq_26, getQt4_eq_26]; exact q_symm_of_vvt PSD.Q_eq_VVT_t4_26 ⟨_, hlt (by omega) t4FlagIdx_26_lt c1⟩ ⟨_, hlt (by omega) t4FlagIdx_26_lt c2⟩
  · rw [getT4FlagIdx_eq_27, getT4FlagIdx_eq_27, getQt4_eq_27, getQt4_eq_27]; exact q_symm_of_vvt PSD.Q_eq_VVT_t4_27 ⟨_, hlt (by omega) t4FlagIdx_27_lt c1⟩ ⟨_, hlt (by omega) t4FlagIdx_27_lt c2⟩
  · rw [getT4FlagIdx_eq_28, getT4FlagIdx_eq_28, getQt4_eq_28, getQt4_eq_28]; exact q_symm_of_vvt PSD.Q_eq_VVT_t4_28 ⟨_, hlt (by omega) t4FlagIdx_28_lt c1⟩ ⟨_, hlt (by omega) t4FlagIdx_28_lt c2⟩
  · rw [getT4FlagIdx_eq_29, getT4FlagIdx_eq_29, getQt4_eq_29, getQt4_eq_29]; exact q_symm_of_vvt PSD.Q_eq_VVT_t4_29 ⟨_, hlt (by omega) t4FlagIdx_29_lt c1⟩ ⟨_, hlt (by omega) t4FlagIdx_29_lt c2⟩
  · rw [getT4FlagIdx_eq_30, getT4FlagIdx_eq_30, getQt4_eq_30, getQt4_eq_30]; exact q_symm_of_vvt PSD.Q_eq_VVT_t4_30 ⟨_, hlt (by omega) t4FlagIdx_30_lt c1⟩ ⟨_, hlt (by omega) t4FlagIdx_30_lt c2⟩
  · rw [getT4FlagIdx_eq_31, getT4FlagIdx_eq_31, getQt4_eq_31, getQt4_eq_31]; exact q_symm_of_vvt PSD.Q_eq_VVT_t4_31 ⟨_, hlt (by omega) t4FlagIdx_31_lt c1⟩ ⟨_, hlt (by omega) t4FlagIdx_31_lt c2⟩

private theorem ite_some_lt {b : Bool} {k t : Nat} {rest : Option Nat}
    (hk : k < 32) (hrest : rest = some t → t < 32)
    (h : (if b = true then some k else rest) = some t) : t < 32 := by
  cases b with
  | true => simp at h; omega
  | false => simp at h; exact hrest h

private theorem matchSig4_lt {cc t : Nat} (h : matchSig4 cc = some t) : t < 32 := by
  unfold matchSig4 at h
  repeat (refine ite_some_lt (by omega) (fun h => ?_) h)
  cases h

private theorem disj_in_out4 (h : G6)
    (hasymm : ∀ u v : Fin 6, h.edge u.val v.val = true → h.edge v.val u.val = false)
    {r0 r1 r2 r3 x : Nat} (hr0 : r0 < 6) (hr1 : r1 < 6) (hr2 : r2 < 6) (hr3 : r3 < 6) (hx : x < 6) :
    ¬ ((h.edge x r0 || h.edge x r1 || h.edge x r2 || h.edge x r3) = true ∧
       (h.edge r0 x && h.edge r1 x && h.edge r2 x && h.edge r3 x) = true) := by
  rintro ⟨hin, hout⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hin hout
  rcases hin with ((h0 | h1) | h2) | h3
  · exact Bool.false_ne_true ((hasymm ⟨r0, hr0⟩ ⟨x, hx⟩ hout.1.1.1).symm.trans h0)
  · exact Bool.false_ne_true ((hasymm ⟨r1, hr1⟩ ⟨x, hx⟩ hout.1.1.2).symm.trans h1)
  · exact Bool.false_ne_true ((hasymm ⟨r2, hr2⟩ ⟨x, hx⟩ hout.1.2).symm.trans h2)
  · exact Bool.false_ne_true ((hasymm ⟨r3, hr3⟩ ⟨x, hx⟩ hout.2).symm.trans h3)

private theorem evalAB_evalSinkT4 (m d : ℕ) (h : G6)
    (hasymm : ∀ u v : Fin 6, h.edge u.val v.val = true → h.edge v.val u.val = false)
    (r0 r1 r2 r3 a b i1 i2 : Nat)
    (hr0 : r0 < 6) (hr1 : r1 < 6) (hr2 : r2 < 6) (hr3 : r3 < 6) (ha : a < 6) (hb : b < 6)
    (yTree : R8Tree Nat) (g3 : Nat × Nat × Nat) (st : ABVal) :
    evalAB m d (evalSinkT4 h r0 r1 r2 r3 a b i1 i2 yTree g3 st) =
      evalAB m d st +
      let inA := h.edge a r0 || h.edge a r1 || h.edge a r2 || h.edge a r3
      let outA := h.edge r0 a && h.edge r1 a && h.edge r2 a && h.edge r3 a
      let inB := h.edge b r0 || h.edge b r1 || h.edge b r2 || h.edge b r3
      let outB := h.edge r0 b && h.edge r1 b && h.edge r2 b && h.edge r3 b
      let (pi, wi, mui) := g3
      (((R8Tree.get3 (0 : Nat) yTree i1 : Nat) : ℤ) * sinkWeight m d inB outB +
       ((pi : ℤ) * (m : ℤ) + (if outA && outB && !h.edge a b && !h.edge b a then (wi : ℤ) * (m : ℤ) else 0) +
        (mui : ℤ) * ((if !inA && !outA then (m : ℤ) else 0) - (d : ℤ)))) +
      (((R8Tree.get3 (0 : Nat) yTree i2 : Nat) : ℤ) * sinkWeight m d inA outA +
       ((pi : ℤ) * (m : ℤ) + (if outB && outA && !h.edge b a && !h.edge a b then (wi : ℤ) * (m : ℤ) else 0) +
        (mui : ℤ) * ((if !inB && !outB then (m : ℤ) else 0) - (d : ℤ)))) := by
  rcases g3 with ⟨pi, wi, mui⟩
  unfold evalSinkT4 sinkWeight
  have hstep_y : ∀ (acc : ABVal) (y : Nat) (inX outX : Bool),
      ¬ (inX = true ∧ outX = true) →
      evalAB m d (if y == 0 then acc else if !inX then (if !outX then (acc.addApos y).addBneg y else acc) else acc.addBneg y) =
      evalAB m d acc + (y : ℤ) * ((if !inX && !outX then (m : ℤ) else 0) - (if !outX then (d : ℤ) else 0)) := by
    intro acc y inX outX hdisj
    by_cases hy : y = 0
    · subst hy; simp
    · have hb0 : (y == 0) = false := beq_false_of_ne hy
      simp only [hb0, Bool.false_eq_true, ↓reduceIte]
      cases inX <;> cases outX
      · simp [evalAB_addApos, evalAB_addBneg]; ring
      · simp
      · simp [evalAB_addBneg]; ring
      · exact absurd ⟨rfl, rfl⟩ hdisj
  have hdisjA := disj_in_out4 h hasymm hr0 hr1 hr2 hr3 ha
  have hdisjB := disj_in_out4 h hasymm hr0 hr1 hr2 hr3 hb
  have hchi_sym : (h.edge r0 b && h.edge r1 b && h.edge r2 b && h.edge r3 b &&
      (h.edge r0 a && h.edge r1 a && h.edge r2 a && h.edge r3 a) && !h.edge b a && !h.edge a b) =
      (h.edge r0 a && h.edge r1 a && h.edge r2 a && h.edge r3 a &&
      (h.edge r0 b && h.edge r1 b && h.edge r2 b && h.edge r3 b) && !h.edge a b && !h.edge b a) := by
    cases (h.edge r0 a && h.edge r1 a && h.edge r2 a && h.edge r3 a) <;>
    cases (h.edge r0 b && h.edge r1 b && h.edge r2 b && h.edge r3 b) <;>
    cases h.edge a b <;> cases h.edge b a <;> rfl
  dsimp only
  rw [hchi_sym]
  generalize (h.edge a r0 || h.edge a r1 || h.edge a r2 || h.edge a r3) = inA at hdisjA ⊢
  generalize (h.edge r0 a && h.edge r1 a && h.edge r2 a && h.edge r3 a) = outA at hdisjA ⊢
  generalize (h.edge b r0 || h.edge b r1 || h.edge b r2 || h.edge b r3) = inB at hdisjB ⊢
  generalize (h.edge r0 b && h.edge r1 b && h.edge r2 b && h.edge r3 b) = outB at hdisjB ⊢
  generalize (outA && outB && !h.edge a b && !h.edge b a) = isChi
  have hsyB := fun acc => hstep_y acc (R8Tree.get3 0 yTree i1) inB outB hdisjB
  have hsyA := fun acc => hstep_y acc (R8Tree.get3 0 yTree i2) inA outA hdisjA
  cases isChi <;> cases inA <;> cases outA <;> cases inB <;> cases outB <;>
  (simp only [Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, ↓reduceIte, Bool.false_eq_true] at hsyA hsyB ⊢
   simp only [evalAB_addApos, evalAB_addBneg, hsyA, hsyB, Nat.cast_mul, Nat.cast_ofNat]
   ring)

private theorem checkT4MatchRange_sound {lo n : Nat} (h : checkT4MatchRange lo n = true) :
    ∀ c, lo ≤ c → c < lo + n → R8Tree.get4 [] T4MatchTree c = expectedT4Matches c := by
  unfold checkT4MatchRange at h
  induction n generalizing lo with
  | zero => intro c hlo hhi; omega
  | succ k ih =>
    unfold checkT4MatchRange.go at h; simp only [Bool.and_eq_true] at h
    intro c hlo hhi
    by_cases heq : c = lo
    · subst heq; exact beq_iff_eq.mp h.1
    · exact ih h.2 c (by omega) (by omega)

private theorem t4Match_exact (c : Nat) (hc : c < 729) :
    R8Tree.get4 [] T4MatchTree c = expectedT4Matches c := by
  if h0 : c < 95 then exact checkT4MatchRange_sound t4Match_exact_0 c (by omega) h0
  else if h1 : c < 190 then exact checkT4MatchRange_sound t4Match_exact_95 c (by omega) h1
  else if h2 : c < 285 then exact checkT4MatchRange_sound t4Match_exact_190 c (by omega) h2
  else if h3 : c < 380 then exact checkT4MatchRange_sound t4Match_exact_285 c (by omega) h3
  else if h4 : c < 475 then exact checkT4MatchRange_sound t4Match_exact_380 c (by omega) h4
  else if h5 : c < 570 then exact checkT4MatchRange_sound t4Match_exact_475 c (by omega) h5
  else if h6 : c < 665 then exact checkT4MatchRange_sound t4Match_exact_570 c (by omega) h6
  else exact checkT4MatchRange_sound t4Match_exact_665 c (by omega) (by omega)

private theorem perms4_len : perms4.length = 24 := rfl
private theorem perms4_valid : perms4.all (fun (a, b, c, d) =>
    Nat.blt a 4 && Nat.blt b 4 && Nat.blt c 4 && Nat.blt d 4 &&
    (pow2_6 a + pow2_6 b + pow2_6 c + pow2_6 d == 15)) = true := rfl
private theorem perms4_nodup :
    checkNodupNat (perms4.map (fun (a, b, c, d) => a + 4 * (b + 4 * (c + 4 * d)))) = true := rfl

private theorem pow2_6_sum_15_inj {a b c d : Nat}
    (ha : a < 4) (hb : b < 4) (hc : c < 4) (hd : d < 4)
    (hsum : pow2_6 a + pow2_6 b + pow2_6 c + pow2_6 d = 15) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases ‹a = 0 ∨ _› with rfl | rfl | rfl | rfl <;>
  rcases ‹b = 0 ∨ _› with rfl | rfl | rfl | rfl <;>
  rcases ‹c = 0 ∨ _› with rfl | rfl | rfl | rfl <;>
  rcases ‹d = 0 ∨ _› with rfl | rfl | rfl | rfl <;>
  simp [pow2_6] at hsum <;> omega

private theorem sum_perm4_eq_list (F : (Nat × Nat × Nat × Nat) → ℤ) :
    ∑ p : Equiv.Perm (Fin 4), F ((p 0).val, (p 1).val, (p 2).val, (p 3).val) = (perms4.map F).sum := by
  let toPerm (i : Fin perms4.length) : Equiv.Perm (Fin 4) :=
    let t := perms4.get i
    have hv := List.all_eq_true.mp perms4_valid _ (List.get_mem _ i)
    have ⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, hsum⟩ : (((t.1 < 4 ∧ t.2.1 < 4) ∧ t.2.2.1 < 4) ∧ t.2.2.2 < 4) ∧
        pow2_6 t.1 + pow2_6 t.2.1 + pow2_6 t.2.2.1 + pow2_6 t.2.2.2 = 15 := by
      simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at hv; exact hv
    have ⟨h01, h02, h03, h12, h13, h23⟩ := pow2_6_sum_15_inj ha hb hc hd hsum
    permOfInj (fun k : Fin 4 => ⟨pick4 t.1 t.2.1 t.2.2.1 t.2.2.2 k.val, by fin_cases k <;> simp [pick4] <;> omega⟩)
      fun u v huv => by
        have h' := congrArg Fin.val huv
        fin_cases u <;> fin_cases v <;> simp [pick4] at h' ⊢ <;> omega
  have hval : ∀ (i : Fin perms4.length),
      (toPerm i 0).val = (perms4.get i).1 ∧
      (toPerm i 1).val = (perms4.get i).2.1 ∧
      (toPerm i 2).val = (perms4.get i).2.2.1 ∧
      (toPerm i 3).val = (perms4.get i).2.2.2 := fun i => ⟨rfl, rfl, rfl, rfl⟩
  have hinj : Function.Injective toPerm := by
    have hnd := get_injective_of_map_nodup perms4 (fun (a, b, c, d) => a + 4 * (b + 4 * (c + 4 * d))) perms4_nodup
    intro i j hij
    have h0 := (hval i).1.symm.trans ((congrArg (fun ρ : Equiv.Perm (Fin 4) => (ρ 0).val) hij).trans (hval j).1)
    have h1 := (hval i).2.1.symm.trans ((congrArg (fun ρ : Equiv.Perm (Fin 4) => (ρ 1).val) hij).trans (hval j).2.1)
    have h2 := (hval i).2.2.1.symm.trans ((congrArg (fun ρ : Equiv.Perm (Fin 4) => (ρ 2).val) hij).trans (hval j).2.2.1)
    have h3 := (hval i).2.2.2.symm.trans ((congrArg (fun ρ : Equiv.Perm (Fin 4) => (ρ 3).val) hij).trans (hval j).2.2.2)
    exact hnd (by dsimp only; rw [h0, h1, h2, h3])
  have hbij : Function.Bijective toPerm :=
    (Fintype.bijective_iff_injective_and_card toPerm).mpr
      ⟨hinj, by simp [perms4_len, Fintype.card_perm, Fintype.card_fin]; decide⟩
  rw [← sum_fin_length_eq_list_map_sum]
  symm
  refine Fintype.sum_bijective toPerm hbij _ _ fun i => ?_
  have hv : ((toPerm i 0).val, (toPerm i 1).val, (toPerm i 2).val, (toPerm i 3).val) = perms4.get i := by
    rw [(hval i).1, (hval i).2.1, (hval i).2.2.1, (hval i).2.2.2]
  rw [hv]

set_option maxHeartbeats 400000 in
 
theorem sym_rawT4_eq (m d : ℕ) (h : G6)
    (hasymm : ∀ u v : Fin 6, h.edge u.val v.val = true → h.edge v.val u.val = false)
    (hc3 : ∀ u v w : Fin 6, h.edge u.val v.val = true → h.edge v.val w.val = true → h.edge w.val u.val = false) :
    ∑ π : Equiv.Perm (Fin 6), rawT4 m d (fun u v => h.toRel (π u) (π v)) =
      evalAB m d (sub4Splits.foldl (fun st (x0, x1, x2, x3, a, b) =>
        (R8Tree.get4 [] T4MatchTree (h.code4 x0 x1 x2 x3)).foldl (fun st' mt =>
          let t := mt % 64
          let q := mt / 64
          let r0 := pick4 x0 x1 x2 x3 (q % 4)
          let r1 := pick4 x0 x1 x2 x3 ((q / 4) % 4)
          let r2 := pick4 x0 x1 x2 x3 ((q / 16) % 4)
          let r3 := pick4 x0 x1 x2 x3 ((q / 64) % 4)
          let i1 := getT4FlagIdx t (h.code5_4 r0 r1 r2 r3 a)
          let i2 := getT4FlagIdx t (h.code5_4 r0 r1 r2 r3 b)
          let st' := st'.addA ((getQt4 t i1 i2).scale 2)
          if t == 6 then evalSinkT4 h r0 r1 r2 r3 a b i1 i2 T4SinkY6Tree_6 g3Cone_6 st'
          else if t == 12 then evalSinkT4 h r0 r1 r2 r3 a b i1 i2 T4SinkY6Tree_12 g3Cone_12 st'
          else if t == 22 then evalSinkT4 h r0 r1 r2 r3 a b i1 i2 T4SinkY6Tree_22 g3Cone_22 st'
          else if t == 24 then evalSinkT4 h r0 r1 r2 r3 a b i1 i2 T4SinkY6Tree_24 g3Cone_24 st'
          else if t == 27 then evalSinkT4 h r0 r1 r2 r3 a b i1 i2 T4SinkY6Tree_27 g3Cone_27 st'
          else if t == 31 then evalSinkT4 h r0 r1 r2 r3 a b i1 i2 T4SinkY6Tree_31 g3Cone_31 st'
          else st') st) ABVal.zero) := by
  let extraVal (r0 r1 r2 r3 a b i4 : Nat) (yTree : R8Tree Nat) (g3 : Nat × Nat × Nat) : ℤ :=
    let inA := h.edge a r0 || h.edge a r1 || h.edge a r2 || h.edge a r3
    let outA := h.edge r0 a && h.edge r1 a && h.edge r2 a && h.edge r3 a
    let inB := h.edge b r0 || h.edge b r1 || h.edge b r2 || h.edge b r3
    let outB := h.edge r0 b && h.edge r1 b && h.edge r2 b && h.edge r3 b
    let (pi, wi, mui) := g3
    ((R8Tree.get3 (0 : Nat) yTree i4 : Nat) : ℤ) * sinkWeight m d inB outB +
    ((pi : ℤ) * (m : ℤ) + (if outA && outB && !h.edge a b && !h.edge b a then (wi : ℤ) * (m : ℤ) else 0) +
     (mui : ℤ) * ((if !inA && !outA then (m : ℤ) else 0) - (d : ℤ)))
  let t4Pair (r0 r1 r2 r3 a b : Nat) : ℤ :=
    match matchSig4 (h.code4 r0 r1 r2 r3) with
    | none => 0
    | some t =>
      let i1 := getT4FlagIdx t (h.code5_4 r0 r1 r2 r3 a)
      let i2 := getT4FlagIdx t (h.code5_4 r0 r1 r2 r3 b)
      let e1 : ℤ :=
        if t == 6 then extraVal r0 r1 r2 r3 a b i1 T4SinkY6Tree_6 g3Cone_6
        else if t == 12 then extraVal r0 r1 r2 r3 a b i1 T4SinkY6Tree_12 g3Cone_12
        else if t == 22 then extraVal r0 r1 r2 r3 a b i1 T4SinkY6Tree_22 g3Cone_22
        else if t == 24 then extraVal r0 r1 r2 r3 a b i1 T4SinkY6Tree_24 g3Cone_24
        else if t == 27 then extraVal r0 r1 r2 r3 a b i1 T4SinkY6Tree_27 g3Cone_27
        else if t == 31 then extraVal r0 r1 r2 r3 a b i1 T4SinkY6Tree_31 g3Cone_31
        else 0
      let e2 : ℤ :=
        if t == 6 then extraVal r0 r1 r2 r3 b a i2 T4SinkY6Tree_6 g3Cone_6
        else if t == 12 then extraVal r0 r1 r2 r3 b a i2 T4SinkY6Tree_12 g3Cone_12
        else if t == 22 then extraVal r0 r1 r2 r3 b a i2 T4SinkY6Tree_22 g3Cone_22
        else if t == 24 then extraVal r0 r1 r2 r3 b a i2 T4SinkY6Tree_24 g3Cone_24
        else if t == 27 then extraVal r0 r1 r2 r3 b a i2 T4SinkY6Tree_27 g3Cone_27
        else if t == 31 then extraVal r0 r1 r2 r3 b a i2 T4SinkY6Tree_31 g3Cone_31
        else 0
      ((m : ℤ) * (getQt4 t i1 i2).toInt + e1) + ((m : ℤ) * (getQt4 t i2 i1).toInt + e2)
  rw [sum_perm6_by_sub4]
  have hinner : ∀ (x0 x1 x2 x3 a b : Nat) (hx0 : x0 < 6) (hx1 : x1 < 6) (hx2 : x2 < 6) (hx3 : x3 < 6) (ha : a < 6) (hb : b < 6) (st : ABVal),
      evalAB m d ((R8Tree.get4 [] T4MatchTree (h.code4 x0 x1 x2 x3)).foldl (fun st' mt =>
          let t := mt % 64
          let q := mt / 64
          let r0 := pick4 x0 x1 x2 x3 (q % 4)
          let r1 := pick4 x0 x1 x2 x3 ((q / 4) % 4)
          let r2 := pick4 x0 x1 x2 x3 ((q / 16) % 4)
          let r3 := pick4 x0 x1 x2 x3 ((q / 64) % 4)
          let i1 := getT4FlagIdx t (h.code5_4 r0 r1 r2 r3 a)
          let i2 := getT4FlagIdx t (h.code5_4 r0 r1 r2 r3 b)
          let st' := st'.addA ((getQt4 t i1 i2).scale 2)
          if t == 6 then evalSinkT4 h r0 r1 r2 r3 a b i1 i2 T4SinkY6Tree_6 g3Cone_6 st'
          else if t == 12 then evalSinkT4 h r0 r1 r2 r3 a b i1 i2 T4SinkY6Tree_12 g3Cone_12 st'
          else if t == 22 then evalSinkT4 h r0 r1 r2 r3 a b i1 i2 T4SinkY6Tree_22 g3Cone_22 st'
          else if t == 24 then evalSinkT4 h r0 r1 r2 r3 a b i1 i2 T4SinkY6Tree_24 g3Cone_24 st'
          else if t == 27 then evalSinkT4 h r0 r1 r2 r3 a b i1 i2 T4SinkY6Tree_27 g3Cone_27 st'
          else if t == 31 then evalSinkT4 h r0 r1 r2 r3 a b i1 i2 T4SinkY6Tree_31 g3Cone_31 st'
          else st') st) =
      evalAB m d st + (perms4.map (fun (p0, p1, p2, p3) =>
        t4Pair (pick4 x0 x1 x2 x3 p0) (pick4 x0 x1 x2 x3 p1) (pick4 x0 x1 x2 x3 p2) (pick4 x0 x1 x2 x3 p3) a b)).sum := by
    intro x0 x1 x2 x3 a b hx0 hx1 hx2 hx3 ha hb st
    rw [t4Match_exact _ (code4_lt h x0 x1 x2 x3)]
    have hedge := g6OfCode4_edge h hasymm ⟨x0, hx0⟩ ⟨x1, hx1⟩ ⟨x2, hx2⟩ ⟨x3, hx3⟩
    have hfree : isC3FreeSmall 4 (g6OfCode4 (h.code4 x0 x1 x2 x3)) = true := by
      refine isC3FreeSmall_of_no_tri 4 _ fun i j k hi hj hk hij hjk => ?_
      rw [hedge ⟨i, hi⟩ ⟨j, hj⟩] at hij; rw [hedge ⟨j, hj⟩ ⟨k, hk⟩] at hjk; rw [hedge ⟨k, hk⟩ ⟨i, hi⟩]
      exact hc3 _ _ _ hij hjk
    unfold expectedT4Matches
    simp only [hfree, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hcode_eq : ∀ p0 p1 p2 p3, p0 < 4 → p1 < 4 → p2 < 4 → p3 < 4 →
        (g6OfCode4 (h.code4 x0 x1 x2 x3)).code4 p0 p1 p2 p3 =
        h.code4 (pick4 x0 x1 x2 x3 p0) (pick4 x0 x1 x2 x3 p1) (pick4 x0 x1 x2 x3 p2) (pick4 x0 x1 x2 x3 p3) := by
      intro p0 p1 p2 p3 hp0 hp1 hp2 hp3
      have hp_eq : ∀ k (hk : k < 4), (![(⟨x0, hx0⟩ : Fin 6), ⟨x1, hx1⟩, ⟨x2, hx2⟩, ⟨x3, hx3⟩] ⟨k, hk⟩).val = pick4 x0 x1 x2 x3 k := by
        intro k hk; have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> rfl
      have htr : ∀ u v : Fin 4, (g6OfCode4 (h.code4 x0 x1 x2 x3)).trit u.val v.val =
          h.trit (pick4 x0 x1 x2 x3 u.val) (pick4 x0 x1 x2 x3 v.val) := fun u v => by
        unfold G6.trit; rw [hedge u v, hedge v u, hp_eq u.val u.isLt, hp_eq v.val v.isLt]
      let c4 := h.code4 x0 x1 x2 x3
      change (g6OfCode4 c4).code4 (⟨p0, hp0⟩ : Fin 4).val (⟨p1, hp1⟩ : Fin 4).val (⟨p2, hp2⟩ : Fin 4).val (⟨p3, hp3⟩ : Fin 4).val = _
      unfold G6.code4
      rw [htr ⟨p0, hp0⟩ ⟨p1, hp1⟩, htr ⟨p0, hp0⟩ ⟨p2, hp2⟩, htr ⟨p0, hp0⟩ ⟨p3, hp3⟩,
          htr ⟨p1, hp1⟩ ⟨p2, hp2⟩, htr ⟨p1, hp1⟩ ⟨p3, hp3⟩, htr ⟨p2, hp2⟩ ⟨p3, hp3⟩]
    have hfold_p4 : ∀ (L : List (Nat × Nat × Nat × Nat)) (init : ABVal),
        (∀ p ∈ L, p.1 < 4 ∧ p.2.1 < 4 ∧ p.2.2.1 < 4 ∧ p.2.2.2 < 4) →
        evalAB m d ((L.foldr (fun (p0, p1, p2, p3) acc =>
          match matchSig4 ((g6OfCode4 (h.code4 x0 x1 x2 x3)).code4 p0 p1 p2 p3) with
          | some t => (t + 64 * (p0 + 4 * p1 + 16 * p2 + 64 * p3)) :: acc
          | none => acc) []).foldl (fun st' mt =>
            let t := mt % 64
            let q := mt / 64
            let r0 := pick4 x0 x1 x2 x3 (q % 4)
            let r1 := pick4 x0 x1 x2 x3 ((q / 4) % 4)
            let r2 := pick4 x0 x1 x2 x3 ((q / 16) % 4)
            let r3 := pick4 x0 x1 x2 x3 ((q / 64) % 4)
            let i1 := getT4FlagIdx t (h.code5_4 r0 r1 r2 r3 a)
            let i2 := getT4FlagIdx t (h.code5_4 r0 r1 r2 r3 b)
            let st' := st'.addA ((getQt4 t i1 i2).scale 2)
            if t == 6 then evalSinkT4 h r0 r1 r2 r3 a b i1 i2 T4SinkY6Tree_6 g3Cone_6 st'
            else if t == 12 then evalSinkT4 h r0 r1 r2 r3 a b i1 i2 T4SinkY6Tree_12 g3Cone_12 st'
            else if t == 22 then evalSinkT4 h r0 r1 r2 r3 a b i1 i2 T4SinkY6Tree_22 g3Cone_22 st'
            else if t == 24 then evalSinkT4 h r0 r1 r2 r3 a b i1 i2 T4SinkY6Tree_24 g3Cone_24 st'
            else if t == 27 then evalSinkT4 h r0 r1 r2 r3 a b i1 i2 T4SinkY6Tree_27 g3Cone_27 st'
            else if t == 31 then evalSinkT4 h r0 r1 r2 r3 a b i1 i2 T4SinkY6Tree_31 g3Cone_31 st'
            else st') init) =
        evalAB m d init + (L.map (fun (p0, p1, p2, p3) =>
          t4Pair (pick4 x0 x1 x2 x3 p0) (pick4 x0 x1 x2 x3 p1) (pick4 x0 x1 x2 x3 p2) (pick4 x0 x1 x2 x3 p3) a b)).sum := by
      intro L; induction L with
      | nil => intro init _; simp
      | cons p rest ih =>
        intro init hL
        rcases p with ⟨p0, p1, p2, p3⟩
        have ⟨hp0, hp1, hp2, hp3⟩ := hL (p0, p1, p2, p3) (List.Mem.head _)
        dsimp only at hp0 hp1 hp2 hp3
        simp only [List.foldr_cons, List.map_cons, List.sum_cons]
        rw [hcode_eq p0 p1 p2 p3 hp0 hp1 hp2 hp3]
        cases hm : matchSig4 (h.code4 (pick4 x0 x1 x2 x3 p0) (pick4 x0 x1 x2 x3 p1) (pick4 x0 x1 x2 x3 p2) (pick4 x0 x1 x2 x3 p3)) with
        | none =>
          dsimp only [t4Pair]; rw [hm, ih init (fun q hq => hL q (List.Mem.tail _ hq))]; ring
        | some t =>
          have ht : t < 32 := matchSig4_lt hm
          have hd :
              (t + 64 * (p0 + 4 * p1 + 16 * p2 + 64 * p3)) % 64 = t ∧
              ((t + 64 * (p0 + 4 * p1 + 16 * p2 + 64 * p3)) / 64) % 4 = p0 ∧
              (((t + 64 * (p0 + 4 * p1 + 16 * p2 + 64 * p3)) / 64) / 4) % 4 = p1 ∧
              (((t + 64 * (p0 + 4 * p1 + 16 * p2 + 64 * p3)) / 64) / 16) % 4 = p2 ∧
              (((t + 64 * (p0 + 4 * p1 + 16 * p2 + 64 * p3)) / 64) / 64) % 4 = p3 := by omega
          simp only [List.foldl_cons, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2]
          rw [ih _ (fun q hq => hL q (List.Mem.tail _ hq))]
          dsimp only [t4Pair]; rw [hm]
          have hr0 : pick4 x0 x1 x2 x3 p0 < 6 := by dsimp only [pick4]; split <;> omega
          have hr1 : pick4 x0 x1 x2 x3 p1 < 6 := by dsimp only [pick4]; split <;> omega
          have hr2 : pick4 x0 x1 x2 x3 p2 < 6 := by dsimp only [pick4]; split <;> omega
          have hr3 : pick4 x0 x1 x2 x3 p3 < 6 := by dsimp only [pick4]; split <;> omega
          have hsym := getQt4_symm_of_idx t ht (h.code5_4 (pick4 x0 x1 x2 x3 p0) (pick4 x0 x1 x2 x3 p1) (pick4 x0 x1 x2 x3 p2) (pick4 x0 x1 x2 x3 p3) a) (h.code5_4 (pick4 x0 x1 x2 x3 p0) (pick4 x0 x1 x2 x3 p1) (pick4 x0 x1 x2 x3 p2) (pick4 x0 x1 x2 x3 p3) b)
          have hsink := fun i1 i2 yT g3 st0 => evalAB_evalSinkT4 m d h hasymm (pick4 x0 x1 x2 x3 p0) (pick4 x0 x1 x2 x3 p1) (pick4 x0 x1 x2 x3 p2) (pick4 x0 x1 x2 x3 p3) a b i1 i2 hr0 hr1 hr2 hr3 ha hb yT g3 st0
          by_cases h6 : t = 6
          · subst h6; simp only [beq_self_eq_true, ↓reduceIte, hsink, evalAB_addA, SVal.toInt_scale, extraVal]
            rw [← hsym]; ring
          · by_cases h12 : t = 12
            · subst h12; simp only [show (12 == 6) = false by rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hsink, evalAB_addA, SVal.toInt_scale, extraVal]
              rw [← hsym]; ring
            · by_cases h22 : t = 22
              · subst h22; simp only [show (22 == 6) = false by rfl, show (22 == 12) = false by rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hsink, evalAB_addA, SVal.toInt_scale, extraVal]
                rw [← hsym]; ring
              · by_cases h24 : t = 24
                · subst h24; simp only [show (24 == 6) = false by rfl, show (24 == 12) = false by rfl, show (24 == 22) = false by rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hsink, evalAB_addA, SVal.toInt_scale, extraVal]
                  rw [← hsym]; ring
                · by_cases h27 : t = 27
                  · subst h27; simp only [show (27 == 6) = false by rfl, show (27 == 12) = false by rfl, show (27 == 22) = false by rfl, show (27 == 24) = false by rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hsink, evalAB_addA, SVal.toInt_scale, extraVal]
                    rw [← hsym]; ring
                  · by_cases h31 : t = 31
                    · subst h31; simp only [show (31 == 6) = false by rfl, show (31 == 12) = false by rfl, show (31 == 22) = false by rfl, show (31 == 24) = false by rfl, show (31 == 27) = false by rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hsink, evalAB_addA, SVal.toInt_scale, extraVal]
                      rw [← hsym]; ring
                    · have b6 : (t == 6) = false := beq_false_of_ne h6
                      have b12 : (t == 12) = false := beq_false_of_ne h12
                      have b22 : (t == 22) = false := beq_false_of_ne h22
                      have b24 : (t == 24) = false := beq_false_of_ne h24
                      have b27 : (t == 27) = false := beq_false_of_ne h27
                      have b31 : (t == 31) = false := beq_false_of_ne h31
                      simp only [b6, b12, b22, b24, b27, b31, Bool.false_eq_true, ↓reduceIte, evalAB_addA, SVal.toInt_scale]
                      rw [← hsym]; ring
    exact hfold_p4 perms4 st (by decide)
  have houter : ∀ (L : List (Nat × Nat × Nat × Nat × Nat × Nat)) (init : ABVal),
      L.all isPerm6Tuple = true →
      evalAB m d (L.foldl (fun st (x0, x1, x2, x3, a, b) =>
        (R8Tree.get4 [] T4MatchTree (h.code4 x0 x1 x2 x3)).foldl (fun st' mt =>
          let t := mt % 64
          let q := mt / 64
          let r0 := pick4 x0 x1 x2 x3 (q % 4)
          let r1 := pick4 x0 x1 x2 x3 ((q / 4) % 4)
          let r2 := pick4 x0 x1 x2 x3 ((q / 16) % 4)
          let r3 := pick4 x0 x1 x2 x3 ((q / 64) % 4)
          let i1 := getT4FlagIdx t (h.code5_4 r0 r1 r2 r3 a)
          let i2 := getT4FlagIdx t (h.code5_4 r0 r1 r2 r3 b)
          let st' := st'.addA ((getQt4 t i1 i2).scale 2)
          if t == 6 then evalSinkT4 h r0 r1 r2 r3 a b i1 i2 T4SinkY6Tree_6 g3Cone_6 st'
          else if t == 12 then evalSinkT4 h r0 r1 r2 r3 a b i1 i2 T4SinkY6Tree_12 g3Cone_12 st'
          else if t == 22 then evalSinkT4 h r0 r1 r2 r3 a b i1 i2 T4SinkY6Tree_22 g3Cone_22 st'
          else if t == 24 then evalSinkT4 h r0 r1 r2 r3 a b i1 i2 T4SinkY6Tree_24 g3Cone_24 st'
          else if t == 27 then evalSinkT4 h r0 r1 r2 r3 a b i1 i2 T4SinkY6Tree_27 g3Cone_27 st'
          else if t == 31 then evalSinkT4 h r0 r1 r2 r3 a b i1 i2 T4SinkY6Tree_31 g3Cone_31 st'
          else st') st) init) =
      evalAB m d init + (L.map (fun (x0, x1, x2, x3, a, b) =>
        (perms4.map (fun (p0, p1, p2, p3) =>
          t4Pair (pick4 x0 x1 x2 x3 p0) (pick4 x0 x1 x2 x3 p1) (pick4 x0 x1 x2 x3 p2) (pick4 x0 x1 x2 x3 p3) a b)).sum)).sum := by
    intro L; induction L with
    | nil => intro init _; simp
    | cons t rest ih =>
      intro init hval
      rcases t with ⟨x0, x1, x2, x3, a, b⟩
      simp only [List.all_cons, Bool.and_eq_true] at hval
      have ⟨⟨hx0, hx1, hx2, hx3, ha, hb⟩, _⟩ := pow2_6_sum_63_inj6 hval.1
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih _ hval.2, hinner x0 x1 x2 x3 a b hx0 hx1 hx2 hx3 ha hb]
      ring
  rw [houter sub4Splits ABVal.zero sub4Splits_valid, evalAB_zero, zero_add, ← sum_fin_length_eq_list_map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let t := sub4Splits.get i
  let π := perm6OfTuple t (List.all_eq_true.mp sub4Splits_valid _ (List.get_mem _ _))
  have ht_eta : sub4Splits.get i = (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2) := rfl
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [ht_eta]; dsimp only
  rw [← sum_perm4_eq_list]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hsum2 : ∀ f : Equiv.Perm (Fin 2) → ℤ, ∑ q : Equiv.Perm (Fin 2), f q = f 1 + f (Equiv.swap 0 1) := by
    intro f
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    rw [huniv, Finset.sum_insert (by decide : (1 : Equiv.Perm (Fin 2)) ∉ ({Equiv.swap 0 1} : Finset _)), Finset.sum_singleton]
  rw [hsum2]
  have hr_q : ∀ (q : Equiv.Perm (Fin 2)) (k : Fin 4),
      ((π * block42Perm p q) ⟨k.val, by omega⟩).val = pick4 t.1 t.2.1 t.2.2.1 t.2.2.2.1 (p k).val := fun q k => by
    have hk : k.val < 4 := k.isLt
    simp only [Equiv.Perm.mul_apply, block42Perm, Equiv.coe_fn_mk, hk, ↓reduceDIte, π, perm6OfTuple_val]
    generalize p k = x; fin_cases x <;> rfl
  have hab1 : ((π * block42Perm p 1) 4).val = t.2.2.2.2.1 ∧ ((π * block42Perm p 1) 5).val = t.2.2.2.2.2 := by
    simp [Equiv.Perm.mul_apply, block42Perm, π, apply6]
  have hab2 : ((π * block42Perm p (Equiv.swap 0 1)) 4).val = t.2.2.2.2.2 ∧
      ((π * block42Perm p (Equiv.swap 0 1)) 5).val = t.2.2.2.2.1 := by
    simp [Equiv.Perm.mul_apply, block42Perm, π, apply6]
  let r0 := pick4 t.1 t.2.1 t.2.2.1 t.2.2.2.1 (p 0).val
  let r1 := pick4 t.1 t.2.1 t.2.2.1 t.2.2.2.1 (p 1).val
  let r2 := pick4 t.1 t.2.1 t.2.2.1 t.2.2.2.1 (p 2).val
  let r3 := pick4 t.1 t.2.1 t.2.2.1 t.2.2.2.1 (p 3).val
  have hev : ∀ (q : Equiv.Perm (Fin 2)) (va vb : Nat),
      ((π * block42Perm p q) 4).val = va → ((π * block42Perm p q) 5).val = vb →
      rawT4 m d (fun u v => h.toRel ((π * block42Perm p q) u) ((π * block42Perm p q) v)) =
        match matchSig4 (h.code4 r0 r1 r2 r3) with
        | none => 0
        | some s =>
          let i4 := getT4FlagIdx s (h.code5_4 r0 r1 r2 r3 va)
          let i5 := getT4FlagIdx s (h.code5_4 r0 r1 r2 r3 vb)
          let ext : ℤ :=
            if s == 6 then extraVal r0 r1 r2 r3 va vb i4 T4SinkY6Tree_6 g3Cone_6
            else if s == 12 then extraVal r0 r1 r2 r3 va vb i4 T4SinkY6Tree_12 g3Cone_12
            else if s == 22 then extraVal r0 r1 r2 r3 va vb i4 T4SinkY6Tree_22 g3Cone_22
            else if s == 24 then extraVal r0 r1 r2 r3 va vb i4 T4SinkY6Tree_24 g3Cone_24
            else if s == 27 then extraVal r0 r1 r2 r3 va vb i4 T4SinkY6Tree_27 g3Cone_27
            else if s == 31 then extraVal r0 r1 r2 r3 va vb i4 T4SinkY6Tree_31 g3Cone_31
            else 0
          (m : ℤ) * (getQt4 s i4 i5).toInt + ext := by
    intro q va vb hva hvb
    unfold rawT4; dsimp only
    have h0 : ((π * block42Perm p q) 0).val = r0 := hr_q q 0
    have h1 : ((π * block42Perm p q) 1).val = r1 := hr_q q 1
    have h2 : ((π * block42Perm p q) 2).val = r2 := hr_q q 2
    have h3 : ((π * block42Perm p q) 3).val = r3 := hr_q q 3
    have hc4 : (G6.ofRel (fun u v => h.toRel ((π * block42Perm p q) u) ((π * block42Perm p q) v))).code4 0 1 2 3 =
        h.code4 r0 r1 r2 r3 :=
      (ofRel_perm_code4 h (π * block42Perm p q) 0 1 2 3).trans (by rw [h0, h1, h2, h3])
    have hc5a : (G6.ofRel (fun u v => h.toRel ((π * block42Perm p q) u) ((π * block42Perm p q) v))).code5_4 0 1 2 3 4 =
        h.code5_4 r0 r1 r2 r3 va :=
      (ofRel_perm_code5_4 h (π * block42Perm p q) 0 1 2 3 4).trans (by rw [h0, h1, h2, h3, hva])
    have hc5b : (G6.ofRel (fun u v => h.toRel ((π * block42Perm p q) u) ((π * block42Perm p q) v))).code5_4 0 1 2 3 5 =
        h.code5_4 r0 r1 r2 r3 vb :=
      (ofRel_perm_code5_4 h (π * block42Perm p q) 0 1 2 3 5).trans (by rw [h0, h1, h2, h3, hvb])
    rw [hc4]
    cases matchSig4 (h.code4 r0 r1 r2 r3) with
    | none => rfl
    | some s =>
      dsimp only
      rw [hc5a, hc5b]
      simp only [rawSinkT4Extra, extraVal, G6.toRel, h0, h1, h2, h3, hva, hvb]
  rw [hev 1 _ _ hab1.1 hab1.2, hev (Equiv.swap 0 1) _ _ hab2.1 hab2.2]
  dsimp only [t4Pair]
  cases matchSig4 (h.code4 r0 r1 r2 r3) with
  | none => rfl
  | some _ => rfl

end Part5T4

end HknPort.CH96a
