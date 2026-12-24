import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.Perm6Partitions
import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.CertBridgeNonnegPiece1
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

section QSymmAndSmallInv

 
theorem q_symm_of_vvt {M r : ℕ} {Q V : Nat → Nat → SVal}
    (hQ : ∀ i j : Fin M, (Q i.val j.val).toInt = ∑ k : Fin r, (V i.val k.val).toInt * (V j.val k.val).toInt)
    (i j : Fin M) : (Q i.val j.val).toInt = (Q j.val i.val).toInt := by
  rw [hQ i j, hQ j i]
  refine Finset.sum_congr rfl fun k _ => mul_comm _ _

private theorem g6OfCode3_edge_dec (c : Fin 27) (u v : Fin 3) :
    (g6OfCode3 c.val).edge u.val v.val =
      if u.val = 0 ∧ v.val = 1 then decide (c.val % 3 = 1)
      else if u.val = 1 ∧ v.val = 0 then decide (c.val % 3 = 2)
      else if u.val = 0 ∧ v.val = 2 then decide ((c.val / 3) % 3 = 1)
      else if u.val = 2 ∧ v.val = 0 then decide ((c.val / 3) % 3 = 2)
      else if u.val = 1 ∧ v.val = 2 then decide ((c.val / 9) % 3 = 1)
      else if u.val = 2 ∧ v.val = 1 then decide ((c.val / 9) % 3 = 2)
      else false := by
  revert c u v; decide

 
theorem g6OfCode3_edge (h : G6)
    (hasymm : ∀ u v : Fin 6, h.edge u.val v.val = true → h.edge v.val u.val = false)
    (a b c : Fin 6) :
    ∀ u v : Fin 3, (g6OfCode3 (h.code3 a.val b.val c.val)).edge u.val v.val =
      h.edge (![a, b, c] u).val (![a, b, c] v).val := by
  have hirr : ∀ x : Fin 6, h.edge x.val x.val = false := fun x => by
    cases hx : h.edge x.val x.val
    · rfl
    · exact absurd (hasymm x x hx) (by simp [hx])
  have htrit1 : ∀ x y : Fin 6, decide (h.trit x.val y.val = 1) = h.edge x.val y.val := by
    intro x y; unfold G6.trit pairTrit
    cases hxy : h.edge x.val y.val
    · cases hyx : h.edge y.val x.val <;> rfl
    · simp
  have htrit2 : ∀ x y : Fin 6, decide (h.trit x.val y.val = 2) = h.edge y.val x.val := by
    intro x y; unfold G6.trit pairTrit
    cases hxy : h.edge x.val y.val
    · cases hyx : h.edge y.val x.val <;> rfl
    · simp [hasymm x y hxy]
  have hlt := code3_lt h a.val b.val c.val
  have htrits :
      h.trit a.val b.val = h.code3 a.val b.val c.val % 3 ∧
      h.trit a.val c.val = (h.code3 a.val b.val c.val / 3) % 3 ∧
      h.trit b.val c.val = (h.code3 a.val b.val c.val / 9) % 3 := by
    unfold G6.code3
    change _ = (_ + 3 * (_ + 3 * _)) % 3 ∧ _ = ((_ + 3 * (_ + 3 * _)) / 3) % 3 ∧ _ = ((_ + 3 * (_ + 3 * _)) / 9) % 3
    have := g6_trit_lt_three h a.val b.val; have := g6_trit_lt_three h a.val c.val; have := g6_trit_lt_three h b.val c.val
    omega
  intro u v
  rw [g6OfCode3_edge_dec ⟨h.code3 a.val b.val c.val, hlt⟩ u v]
  fin_cases u <;> fin_cases v
  · exact (hirr a).symm
  · dsimp only; rw [← htrits.1]; exact htrit1 a b
  · dsimp only; rw [← htrits.2.1]; exact htrit1 a c
  · dsimp only; rw [← htrits.1]; exact htrit2 a b
  · exact (hirr b).symm
  · dsimp only; rw [← htrits.2.2]; exact htrit1 b c
  · dsimp only; rw [← htrits.2.1]; exact htrit2 a c
  · dsimp only; rw [← htrits.2.2]; exact htrit2 b c
  · exact (hirr c).symm

theorem mem_perms3_of_perm (p : Equiv.Perm (Fin 3)) :
    ((p 0).val, (p 1).val, (p 2).val) ∈ perms3 := by
  have hmem : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → (a.val, b.val, c.val) ∈ perms3 := by
    intro a b c hab hac hbc
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [perms3]
  exact hmem (p 0) (p 1) (p 2) (fun h => by have := p.injective h; simp at this)
    (fun h => by have := p.injective h; simp at this)
    (fun h => by have := p.injective h; simp at this)

theorem f3Idx_perm_inv (h : G6)
    (hasymm : ∀ u v : Fin 6, h.edge u.val v.val = true → h.edge v.val u.val = false)
    (hc3 : ∀ u v w : Fin 6, h.edge u.val v.val = true → h.edge v.val w.val = true → h.edge w.val u.val = false)
    (a b c : Fin 6) (p : Equiv.Perm (Fin 3)) :
    R8Tree.get2 0 F3IdxTree (h.code3 (![a, b, c] (p 0)).val (![a, b, c] (p 1)).val (![a, b, c] (p 2)).val) =
      R8Tree.get2 0 F3IdxTree (h.code3 a.val b.val c.val) := by
  have hgo : ∀ k, checkF3PermInv.go k = true → ∀ c', c' < k →
      isC3FreeSmall 3 (g6OfCode3 c') = true →
      ∀ q ∈ perms3, R8Tree.get2 0 F3IdxTree ((g6OfCode3 c').code3 q.1 q.2.1 q.2.2) = R8Tree.get2 0 F3IdxTree c' := by
    intro k
    induction k with
    | zero => intro _ c' hc'; omega
    | succ m ih =>
      intro hm c' hc' hfree q hq
      unfold checkF3PermInv.go at hm
      simp only [Bool.and_eq_true] at hm
      by_cases heq : c' = m
      · subst heq
        have h1 := hm.1
        simp only [hfree, ↓reduceIte] at h1
        have hq' := List.all_eq_true.mp h1 q hq
        exact beq_iff_eq.mp hq'
      · exact ih hm.2 c' (by omega) hfree q hq
  have hedge := g6OfCode3_edge h hasymm a b c
  have hfree : isC3FreeSmall 3 (g6OfCode3 (h.code3 a.val b.val c.val)) = true := by
    refine isC3FreeSmall_of_no_tri 3 _ fun i j k hi hj hk hij hjk => ?_
    rw [hedge ⟨i, hi⟩ ⟨j, hj⟩] at hij
    rw [hedge ⟨j, hj⟩ ⟨k, hk⟩] at hjk
    rw [hedge ⟨k, hk⟩ ⟨i, hi⟩]
    exact hc3 _ _ _ hij hjk
  have hcode_eq : (g6OfCode3 (h.code3 a.val b.val c.val)).code3 (p 0).val (p 1).val (p 2).val =
      h.code3 (![a, b, c] (p 0)).val (![a, b, c] (p 1)).val (![a, b, c] (p 2)).val := by
    generalize h.code3 a.val b.val c.val = c3 at hedge ⊢
    unfold G6.code3 G6.trit
    rw [hedge (p 0) (p 1), hedge (p 1) (p 0), hedge (p 0) (p 2), hedge (p 2) (p 0), hedge (p 1) (p 2), hedge (p 2) (p 1)]
  rw [← hcode_eq]
  exact hgo 27 f3Idx_perm_inv_ok (h.code3 a.val b.val c.val) (code3_lt h a.val b.val c.val) hfree _ (mem_perms3_of_perm p)

 
theorem ofRel_perm_edge (h : G6) (π : Equiv.Perm (Fin 6)) (u v : Fin 6) :
    (G6.ofRel (fun x y => h.toRel (π x) (π y))).edge u.val v.val = h.edge (π u).val (π v).val :=
  G6.toRel_ofRel (fun x y => h.toRel (π x) (π y)) u v

theorem ofRel_perm_trit (h : G6) (π : Equiv.Perm (Fin 6)) (u v : Fin 6) :
    (G6.ofRel (fun x y => h.toRel (π x) (π y))).trit u.val v.val = h.trit (π u).val (π v).val := by
  unfold G6.trit
  rw [ofRel_perm_edge h π u v, ofRel_perm_edge h π v u]

theorem ofRel_perm_code3 (h : G6) (π : Equiv.Perm (Fin 6)) (u v w : Fin 6) :
    (G6.ofRel (fun x y => h.toRel (π x) (π y))).code3 u.val v.val w.val =
      h.code3 (π u).val (π v).val (π w).val := by
  unfold G6.code3; rw [ofRel_perm_trit h π u v, ofRel_perm_trit h π u w, ofRel_perm_trit h π v w]

theorem ofRel_perm_code4 (h : G6) (π : Equiv.Perm (Fin 6)) (a b c d : Fin 6) :
    (G6.ofRel (fun x y => h.toRel (π x) (π y))).code4 a.val b.val c.val d.val =
      h.code4 (π a).val (π b).val (π c).val (π d).val := by
  unfold G6.code4
  rw [ofRel_perm_trit h π a b, ofRel_perm_trit h π a c, ofRel_perm_trit h π a d,
      ofRel_perm_trit h π b c, ofRel_perm_trit h π b d, ofRel_perm_trit h π c d]

theorem ofRel_perm_code4_2 (h : G6) (π : Equiv.Perm (Fin 6)) (r0 r1 a b : Fin 6) :
    (G6.ofRel (fun x y => h.toRel (π x) (π y))).code4_2 r0.val r1.val a.val b.val =
      h.code4_2 (π r0).val (π r1).val (π a).val (π b).val := by
  unfold G6.code4_2
  rw [ofRel_perm_trit h π r0 a, ofRel_perm_trit h π r0 b,
      ofRel_perm_trit h π r1 a, ofRel_perm_trit h π r1 b, ofRel_perm_trit h π a b]

theorem ofRel_perm_code4_3 (h : G6) (π : Equiv.Perm (Fin 6)) (r0 r1 r2 a : Fin 6) :
    (G6.ofRel (fun x y => h.toRel (π x) (π y))).code4_3 r0.val r1.val r2.val a.val =
      h.code4_3 (π r0).val (π r1).val (π r2).val (π a).val := by
  unfold G6.code4_3
  rw [ofRel_perm_trit h π r0 a, ofRel_perm_trit h π r1 a, ofRel_perm_trit h π r2 a]

theorem ofRel_perm_code5_4 (h : G6) (π : Equiv.Perm (Fin 6)) (r0 r1 r2 r3 a : Fin 6) :
    (G6.ofRel (fun x y => h.toRel (π x) (π y))).code5_4 r0.val r1.val r2.val r3.val a.val =
      h.code5_4 (π r0).val (π r1).val (π r2).val (π r3).val (π a).val := by
  unfold G6.code5_4
  rw [ofRel_perm_trit h π r0 a, ofRel_perm_trit h π r1 a, ofRel_perm_trit h π r2 a, ofRel_perm_trit h π r3 a]

 
theorem sym_rawE33_eq (m d : ℕ) (h : G6)
    (hasymm : ∀ u v : Fin 6, h.edge u.val v.val = true → h.edge v.val u.val = false)
    (hc3 : ∀ u v w : Fin 6, h.edge u.val v.val = true → h.edge v.val w.val = true → h.edge w.val u.val = false) :
    ∑ π : Equiv.Perm (Fin 6), rawE33 m (fun u v => h.toRel (π u) (π v)) =
      evalAB m d (e33HalfSplits.foldl (fun st (a, b, c, d', e, f) =>
        let i1 := R8Tree.get2 0 F3IdxTree (h.code3 a b c)
        let i2 := R8Tree.get2 0 F3IdxTree (h.code3 d' e f)
        st.addA ((PSD.Qfn_e33 i1 i2).scale 72)) ABVal.zero) := by
  have hlt : ∀ c, R8Tree.get2 0 F3IdxTree c < 6 := fun c =>
    Nat.blt_eq.mp (R8Tree.get2_ok (p := fun v => Nat.blt v 6) (by decide) f3Idx_lt c)
  rw [sum_perm6_by_e33Half (fun π => rawE33 m (fun u v => h.toRel (π u) (π v)))]
  · rw [evalAB_foldl m d _ (fun (a, b, c, d', e, f) =>
        (m : ℤ) * ((PSD.Qfn_e33 (R8Tree.get2 0 F3IdxTree (h.code3 a b c))
                                (R8Tree.get2 0 F3IdxTree (h.code3 d' e f))).scale 72).toInt)
      (fun st ⟨a, b, c, d', e, f⟩ => by simp [evalAB_addA])]
    rw [evalAB_zero, zero_add, ← sum_fin_length_eq_list_map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold rawE33
    have hc1 : (G6.ofRel (fun u v => h.toRel (perm6OfTuple (e33HalfSplits.get i) (List.all_eq_true.mp e33HalfSplits_valid _ (List.get_mem _ _)) u) (perm6OfTuple (e33HalfSplits.get i) (List.all_eq_true.mp e33HalfSplits_valid _ (List.get_mem _ _)) v))).code3 0 1 2 =
        h.code3 (e33HalfSplits.get i).1 (e33HalfSplits.get i).2.1 (e33HalfSplits.get i).2.2.1 := by
      simpa [perm6OfTuple_val, apply6] using ofRel_perm_code3 h (perm6OfTuple (e33HalfSplits.get i) (List.all_eq_true.mp e33HalfSplits_valid _ (List.get_mem _ _))) 0 1 2
    have hc2 : (G6.ofRel (fun u v => h.toRel (perm6OfTuple (e33HalfSplits.get i) (List.all_eq_true.mp e33HalfSplits_valid _ (List.get_mem _ _)) u) (perm6OfTuple (e33HalfSplits.get i) (List.all_eq_true.mp e33HalfSplits_valid _ (List.get_mem _ _)) v))).code3 3 4 5 =
        h.code3 (e33HalfSplits.get i).2.2.2.1 (e33HalfSplits.get i).2.2.2.2.1 (e33HalfSplits.get i).2.2.2.2.2 := by
      simpa [perm6OfTuple_val, apply6] using ofRel_perm_code3 h (perm6OfTuple (e33HalfSplits.get i) (List.all_eq_true.mp e33HalfSplits_valid _ (List.get_mem _ _))) 3 4 5
    dsimp only
    rw [hc1, hc2, SVal.toInt_scale]
    ring
  · 
    intro π p q
    unfold rawE33
    dsimp only
    have hc1 : (G6.ofRel (fun u v => h.toRel ((π * block33Perm p q) u) ((π * block33Perm p q) v))).code3 0 1 2 =
        h.code3 ((π * block33Perm p q) 0).val ((π * block33Perm p q) 1).val ((π * block33Perm p q) 2).val :=
      ofRel_perm_code3 h (π * block33Perm p q) 0 1 2
    have hc2 : (G6.ofRel (fun u v => h.toRel ((π * block33Perm p q) u) ((π * block33Perm p q) v))).code3 3 4 5 =
        h.code3 ((π * block33Perm p q) 3).val ((π * block33Perm p q) 4).val ((π * block33Perm p q) 5).val :=
      ofRel_perm_code3 h (π * block33Perm p q) 3 4 5
    have hc1' : (G6.ofRel (fun u v => h.toRel (π u) (π v))).code3 0 1 2 = h.code3 (π 0).val (π 1).val (π 2).val :=
      ofRel_perm_code3 h π 0 1 2
    have hc2' : (G6.ofRel (fun u v => h.toRel (π u) (π v))).code3 3 4 5 = h.code3 (π 3).val (π 4).val (π 5).val :=
      ofRel_perm_code3 h π 3 4 5
    rw [hc1, hc2, hc1', hc2']
    have hi1 : R8Tree.get2 0 F3IdxTree (h.code3 ((π * block33Perm p q) 0).val ((π * block33Perm p q) 1).val ((π * block33Perm p q) 2).val) =
        R8Tree.get2 0 F3IdxTree (h.code3 (π 0).val (π 1).val (π 2).val) := by
      have hp := f3Idx_perm_inv h hasymm hc3 (π 0) (π 1) (π 2) p
      have h0 : ![π 0, π 1, π 2] (p 0) = (π * block33Perm p q) 0 := by generalize h' : p 0 = x; fin_cases x <;> simp [Equiv.Perm.mul_apply, block33Perm, h']
      have h1 : ![π 0, π 1, π 2] (p 1) = (π * block33Perm p q) 1 := by generalize h' : p 1 = x; fin_cases x <;> simp [Equiv.Perm.mul_apply, block33Perm, h']
      have h2 : ![π 0, π 1, π 2] (p 2) = (π * block33Perm p q) 2 := by generalize h' : p 2 = x; fin_cases x <;> simp [Equiv.Perm.mul_apply, block33Perm, h']
      rwa [h0, h1, h2] at hp
    have hi2 : R8Tree.get2 0 F3IdxTree (h.code3 ((π * block33Perm p q) 3).val ((π * block33Perm p q) 4).val ((π * block33Perm p q) 5).val) =
        R8Tree.get2 0 F3IdxTree (h.code3 (π 3).val (π 4).val (π 5).val) := by
      have hq := f3Idx_perm_inv h hasymm hc3 (π 3) (π 4) (π 5) q
      have h0 : ![π 3, π 4, π 5] (q 0) = (π * block33Perm p q) 3 := by generalize h' : q 0 = x; fin_cases x <;> simp [Equiv.Perm.mul_apply, block33Perm, h']
      have h1 : ![π 3, π 4, π 5] (q 1) = (π * block33Perm p q) 4 := by generalize h' : q 1 = x; fin_cases x <;> simp [Equiv.Perm.mul_apply, block33Perm, h']
      have h2 : ![π 3, π 4, π 5] (q 2) = (π * block33Perm p q) 5 := by generalize h' : q 2 = x; fin_cases x <;> simp [Equiv.Perm.mul_apply, block33Perm, h']
      rwa [h0, h1, h2] at hq
    rw [hi1, hi2]
  · 
    intro π
    unfold rawE33
    dsimp only
    have hc1 : (G6.ofRel (fun u v => h.toRel ((π * swap33Perm) u) ((π * swap33Perm) v))).code3 0 1 2 =
        h.code3 ((π * swap33Perm) 0).val ((π * swap33Perm) 1).val ((π * swap33Perm) 2).val :=
      ofRel_perm_code3 h (π * swap33Perm) 0 1 2
    have hc2 : (G6.ofRel (fun u v => h.toRel ((π * swap33Perm) u) ((π * swap33Perm) v))).code3 3 4 5 =
        h.code3 ((π * swap33Perm) 3).val ((π * swap33Perm) 4).val ((π * swap33Perm) 5).val :=
      ofRel_perm_code3 h (π * swap33Perm) 3 4 5
    have hc1' : (G6.ofRel (fun u v => h.toRel (π u) (π v))).code3 0 1 2 = h.code3 (π 0).val (π 1).val (π 2).val :=
      ofRel_perm_code3 h π 0 1 2
    have hc2' : (G6.ofRel (fun u v => h.toRel (π u) (π v))).code3 3 4 5 = h.code3 (π 3).val (π 4).val (π 5).val :=
      ofRel_perm_code3 h π 3 4 5
    rw [hc1, hc2, hc1', hc2']
    have hs : (π * swap33Perm) 0 = π 3 ∧ (π * swap33Perm) 1 = π 4 ∧ (π * swap33Perm) 2 = π 5 ∧
        (π * swap33Perm) 3 = π 0 ∧ (π * swap33Perm) 4 = π 1 ∧ (π * swap33Perm) 5 = π 2 := by
      simp [Equiv.Perm.mul_apply, swap33Perm]
    rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2]
    congr 1
    exact q_symm_of_vvt PSD.Q_eq_VVT_e33 ⟨_, hlt _⟩ ⟨_, hlt _⟩

end QSymmAndSmallInv

end HknPort.CH96a
