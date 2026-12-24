import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.CertBridgeEval2
import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.CertData.F5Check
import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.CertBridgeNonnegF5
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

open HknPort.CH96a.CertData
open scoped BigOperators

section A5B5AndIso

private theorem checkA5B5Range_sound {lo n : Nat} (h : checkA5B5Range lo n = true) :
    ∀ h5, lo ≤ h5 → h5 < lo + n → checkA5B5One h5 = true := by
  unfold checkA5B5Range at h
  induction n generalizing lo with
  | zero => intro h5 hlo hhi; omega
  | succ k ih =>
    unfold checkA5B5Range.go at h
    simp only [Bool.and_eq_true] at h
    intro h5 hlo hhi
    by_cases heq : h5 = lo
    · subst heq; exact h.1
    · exact ih h.2 h5 (by omega) (by omega)

theorem a5b5_match_all (h5 : Fin 317) : checkA5B5One h5.val = true := by
  if h0 : h5.val < 10 then exact checkA5B5Range_sound a5b5_match_0 h5.val (by omega) h0 else
  if h1 : h5.val < 20 then exact checkA5B5Range_sound a5b5_match_10 h5.val (by omega) h1 else
  if h2 : h5.val < 30 then exact checkA5B5Range_sound a5b5_match_20 h5.val (by omega) h2 else
  if h3 : h5.val < 39 then exact checkA5B5Range_sound a5b5_match_30 h5.val (by omega) h3 else
  if h4 : h5.val < 49 then exact checkA5B5Range_sound a5b5_match_39 h5.val (by omega) h4 else
  if h5' : h5.val < 59 then exact checkA5B5Range_sound a5b5_match_49 h5.val (by omega) h5' else
  if h6 : h5.val < 69 then exact checkA5B5Range_sound a5b5_match_59 h5.val (by omega) h6 else
  if h7 : h5.val < 79 then exact checkA5B5Range_sound a5b5_match_69 h5.val (by omega) h7 else
  if h8 : h5.val < 89 then exact checkA5B5Range_sound a5b5_match_79 h5.val (by omega) h8 else
  if h9 : h5.val < 99 then exact checkA5B5Range_sound a5b5_match_89 h5.val (by omega) h9 else
  if h10 : h5.val < 109 then exact checkA5B5Range_sound a5b5_match_99 h5.val (by omega) h10 else
  if h11 : h5.val < 118 then exact checkA5B5Range_sound a5b5_match_109 h5.val (by omega) h11 else
  if h12 : h5.val < 128 then exact checkA5B5Range_sound a5b5_match_118 h5.val (by omega) h12 else
  if h13 : h5.val < 138 then exact checkA5B5Range_sound a5b5_match_128 h5.val (by omega) h13 else
  if h14 : h5.val < 148 then exact checkA5B5Range_sound a5b5_match_138 h5.val (by omega) h14 else
  if h15 : h5.val < 158 then exact checkA5B5Range_sound a5b5_match_148 h5.val (by omega) h15 else
  if h16 : h5.val < 168 then exact checkA5B5Range_sound a5b5_match_158 h5.val (by omega) h16 else
  if h17 : h5.val < 178 then exact checkA5B5Range_sound a5b5_match_168 h5.val (by omega) h17 else
  if h18 : h5.val < 188 then exact checkA5B5Range_sound a5b5_match_178 h5.val (by omega) h18 else
  if h19 : h5.val < 198 then exact checkA5B5Range_sound a5b5_match_188 h5.val (by omega) h19 else
  if h20 : h5.val < 208 then exact checkA5B5Range_sound a5b5_match_198 h5.val (by omega) h20 else
  if h21 : h5.val < 218 then exact checkA5B5Range_sound a5b5_match_208 h5.val (by omega) h21 else
  if h22 : h5.val < 228 then exact checkA5B5Range_sound a5b5_match_218 h5.val (by omega) h22 else
  if h23 : h5.val < 237 then exact checkA5B5Range_sound a5b5_match_228 h5.val (by omega) h23 else
  if h24 : h5.val < 247 then exact checkA5B5Range_sound a5b5_match_237 h5.val (by omega) h24 else
  if h25 : h5.val < 257 then exact checkA5B5Range_sound a5b5_match_247 h5.val (by omega) h25 else
  if h26 : h5.val < 267 then exact checkA5B5Range_sound a5b5_match_257 h5.val (by omega) h26 else
  if h27 : h5.val < 277 then exact checkA5B5Range_sound a5b5_match_267 h5.val (by omega) h27 else
  if h28 : h5.val < 287 then exact checkA5B5Range_sound a5b5_match_277 h5.val (by omega) h28 else
  if h29 : h5.val < 297 then exact checkA5B5Range_sound a5b5_match_287 h5.val (by omega) h29 else
  if h30 : h5.val < 307 then exact checkA5B5Range_sound a5b5_match_297 h5.val (by omega) h30 else
  exact checkA5B5Range_sound a5b5_match_307 h5.val (by omega) h5.isLt

private theorem evalAB_a5b5_eq (m d : ℕ) (h5 : Fin 317) :
    (m : ℤ) * (R8Tree.get3 ⟨0,0⟩ A5Tree h5.val).toInt +
      (d : ℤ) * (R8Tree.get3 ⟨0,0⟩ B5Tree h5.val).toInt =
    ∑ σ : Equiv.Perm (Fin 5),
      evalAB m d (evalRaw5At (getF5G h5.val) (σ 0).val (σ 1).val (σ 2).val (σ 3).val (σ 4).val) := by
  have hchk := a5b5_match_all h5
  unfold checkA5B5One at hchk
  simp only [Bool.and_eq_true, Nat.beq_eq] at hchk
  set v := evalRaw5Sum (getF5G h5.val)
  set a5 := R8Tree.get3 ⟨0,0⟩ A5Tree h5.val
  set b5 := R8Tree.get3 ⟨0,0⟩ B5Tree h5.val
  have hA : a5.toInt = v.A := by
    unfold SVal.toInt ABVal.A
    have h1 : (v.ap : ℤ) + a5.neg = (v.an : ℤ) + a5.pos := by exact_mod_cast hchk.1
    omega
  have hB : b5.toInt = v.B := by
    unfold SVal.toInt ABVal.B
    have h2 : (v.bp : ℤ) + b5.neg = (v.bn : ℤ) + b5.pos := by exact_mod_cast hchk.2
    omega
  have hv_eq : (m : ℤ) * a5.toInt + (d : ℤ) * b5.toInt = evalAB m d v := by
    rw [hA, hB]; rfl
  rw [hv_eq]
  change evalAB m d (evalRaw5Sum (getF5G h5.val)) = _
  unfold evalRaw5Sum
  have hf := evalAB_foldl m d
    (fun acc (p : Nat × Nat × Nat × Nat × Nat) =>
      let (p0, p1, p2, p3, p4) := p
      acc.add (evalRaw5At (getF5G h5.val) p0 p1 p2 p3 p4))
    (fun (p : Nat × Nat × Nat × Nat × Nat) =>
      let (p0, p1, p2, p3, p4) := p
      evalAB m d (evalRaw5At (getF5G h5.val) p0 p1 p2 p3 p4))
    (fun st ⟨p0, p1, p2, p3, p4⟩ => evalAB_add m d st _) perms5 ABVal.zero
  rw [hf, evalAB_zero, zero_add]
  exact (sum_perm5_eq_list (fun (p0, p1, p2, p3, p4) =>
    evalAB m d (evalRaw5At (getF5G h5.val) p0 p1 p2 p3 p4))).symm

private theorem matchesF5OnG6_edge {g5 h : G6} {v0 v1 v2 v3 v4 : Nat}
    (hm : matchesF5OnG6 g5 h v0 v1 v2 v3 v4 = true) :
    ∀ i j : Fin 5, g5.edge i.val j.val = h.edge (pick5 v0 v1 v2 v3 v4 i.val) (pick5 v0 v1 v2 v3 v4 j.val) := by
  unfold matchesF5OnG6 at hm
  simp only [Bool.and_eq_true, beq_iff_eq] at hm
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [pick5] <;> tauto

private theorem evalRaw5At_iso {g1 g2 : G6} {p0 p1 p2 p3 p4 q0 q1 q2 q3 q4 : Nat}
    (hedge : ∀ i j : Fin 5,
      g1.edge (pick5 p0 p1 p2 p3 p4 i.val) (pick5 p0 p1 p2 p3 p4 j.val) =
      g2.edge (pick5 q0 q1 q2 q3 q4 i.val) (pick5 q0 q1 q2 q3 q4 j.val)) :
    evalRaw5At g1 p0 p1 p2 p3 p4 = evalRaw5At g2 q0 q1 q2 q3 q4 := by
  have he : ∀ i j : Fin 5,
      g1.edge (pick5 p0 p1 p2 p3 p4 i.val) (pick5 p0 p1 p2 p3 p4 j.val) =
      g2.edge (pick5 q0 q1 q2 q3 q4 i.val) (pick5 q0 q1 q2 q3 q4 j.val) := hedge
  have htr : ∀ i j : Fin 5,
      g1.trit (pick5 p0 p1 p2 p3 p4 i.val) (pick5 p0 p1 p2 p3 p4 j.val) =
      g2.trit (pick5 q0 q1 q2 q3 q4 i.val) (pick5 q0 q1 q2 q3 q4 j.val) := fun i j => by
    unfold G6.trit; rw [he i j, he j i]
  have hc3 : ∀ a b c : Fin 5,
      g1.code3 (pick5 p0 p1 p2 p3 p4 a.val) (pick5 p0 p1 p2 p3 p4 b.val) (pick5 p0 p1 p2 p3 p4 c.val) =
      g2.code3 (pick5 q0 q1 q2 q3 q4 a.val) (pick5 q0 q1 q2 q3 q4 b.val) (pick5 q0 q1 q2 q3 q4 c.val) := fun a b c => by
    unfold G6.code3; rw [htr a b, htr a c, htr b c]
  have hc4 : ∀ a b c d : Fin 5,
      g1.code4 (pick5 p0 p1 p2 p3 p4 a.val) (pick5 p0 p1 p2 p3 p4 b.val) (pick5 p0 p1 p2 p3 p4 c.val) (pick5 p0 p1 p2 p3 p4 d.val) =
      g2.code4 (pick5 q0 q1 q2 q3 q4 a.val) (pick5 q0 q1 q2 q3 q4 b.val) (pick5 q0 q1 q2 q3 q4 c.val) (pick5 q0 q1 q2 q3 q4 d.val) := fun a b c d => by
    unfold G6.code4; rw [htr a b, htr a c, htr a d, htr b c, htr b d, htr c d]
  have hc42 : ∀ a b c d : Fin 5,
      g1.code4_2 (pick5 p0 p1 p2 p3 p4 a.val) (pick5 p0 p1 p2 p3 p4 b.val) (pick5 p0 p1 p2 p3 p4 c.val) (pick5 p0 p1 p2 p3 p4 d.val) =
      g2.code4_2 (pick5 q0 q1 q2 q3 q4 a.val) (pick5 q0 q1 q2 q3 q4 b.val) (pick5 q0 q1 q2 q3 q4 c.val) (pick5 q0 q1 q2 q3 q4 d.val) := fun a b c d => by
    unfold G6.code4_2; rw [htr a c, htr a d, htr b c, htr b d, htr c d]
  have hc43 : ∀ a b c d : Fin 5,
      g1.code4_3 (pick5 p0 p1 p2 p3 p4 a.val) (pick5 p0 p1 p2 p3 p4 b.val) (pick5 p0 p1 p2 p3 p4 c.val) (pick5 p0 p1 p2 p3 p4 d.val) =
      g2.code4_3 (pick5 q0 q1 q2 q3 q4 a.val) (pick5 q0 q1 q2 q3 q4 b.val) (pick5 q0 q1 q2 q3 q4 c.val) (pick5 q0 q1 q2 q3 q4 d.val) := fun a b c d => by
    unfold G6.code4_3; rw [htr a d, htr b d, htr c d]
  have e10 : g1.edge p1 p0 = g2.edge q1 q0 := he 1 0
  have e20 : g1.edge p2 p0 = g2.edge q2 q0 := he 2 0
  have e30 : g1.edge p3 p0 = g2.edge q3 q0 := he 3 0
  have e03 : g1.edge p0 p3 = g2.edge q0 q3 := he 0 3
  have e13 : g1.edge p1 p3 = g2.edge q1 q3 := he 1 3
  have e23 : g1.edge p2 p3 = g2.edge q2 q3 := he 2 3
  have e31 : g1.edge p3 p1 = g2.edge q3 q1 := he 3 1
  have e32 : g1.edge p3 p2 = g2.edge q3 q2 := he 3 2
  have e04 : g1.edge p0 p4 = g2.edge q0 q4 := he 0 4
  have e14 : g1.edge p1 p4 = g2.edge q1 q4 := he 1 4
  have e24 : g1.edge p2 p4 = g2.edge q2 q4 := he 2 4
  have e34 : g1.edge p3 p4 = g2.edge q3 q4 := he 3 4
  have e40 : g1.edge p4 p0 = g2.edge q4 q0 := he 4 0
  have e41 : g1.edge p4 p1 = g2.edge q4 q1 := he 4 1
  have e42 : g1.edge p4 p2 = g2.edge q4 q2 := he 4 2
  have e43 : g1.edge p4 p3 = g2.edge q4 q3 := he 4 3
  have c012 : g1.code3 p0 p1 p2 = g2.code3 q0 q1 q2 := hc3 0 1 2
  have c034 : g1.code3 p0 p3 p4 = g2.code3 q0 q3 q4 := hc3 0 3 4
  have c123 : g1.code3 p1 p2 p3 = g2.code3 q1 q2 q3 := hc3 1 2 3
  have c0123 : g1.code4 p0 p1 p2 p3 = g2.code4 q0 q1 q2 q3 := hc4 0 1 2 3
  have cb0123 : g1.code4_2 p0 p1 p2 p3 = g2.code4_2 q0 q1 q2 q3 := hc42 0 1 2 3
  have cx : g1.code4_3 p0 p1 p2 p3 = g2.code4_3 q0 q1 q2 q3 := hc43 0 1 2 3
  have cy : g1.code4_3 p0 p1 p2 p4 = g2.code4_3 q0 q1 q2 q4 := hc43 0 1 2 4
  unfold evalRaw5At
  simp only [e10, e20, e30, e03, e13, e23, e31, e32, e04, e14, e24, e34, e40, e41, e42, e43,
             c012, c034, c123, c0123, cb0123, cx, cy]

end A5B5AndIso

section Part0DelHelpers

 
def rawChiT3 (m : ℕ) (H : Fin 6 → Fin 6 → Bool) : ℤ :=
  let g := G6.ofRel H
  let c012 := g.code3 0 1 2
  if (c012 == 12 || c012 == 13) &&
     H 0 4 && H 1 4 && H 2 4 && H 0 5 && H 1 5 && H 2 5 && !H 4 5 && !H 5 4 then
    let c4 := g.code4_3 0 1 2 3
    let w := if c012 == 12 then R8Tree.get2 0 G2T3_2Tree (R8Tree.get2 0 T3FlagIdxTree_2 c4)
             else R8Tree.get2 0 G2T3_5Tree (R8Tree.get2 0 T3FlagIdxTree_5 c4)
    (m : ℤ) * (w : ℤ)
  else 0


 
def rawChiT3Swapped (m : ℕ) (H : Fin 6 → Fin 6 → Bool) : ℤ :=
  rawChiT3 m (fun u v => H (Equiv.swap (3 : Fin 6) 5 u) (Equiv.swap (3 : Fin 6) 5 v))

private theorem sum_rawChiT3_swap (m : ℕ) (H : Fin 6 → Fin 6 → Bool) :
    ∑ π : Equiv.Perm (Fin 6), rawChiT3 m (fun u v => H (π u) (π v)) =
    ∑ π : Equiv.Perm (Fin 6), rawChiT3Swapped m (fun u v => H (π u) (π v)) := by
  refine (Fintype.sum_equiv (Equiv.mulRight (Equiv.swap (3 : Fin 6) 5)) _ _ fun π => ?_).symm
  rfl

private theorem otherTwo5_spec :
    ∀ (r0 r1 r2 : Fin 5), r0 ≠ r1 → r0 ≠ r2 → r1 ≠ r2 →
    ∀ (a b : Fin 5), a ≠ r0 → a ≠ r1 → a ≠ r2 →
    b ≠ r0 → b ≠ r1 → b ≠ r2 → a ≠ b →
    (otherTwo5 r0.val r1.val r2.val = (a.val, b.val)) ∨
    (otherTwo5 r0.val r1.val r2.val = (b.val, a.val)) := by
  decide

private theorem disj_in_out_n2 (h : G6)
    (hasymm : ∀ u v : Fin 6, h.edge u.val v.val = true → h.edge v.val u.val = false)
    {u0 u1 ex : Nat} (hu0 : u0 < 6) (hu1 : u1 < 6) (hex : ex < 6) :
    ¬ ((h.edge ex u0 || h.edge ex u1) = true ∧ (h.edge u0 ex && h.edge u1 ex) = true) := by
  rintro ⟨hin, hout⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hin hout
  rcases hin with h0 | h1
  · exact Bool.false_ne_true ((hasymm ⟨u0, hu0⟩ ⟨ex, hex⟩ hout.1).symm.trans h0)
  · exact Bool.false_ne_true ((hasymm ⟨u1, hu1⟩ ⟨ex, hex⟩ hout.2).symm.trans h1)

private theorem disj_in_out_n3 (h : G6)
    (hasymm : ∀ u v : Fin 6, h.edge u.val v.val = true → h.edge v.val u.val = false)
    {u0 u1 u2 ex : Nat} (hu0 : u0 < 6) (hu1 : u1 < 6) (hu2 : u2 < 6) (hex : ex < 6) :
    ¬ ((h.edge ex u0 || h.edge ex u1 || h.edge ex u2) = true ∧
       (h.edge u0 ex && h.edge u1 ex && h.edge u2 ex) = true) := by
  rintro ⟨hin, hout⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hin hout
  rcases hin with (h0 | h1) | h2
  · exact Bool.false_ne_true ((hasymm ⟨u0, hu0⟩ ⟨ex, hex⟩ hout.1.1).symm.trans h0)
  · exact Bool.false_ne_true ((hasymm ⟨u1, hu1⟩ ⟨ex, hex⟩ hout.1.2).symm.trans h1)
  · exact Bool.false_ne_true ((hasymm ⟨u2, hu2⟩ ⟨ex, hex⟩ hout.2).symm.trans h2)

private theorem disj_in_out_n5 (h : G6)
    (hasymm : ∀ u v : Fin 6, h.edge u.val v.val = true → h.edge v.val u.val = false)
    {v0 v1 v2 v3 v4 ex : Nat}
    (hv0 : v0 < 6) (hv1 : v1 < 6) (hv2 : v2 < 6) (hv3 : v3 < 6) (hv4 : v4 < 6) (hex : ex < 6) :
    ¬ ((h.edge ex v0 || h.edge ex v1 || h.edge ex v2 || h.edge ex v3 || h.edge ex v4) = true ∧
       (h.edge v0 ex && h.edge v1 ex && h.edge v2 ex && h.edge v3 ex && h.edge v4 ex) = true) := by
  rintro ⟨hin, hout⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hin hout
  rcases hin with (((h0 | h1) | h2) | h3) | h4
  · exact Bool.false_ne_true ((hasymm ⟨v0, hv0⟩ ⟨ex, hex⟩ hout.1.1.1.1).symm.trans h0)
  · exact Bool.false_ne_true ((hasymm ⟨v1, hv1⟩ ⟨ex, hex⟩ hout.1.1.1.2).symm.trans h1)
  · exact Bool.false_ne_true ((hasymm ⟨v2, hv2⟩ ⟨ex, hex⟩ hout.1.1.2).symm.trans h2)
  · exact Bool.false_ne_true ((hasymm ⟨v3, hv3⟩ ⟨ex, hex⟩ hout.1.2).symm.trans h3)
  · exact Bool.false_ne_true ((hasymm ⟨v4, hv4⟩ ⟨ex, hex⟩ hout.2).symm.trans h4)

private theorem evalAB_sinkStep (m d : ℕ) (a : ABVal) (y : Nat) (inEx outAll : Bool)
    (hdisj : ¬ (inEx = true ∧ outAll = true)) :
    evalAB m d (if !inEx then (if !outAll then (a.addApos y).addBneg y else a) else a.addBneg y) =
    evalAB m d a + (y : ℤ) * sinkWeight m d inEx outAll := by
  unfold sinkWeight
  cases inEx <;> cases outAll
  · simp [evalAB_addApos, evalAB_addBneg]; ring
  · simp
  · simp [evalAB_addBneg]; ring
  · exact absurd ⟨rfl, rfl⟩ hdisj

 
private theorem sum_beta_list_eq (l : List (Nat × Nat × Nat))
    (hvalid : ∀ x ∈ l, x.1 < 5 ∧ x.2.1 < 5 ∧ x.1 ≠ x.2.1)
    (hnodup : (l.map (fun (r0, r1, _) => r0 * 5 + r1)).Nodup)
    (f : Fin 5 → Fin 5 → ℤ) :
    (l.map (fun (r0, r1, yv) => (yv : ℤ) * (if h : r0 < 5 ∧ r1 < 5 then f ⟨r0, h.1⟩ ⟨r1, h.2⟩ else 0))).sum =
    ∑ r0 : Fin 5, ∑ r1 : Fin 5, if r0 ≠ r1 then (lookupF5Beta l r0.val r1.val : ℤ) * f r0 r1 else 0 := by
  induction l with
  | nil => simp [lookupF5Beta]
  | cons hd rest ih =>
    rcases hd with ⟨a, b, yv⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_map, Prod.exists] at hnodup
    have hhd := hvalid (a, b, yv) (List.Mem.head _)
    have hrest : ∀ x ∈ rest, x.1 < 5 ∧ x.2.1 < 5 ∧ x.1 ≠ x.2.1 := fun x hx => hvalid x (List.Mem.tail _ hx)
    simp only [List.map_cons, List.sum_cons, hhd.1, hhd.2.1, and_self, ↓reduceDIte]
    rw [ih hrest hnodup.2]
    have hnotmem : ∀ r0 r1 : Fin 5, r0.val = a → r1.val = b → lookupF5Beta rest r0.val r1.val = 0 := by
      intro r0 r1 hr0 hr1
      by_contra hne
      have hmem : ∃ y', (r0.val, r1.val, y') ∈ rest := by
        clear ih hnodup hrest hvalid hhd
        induction rest with
        | nil => simp [lookupF5Beta] at hne
        | cons x xs ihx =>
          rcases x with ⟨x0, x1, xy⟩
          unfold lookupF5Beta at hne
          by_cases he : (x0 == r0.val && x1 == r1.val) = true
          · simp only [Bool.and_eq_true, beq_iff_eq] at he
            exact ⟨xy, by rw [← he.1, ← he.2]; exact List.Mem.head _⟩
          · simp only [he, Bool.false_eq_true, ↓reduceIte] at hne
            obtain ⟨y', hy'⟩ := ihx hne
            exact ⟨y', List.Mem.tail _ hy'⟩
      obtain ⟨y', hy'⟩ := hmem
      exact hnodup.1 ⟨r0.val, r1.val, y', hy', by omega⟩
    let fa : Fin 5 := ⟨a, hhd.1⟩
    let fb : Fin 5 := ⟨b, hhd.2.1⟩
    have hfab : fa ≠ fb := fun heq => hhd.2.2 (congrArg Fin.val heq)
    have hdelta : ∀ r0 r1 : Fin 5,
        (if r0 ≠ r1 then (lookupF5Beta ((a, b, yv) :: rest) r0.val r1.val : ℤ) * f r0 r1 else 0) =
        (if r0 ≠ r1 then (lookupF5Beta rest r0.val r1.val : ℤ) * f r0 r1 else 0) +
        (if r0 = fa ∧ r1 = fb then (yv : ℤ) * f fa fb else 0) := by
      intro r0 r1
      have hcons : lookupF5Beta ((a, b, yv) :: rest) r0.val r1.val =
          if a == r0.val && b == r1.val then yv else lookupF5Beta rest r0.val r1.val := rfl
      rw [hcons]
      by_cases hhit : r0 = fa ∧ r1 = fb
      · rcases hhit with ⟨rfl, rfl⟩
        have h0 := hnotmem fa fb rfl rfl
        have hbe : (a == fa.val && b == fb.val) = true := by simp [fa, fb]
        simp only [hbe, h0, ↓reduceIte, and_self, Nat.cast_zero, zero_mul]
        rw [ite_eq_left hfab, ite_eq_left hfab]; ring
      · have hbf : (a == r0.val && b == r1.val) = false := by
          cases h1 : (a == r0.val) <;> cases h2 : (b == r1.val) <;> try rfl
          simp only [beq_iff_eq] at h1 h2
          exact absurd ⟨Fin.ext h1.symm, Fin.ext h2.symm⟩ hhit
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, hhit, add_zero]
    simp_rw [hdelta, Finset.sum_add_distrib]
    have hsingle : (∑ r0 : Fin 5, ∑ r1 : Fin 5, if r0 = fa ∧ r1 = fb then (yv : ℤ) * f fa fb else 0) =
        (yv : ℤ) * f fa fb := by
      rw [Finset.sum_eq_single fa]
      · rw [Finset.sum_eq_single fb]
        · simp
        · intro r1 _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro r0 _ hne; exact Finset.sum_eq_zero fun r1 _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsingle]; ring

 
private theorem sum_t3_list_eq (l : List (Nat × Nat × Nat × Nat × Nat × Bool))
    (hvalid : ∀ x ∈ l, x.2.1 < 5 ∧ x.2.2.1 < 5 ∧ x.2.2.2.1 < 5 ∧
        x.2.1 ≠ x.2.2.1 ∧ x.2.1 ≠ x.2.2.2.1 ∧ x.2.2.1 ≠ x.2.2.2.1)
    (hnodup : (l.map (fun (_, r0, r1, r2, _, _) => r0 * 25 + r1 * 5 + r2)).Nodup)
    (g : Nat → Fin 5 → Fin 5 → Fin 5 → Nat → Bool → ℤ)
    (hg0 : ∀ r0 r1 r2, g 0 r0 r1 r2 0 false = 0) :
    (l.map (fun (t, r0, r1, r2, yv, ic) =>
      if h : r0 < 5 ∧ r1 < 5 ∧ r2 < 5 then g t ⟨r0, h.1⟩ ⟨r1, h.2.1⟩ ⟨r2, h.2.2⟩ yv ic else 0)).sum =
    ∑ r0 : Fin 5, ∑ r1 : Fin 5, ∑ r2 : Fin 5,
      if r0 ≠ r1 ∧ r0 ≠ r2 ∧ r1 ≠ r2 then
        let res := lookupF5T3 l r0.val r1.val r2.val
        g res.1 r0 r1 r2 res.2.1 res.2.2
      else 0 := by
  induction l with
  | nil => simp [lookupF5T3, hg0]
  | cons hd rest ih =>
    rcases hd with ⟨t, a, b, c, yv, ic⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_map, Prod.exists] at hnodup
    have hhd := hvalid (t, a, b, c, yv, ic) (List.Mem.head _)
    have hrest : ∀ x ∈ rest, x.2.1 < 5 ∧ x.2.2.1 < 5 ∧ x.2.2.2.1 < 5 ∧
        x.2.1 ≠ x.2.2.1 ∧ x.2.1 ≠ x.2.2.2.1 ∧ x.2.2.1 ≠ x.2.2.2.1 :=
      fun x hx => hvalid x (List.Mem.tail _ hx)
    simp only [List.map_cons, List.sum_cons, hhd.1, hhd.2.1, hhd.2.2.1, and_self, ↓reduceDIte]
    rw [ih hrest hnodup.2]
    have hnotmem : ∀ r0 r1 r2 : Fin 5, r0.val = a → r1.val = b → r2.val = c →
        lookupF5T3 rest r0.val r1.val r2.val = (0, 0, false) := by
      intro r0 r1 r2 hr0 hr1 hr2
      by_contra hne
      have hmem : ∃ t' y' ic', (t', r0.val, r1.val, r2.val, y', ic') ∈ rest := by
        clear ih hnodup hrest hvalid hhd
        induction rest with
        | nil => simp [lookupF5T3] at hne
        | cons x xs ihx =>
          rcases x with ⟨xt, x0, x1, x2, xy, xic⟩
          unfold lookupF5T3 at hne
          by_cases he : (x0 == r0.val && x1 == r1.val && x2 == r2.val) = true
          · simp only [Bool.and_eq_true, beq_iff_eq] at he
            exact ⟨xt, xy, xic, by rw [← he.1.1, ← he.1.2, ← he.2]; exact List.Mem.head _⟩
          · simp only [he, Bool.false_eq_true, ↓reduceIte] at hne
            obtain ⟨t', y', ic', h'⟩ := ihx hne
            exact ⟨t', y', ic', List.Mem.tail _ h'⟩
      obtain ⟨t', y', ic', h'⟩ := hmem
      exact hnodup.1 ⟨t', r0.val, r1.val, r2.val, y', ic', h', by omega⟩
    let fa : Fin 5 := ⟨a, hhd.1⟩
    let fb : Fin 5 := ⟨b, hhd.2.1⟩
    let fc : Fin 5 := ⟨c, hhd.2.2.1⟩
    have hdist : fa ≠ fb ∧ fa ≠ fc ∧ fb ≠ fc :=
      ⟨fun h => hhd.2.2.2.1 (congrArg Fin.val h),
       fun h => hhd.2.2.2.2.1 (congrArg Fin.val h),
       fun h => hhd.2.2.2.2.2 (congrArg Fin.val h)⟩
    have hdelta : ∀ r0 r1 r2 : Fin 5,
        (if r0 ≠ r1 ∧ r0 ≠ r2 ∧ r1 ≠ r2 then
          let res := lookupF5T3 ((t, a, b, c, yv, ic) :: rest) r0.val r1.val r2.val
          g res.1 r0 r1 r2 res.2.1 res.2.2
        else 0) =
        (if r0 ≠ r1 ∧ r0 ≠ r2 ∧ r1 ≠ r2 then
          let res := lookupF5T3 rest r0.val r1.val r2.val
          g res.1 r0 r1 r2 res.2.1 res.2.2
        else 0) +
        (if r0 = fa ∧ r1 = fb ∧ r2 = fc then g t fa fb fc yv ic else 0) := by
      intro r0 r1 r2
      have hcons : lookupF5T3 ((t, a, b, c, yv, ic) :: rest) r0.val r1.val r2.val =
          if a == r0.val && b == r1.val && c == r2.val then (t, yv, ic) else lookupF5T3 rest r0.val r1.val r2.val := rfl
      rw [hcons]
      by_cases hhit : r0 = fa ∧ r1 = fb ∧ r2 = fc
      · rcases hhit with ⟨rfl, rfl, rfl⟩
        have h0 := hnotmem fa fb fc rfl rfl rfl
        have hbe : (a == fa.val && b == fb.val && c == fc.val) = true := by simp [fa, fb, fc]
        simp only [hbe, h0, hg0, ↓reduceIte, and_self]
        rw [ite_eq_left hdist, ite_eq_left hdist]; ring
      · have hbf : (a == r0.val && b == r1.val && c == r2.val) = false := by
          cases h1 : (a == r0.val) <;> cases h2 : (b == r1.val) <;> cases h3 : (c == r2.val) <;> try rfl
          simp only [beq_iff_eq] at h1 h2 h3
          exact absurd ⟨Fin.ext h1.symm, Fin.ext h2.symm, Fin.ext h3.symm⟩ hhit
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, hhit, add_zero]
    simp_rw [hdelta, Finset.sum_add_distrib]
    have hsingle : (∑ r0 : Fin 5, ∑ r1 : Fin 5, ∑ r2 : Fin 5,
        if r0 = fa ∧ r1 = fb ∧ r2 = fc then g t fa fb fc yv ic else 0) = g t fa fb fc yv ic := by
      rw [Finset.sum_eq_single fa]
      · rw [Finset.sum_eq_single fb]
        · rw [Finset.sum_eq_single fc]
          · simp
          · intro r2 _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro r1 _ hne; exact Finset.sum_eq_zero fun r2 _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro r0 _ hne; exact Finset.sum_eq_zero fun r1 _ => Finset.sum_eq_zero fun r2 _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsingle]; ring

 
private theorem sum_p5_list_eq (l : List (Nat × Nat))
    (hvalid : ∀ x ∈ l, x.1 < 5)
    (hnodup : (l.map (fun (v, _) => v)).Nodup) :
    (l.map (fun (_, yw) => (yw : ℤ))).sum = ∑ v : Fin 5, (lookupF5P5 l v.val : ℤ) := by
  induction l with
  | nil => simp [lookupF5P5]
  | cons hd rest ih =>
    rcases hd with ⟨a, yw⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_map, Prod.exists] at hnodup
    have hhd := hvalid (a, yw) (List.Mem.head _)
    have hrest : ∀ x ∈ rest, x.1 < 5 := fun x hx => hvalid x (List.Mem.tail _ hx)
    simp only [List.map_cons, List.sum_cons]
    rw [ih hrest hnodup.2]
    have hnotmem : ∀ v : Fin 5, v.val = a → lookupF5P5 rest v.val = 0 := by
      intro v hv
      by_contra hne
      have hmem : ∃ y', (v.val, y') ∈ rest := by
        clear ih hnodup hrest hvalid hhd
        induction rest with
        | nil => simp [lookupF5P5] at hne
        | cons x xs ihx =>
          rcases x with ⟨x0, xy⟩
          unfold lookupF5P5 at hne
          by_cases he : (x0 == v.val) = true
          · simp only [beq_iff_eq] at he
            exact ⟨xy, by rw [← he]; exact List.Mem.head _⟩
          · simp only [he, Bool.false_eq_true, ↓reduceIte] at hne
            obtain ⟨y', hy'⟩ := ihx hne
            exact ⟨y', List.Mem.tail _ hy'⟩
      obtain ⟨y', hy'⟩ := hmem
      exact hnodup.1 ⟨v.val, y', hy', by omega⟩
    let fa : Fin 5 := ⟨a, hhd⟩
    have hdelta : ∀ v : Fin 5,
        (lookupF5P5 ((a, yw) :: rest) v.val : ℤ) =
        (lookupF5P5 rest v.val : ℤ) + (if v = fa then (yw : ℤ) else 0) := by
      intro v
      have hcons : lookupF5P5 ((a, yw) :: rest) v.val =
          if a == v.val then yw else lookupF5P5 rest v.val := rfl
      rw [hcons]
      by_cases hhit : v = fa
      · subst hhit
        have h0 := hnotmem fa rfl
        have hbe : (a == fa.val) = true := by simp [fa]
        simp only [hbe, h0, ↓reduceIte, Nat.cast_zero, zero_add]
      · have hbf : (a == v.val) = false := beq_false_of_ne (fun heq => hhit (Fin.ext heq.symm))
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, hhit, add_zero]
    simp_rw [hdelta, Finset.sum_add_distrib]
    have hsingle : (∑ v : Fin 5, if v = fa then (yw : ℤ) else 0) = (yw : ℤ) := by
      rw [Finset.sum_eq_single fa]
      · simp
      · intro v _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsingle]; ring

private def checkF5P5NodupAll : Nat → Bool
  | 0 => true
  | k + 1 => checkNodupNat ((R8Tree.get3 [] F5P5Tree k).map (fun (v, _) => v)) && checkF5P5NodupAll k

set_option maxRecDepth 2048 in
private theorem f5_p5_nodup_ok : checkF5P5NodupAll 317 = true := rfl

private theorem f5_p5_nodup (h5 : Fin 317) :
    ((R8Tree.get3 [] F5P5Tree h5.val).map (fun (v, _) => v)).Nodup := by
  have hgo : ∀ n, checkF5P5NodupAll n = true → ∀ k, k < n →
      ((R8Tree.get3 [] F5P5Tree k).map (fun (v, _) => v)).Nodup := by
    intro n; induction n with
    | zero => intro _ k hk; omega
    | succ m ih =>
      intro hm k hk
      simp only [checkF5P5NodupAll, Bool.and_eq_true] at hm
      by_cases heq : k = m
      · subst heq; exact checkNodupNat_sound hm.1
      · exact ih hm.2 k (by omega)
  exact hgo 317 f5_p5_nodup_ok h5.val h5.isLt

private theorem foldl_nat_add_eq_sum {α : Type*} (l : List α) (f : α → Nat) (init : Nat) :
    ((l.foldl (fun (acc : Nat) x => acc + f x) init : Nat) : ℤ) = (init : ℤ) + (l.map (fun x => (f x : ℤ))).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (init + f x)]
    push_cast; ring

set_option maxHeartbeats 800000 in

 
theorem evalAB_evalDel1 (m d : ℕ) (h : G6)
    (hasymm : ∀ u v : Fin 6, h.edge u.val v.val = true → h.edge v.val u.val = false)
    (ex : Fin 6) (w : Nat) (hw : checkDelWit1 h ex.val w = true) (acc : ABVal) :
    let x1 := w / 512; let v0 := x1 % 8
    let x2 := x1 / 8;  let v1 := x2 % 8
    let x3 := x2 / 8;  let v2 := x3 % 8
    let x4 := x3 / 8;  let v3 := x4 % 8
    let v4 := (x4 / 8) % 8
    ∃ (v : Fin 5 → Fin 6) (hv_inj : Function.Injective v) (hv_ne : ∀ i : Fin 5, v i ≠ ex),
      (∀ i : Fin 5, (v i).val = pick5 v0 v1 v2 v3 v4 i.val) ∧
      evalAB m d (evalDel1 h ex.val w acc) =
        evalAB m d acc +
        ∑ σ : Equiv.Perm (Fin 5),
          let π := extPerm6 ex v hv_inj hv_ne σ
          let H : Fin 6 → Fin 6 → Bool := fun a b => h.toRel (π a) (π b)
          (evalAB m d (evalRaw5At (G6.ofRel H) 0 1 2 3 4) +
           rawF5Edge6 m d H + rawChiT3Swapped m H) := by
  intro x1 v0 x2 v1 x3 v2 x4 v3 v4
  let h5 := w % 512
  have hw' := hw
  unfold checkDelWit1 at hw'
  simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at hw'
  obtain ⟨⟨⟨⟨⟨⟨⟨hh5, hv0⟩, hv1⟩, hv2⟩, hv3⟩, hv4⟩, hsum⟩, hmat⟩ := hw'
  have ⟨hv_inj, hv_ne⟩ := pow2_6_sum_63_bij hv0 hv1 hv2 hv3 hv4 ex.isLt hsum
  let v : Fin 5 → Fin 6 := fun i => ⟨pick5 v0 v1 v2 v3 v4 i.val, by fin_cases i <;> simp [pick5] <;> omega⟩
  refine ⟨v, hv_inj, hv_ne, fun _ => rfl, ?_⟩
  let g5 := getF5G h5
  have hmat_e : ∀ i j : Fin 5, g5.edge i.val j.val = h.edge (v i).val (v j).val := matchesF5OnG6_edge hmat
  have htab := f5_tables_ok_all ⟨h5, hh5⟩
  unfold checkF5TablesOne at htab
  simp only [Bool.and_eq_true, beq_iff_eq] at htab
  obtain ⟨⟨⟨⟨⟨hokLam, hokBeta⟩, hokT3⟩, hokT3Chi⟩, hokP5⟩, _⟩ := htab
  unfold evalDel1
  dsimp only
  set acc0 := (acc.addA (R8Tree.get3 ⟨0,0⟩ A5Tree h5)).addB (R8Tree.get3 ⟨0,0⟩ B5Tree h5)
  
  have hstep1 : evalAB m d acc0 = evalAB m d acc +
      ∑ σ : Equiv.Perm (Fin 5),
        evalAB m d (evalRaw5At (G6.ofRel (fun a b => h.toRel (extPerm6 ex v hv_inj hv_ne σ a) (extPerm6 ex v hv_inj hv_ne σ b))) 0 1 2 3 4) := by
    simp only [acc0, evalAB_addB, evalAB_addA]
    rw [add_assoc, evalAB_a5b5_eq m d ⟨h5, hh5⟩]
    refine congrArg (evalAB m d acc + ·) (Finset.sum_congr rfl fun σ _ => congrArg (evalAB m d) ?_)
    symm
    refine evalRaw5At_iso (g1 := G6.ofRel (fun a b => h.toRel (extPerm6 ex v hv_inj hv_ne σ a) (extPerm6 ex v hv_inj hv_ne σ b)))
      (g2 := g5) (p0 := 0) (p1 := 1) (p2 := 2) (p3 := 3) (p4 := 4)
      (q0 := (σ 0).val) (q1 := (σ 1).val) (q2 := (σ 2).val) (q3 := (σ 3).val) (q4 := (σ 4).val) fun i j => ?_
    have hi : pick5 0 1 2 3 4 i.val = i.val := by fin_cases i <;> rfl
    have hj : pick5 0 1 2 3 4 j.val = j.val := by fin_cases j <;> rfl
    have hqi : pick5 (σ 0).val (σ 1).val (σ 2).val (σ 3).val (σ 4).val i.val = (σ i).val := by fin_cases i <;> rfl
    have hqj : pick5 (σ 0).val (σ 1).val (σ 2).val (σ 3).val (σ 4).val j.val = (σ j).val := by fin_cases j <;> rfl
    rw [hi, hj, hqi, hqj]
    have he := ofRel_perm_edge h (extPerm6 ex v hv_inj hv_ne σ) i.castSucc j.castSucc
    simp only [Fin.val_castSucc, extPerm6_castSucc] at he
    rw [he, hmat_e (σ i) (σ j)]
  have hG5_eq : ∀ σ : Equiv.Perm (Fin 5),
      (fun u1 u2 : Fin 5 => h.toRel (extPerm6 ex v hv_inj hv_ne σ u1.castSucc) (extPerm6 ex v hv_inj hv_ne σ u2.castSucc)) =
      (fun u1 u2 : Fin 5 => g5.toRel (σ u1).castSucc (σ u2).castSucc) := fun σ => by
    funext u1 u2
    simp only [extPerm6_castSucc, G6.toRel, Fin.val_castSucc]
    exact (hmat_e (σ u1) (σ u2)).symm
  
  let stepLamFn := fun (a : ABVal) (x : Nat × SVal × Nat) =>
    let (r, bv, yv) := x
    let vr := pick5 v0 v1 v2 v3 v4 r
    let b24 := bv.scale 24
    let y24 := 24 * yv
    if h.edge vr ex.val then (a.addA b24).addB b24.neg'
    else if h.edge ex.val vr then (a.addB b24.neg').addBneg y24
    else ((a.addApos y24).addB b24.neg').addBneg y24
  have hstep2_body : ∀ (st : ABVal) (x : Nat × SVal × Nat) (hx : x.1 < 5),
      evalAB m d (stepLamFn st x) = evalAB m d st +
        24 * (x.2.1.toInt * ((if h.edge (v ⟨x.1, hx⟩).val ex.val then (m : ℤ) else 0) - (d : ℤ)) +
              (x.2.2 : ℤ) * sinkWeight m d (h.edge ex.val (v ⟨x.1, hx⟩).val) (h.edge (v ⟨x.1, hx⟩).val ex.val)) := by
    intro st ⟨r, bv, yv⟩ hr
    dsimp only [stepLamFn]
    have hvr : pick5 v0 v1 v2 v3 v4 r = (v ⟨r, hr⟩).val := rfl
    rw [hvr]
    have hneg : (bv.scale 24).neg'.toInt = -(bv.scale 24).toInt := by
      rcases bv.scale 24 with ⟨p, n⟩; dsimp only [SVal.neg', SVal.toInt]; ring
    unfold sinkWeight
    cases he1 : h.edge (v ⟨r, hr⟩).val ex.val
    · cases he2 : h.edge ex.val (v ⟨r, hr⟩).val
      · simp [evalAB_addApos, evalAB_addB, evalAB_addBneg, hneg, SVal.toInt_scale]; ring
      · simp [evalAB_addB, evalAB_addBneg, hneg, SVal.toInt_scale]; ring
    · have he2 := hasymm (v ⟨r, hr⟩) ex he1
      simp [he2, evalAB_addA, evalAB_addB, hneg, SVal.toInt_scale]; ring
  have hstep2 : ∀ (st : ABVal),
      evalAB m d ((R8Tree.get3 [] F5LamTree h5).foldl stepLamFn st) = evalAB m d st +
      ∑ σ : Equiv.Perm (Fin 5),
        let G5H : Fin 5 → Fin 5 → Bool := fun u1 u2 => h.toRel (extPerm6 ex v hv_inj hv_ne σ u1.castSucc) (extPerm6 ex v hv_inj hv_ne σ u2.castSucc)
        let (bv, yLam) := wLam5 G5H
        bv.toInt * ((if h.edge (v (σ 0)).val ex.val then (m : ℤ) else 0) - (d : ℤ)) +
        (yLam : ℤ) * sinkWeight m d (h.edge ex.val (v (σ 0)).val) (h.edge (v (σ 0)).val ex.val) := by
    intro st
    rcases hlam_eq : R8Tree.get3 [] F5LamTree h5 with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, _ | _⟩⟩⟩⟩⟩ <;>
      simp [hlam_eq] at hokLam
    obtain ⟨he0, he1, he2, he3, he4⟩ := hokLam
    simp only [List.foldl_cons, List.foldl_nil]
    rw [hstep2_body _ e4 (by omega), hstep2_body _ e3 (by omega), hstep2_body _ e2 (by omega),
        hstep2_body _ e1 (by omega), hstep2_body _ e0 (by omega)]
    rw [sum_perm5_dep1 _ (fun r : Fin 5 =>
        let (bv, yLam) := lookupF5Lam [e0, e1, e2, e3, e4] r.val
        bv.toInt * ((if h.edge (v r).val ex.val then (m : ℤ) else 0) - (d : ℤ)) +
        (yLam : ℤ) * sinkWeight m d (h.edge ex.val (v r).val) (h.edge (v r).val ex.val)) (fun σ => by
      have hw := (f5Weights_of_iso ⟨h5, hh5⟩ σ).1
      dsimp only at hw ⊢
      rw [hG5_eq σ, hw, hlam_eq])]
    rw [Fin.sum_univ_five]
    rcases e0 with ⟨r0, bv0, y0⟩; rcases e1 with ⟨r1, bv1, y1⟩; rcases e2 with ⟨r2, bv2, y2⟩
    rcases e3 with ⟨r3, bv3, y3⟩; rcases e4 with ⟨r4, bv4, y4⟩
    dsimp only at he0 he1 he2 he3 he4
    subst he0; subst he1; subst he2; subst he3; subst he4
    dsimp only
    simp only [lookupF5Lam, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 5).val = 3 by rfl, show (4 : Fin 5).val = 4 by rfl, beq_self_eq_true, ↓reduceIte,
      show (0 == 1) = false by rfl, show (0 == 2) = false by rfl, show (0 == 3) = false by rfl, show (0 == 4) = false by rfl,
      show (1 == 2) = false by rfl, show (1 == 3) = false by rfl, show (1 == 4) = false by rfl,
      show (2 == 3) = false by rfl, show (2 == 4) = false by rfl, show (3 == 4) = false by rfl, Bool.false_eq_true]
    have hf0 : (⟨0, (by omega : 0 < 5)⟩ : Fin 5) = 0 := rfl
    have hf1 : (⟨1, (by omega : 1 < 5)⟩ : Fin 5) = 1 := rfl
    have hf2 : (⟨2, (by omega : 2 < 5)⟩ : Fin 5) = 2 := rfl
    have hf3 : (⟨3, (by omega : 3 < 5)⟩ : Fin 5) = 3 := rfl
    have hf4 : (⟨4, (by omega : 4 < 5)⟩ : Fin 5) = 4 := rfl
    simp only [hf0, hf1, hf2, hf3, hf4]
    ring
  
  let stepBetaFn := fun (a : ABVal) (x : Nat × Nat × Nat) =>
    let (r0, r1, yv) := x
    let u0 := pick5 v0 v1 v2 v3 v4 r0
    let u1 := pick5 v0 v1 v2 v3 v4 r1
    let y6 := 6 * yv
    let inEx := h.edge ex.val u0 || h.edge ex.val u1
    let outAll := h.edge u0 ex.val && h.edge u1 ex.val
    if !inEx then (if !outAll then (a.addApos y6).addBneg y6 else a)
    else a.addBneg y6
  have hstep3 : ∀ (st : ABVal),
      evalAB m d ((R8Tree.get3 [] F5BetaTree h5).foldl stepBetaFn st) = evalAB m d st +
      ∑ σ : Equiv.Perm (Fin 5),
        let G5H : Fin 5 → Fin 5 → Bool := fun u1 u2 => h.toRel (extPerm6 ex v hv_inj hv_ne σ u1.castSucc) (extPerm6 ex v hv_inj hv_ne σ u2.castSucc)
        (wBeta5 G5H : ℤ) * sinkWeight m d
          (h.edge ex.val (v (σ 0)).val || h.edge ex.val (v (σ 1)).val)
          (h.edge (v (σ 0)).val ex.val && h.edge (v (σ 1)).val ex.val) := by
    intro st
    have hbeta_all : ∀ x ∈ R8Tree.get3 [] F5BetaTree h5, x.1 < 5 ∧ x.2.1 < 5 ∧ x.1 ≠ x.2.1 := by
      intro x hx
      have h1 := List.all_eq_true.mp hokBeta.1 x hx
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      refine ⟨h1.1.1, h1.1.2, fun heq => ?_⟩
      have he := h1.2
      rw [heq, hmat_e ⟨x.2.1, h1.1.2⟩ ⟨x.2.1, h1.1.2⟩] at he
      exact Bool.false_ne_true ((hasymm _ _ he).symm.trans he)
    have hbeta_nd : ((R8Tree.get3 [] F5BetaTree h5).map (fun (r0, r1, _) => r0 * 5 + r1)).Nodup := (f5_nodup_beta_t3 ⟨h5, hh5⟩).1
    have hfold_b : ∀ (L : List (Nat × Nat × Nat)) (init : ABVal),
        (∀ x ∈ L, x.1 < 5 ∧ x.2.1 < 5 ∧ x.1 ≠ x.2.1) →
        evalAB m d (L.foldl stepBetaFn init) = evalAB m d init +
          6 * (L.map (fun (r0, r1, yv) => (yv : ℤ) *
            (if hb : r0 < 5 ∧ r1 < 5 then
              sinkWeight m d (h.edge ex.val (v ⟨r0, hb.1⟩).val || h.edge ex.val (v ⟨r1, hb.2⟩).val)
                             (h.edge (v ⟨r0, hb.1⟩).val ex.val && h.edge (v ⟨r1, hb.2⟩).val ex.val)
            else 0))).sum := by
      intro L; induction L with
      | nil => intro init _; simp
      | cons x xs ih =>
        intro init hL
        rcases x with ⟨r0, r1, yv⟩
        have hx := hL (r0, r1, yv) (List.Mem.head _)
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, hx.1, hx.2.1, and_self, ↓reduceDIte]
        rw [ih _ (fun z hz => hL z (List.Mem.tail _ hz))]
        dsimp only [stepBetaFn]
        have hu0 : pick5 v0 v1 v2 v3 v4 r0 = (v ⟨r0, hx.1⟩).val := rfl
        have hu1 : pick5 v0 v1 v2 v3 v4 r1 = (v ⟨r1, hx.2.1⟩).val := rfl
        rw [hu0, hu1, evalAB_sinkStep m d init (6 * yv) _ _ (disj_in_out_n2 h hasymm (v ⟨r0, hx.1⟩).isLt (v ⟨r1, hx.2.1⟩).isLt ex.isLt)]
        push_cast; ring
    rw [hfold_b _ st hbeta_all, sum_beta_list_eq _ hbeta_all hbeta_nd (fun r0 r1 => sinkWeight m d (h.edge ex.val (v r0).val || h.edge ex.val (v r1).val) (h.edge (v r0).val ex.val && h.edge (v r1).val ex.val))]
    rw [sum_perm5_dep2 _ (fun r0 r1 : Fin 5 =>
        (lookupF5Beta (R8Tree.get3 [] F5BetaTree h5) r0.val r1.val : ℤ) *
        sinkWeight m d (h.edge ex.val (v r0).val || h.edge ex.val (v r1).val)
                       (h.edge (v r0).val ex.val && h.edge (v r1).val ex.val)) (fun σ => by
      have hw := (f5Weights_of_iso ⟨h5, hh5⟩ σ).2.1
      dsimp only at hw ⊢
      rw [hG5_eq σ, hw])]
  
  let stepT3Fn := fun (a : ABVal) (x : Nat × Nat × Nat × Nat × Nat × Bool) =>
    let (t, r0, r1, r2, yv, ic) := x
    let u0 := pick5 v0 v1 v2 v3 v4 r0
    let u1 := pick5 v0 v1 v2 v3 v4 r1
    let u2 := pick5 v0 v1 v2 v3 v4 r2
    let a :=
      if yv == 0 then a
      else
        let y2 := 2 * yv
        let inEx := h.edge ex.val u0 || h.edge ex.val u1 || h.edge ex.val u2
        let outAll := h.edge u0 ex.val && h.edge u1 ex.val && h.edge u2 ex.val
        if !inEx then (if !outAll then (a.addApos y2).addBneg y2 else a)
        else a.addBneg y2
    if ic then
      let c := h.code4_3 u0 u1 u2 ex.val
      let wi := if t == 2 then R8Tree.get2 0 G2T3_2Tree (R8Tree.get2 0 T3FlagIdxTree_2 c)
                else R8Tree.get2 0 G2T3_5Tree (R8Tree.get2 0 T3FlagIdxTree_5 c)
      a.addApos (2 * wi)
    else a
  have hstep4 : ∀ (st : ABVal),
      evalAB m d ((R8Tree.get3 [] F5T3Tree h5).foldl stepT3Fn st) = evalAB m d st +
      ∑ σ : Equiv.Perm (Fin 5),
        let π := extPerm6 ex v hv_inj hv_ne σ
        let H : Fin 6 → Fin 6 → Bool := fun a b => h.toRel (π a) (π b)
        let G5H : Fin 5 → Fin 5 → Bool := fun u1 u2 => H u1.castSucc u2.castSucc
        ((wT3_5 G5H : ℤ) * sinkWeight m d
            (h.edge ex.val (v (σ 0)).val || h.edge ex.val (v (σ 1)).val || h.edge ex.val (v (σ 2)).val)
            (h.edge (v (σ 0)).val ex.val && h.edge (v (σ 1)).val ex.val && h.edge (v (σ 2)).val ex.val) +
         rawChiT3Swapped m H) := by
    intro st
    have ht3_all : ∀ x ∈ R8Tree.get3 [] F5T3Tree h5,
        x.2.1 < 5 ∧ x.2.2.1 < 5 ∧ x.2.2.2.1 < 5 ∧
        x.2.1 ≠ x.2.2.1 ∧ x.2.1 ≠ x.2.2.2.1 ∧ x.2.2.1 ≠ x.2.2.2.1 := by
      intro x hx
      have h1 := List.all_eq_true.mp hokT3.1 x hx
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h1
      exact ⟨h1.1.1.1.1.1.1.1.1, h1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.2,
             h1.1.1.1.1.1.2, h1.1.1.1.1.2, h1.1.1.1.2⟩
    have ht3_nd : ((R8Tree.get3 [] F5T3Tree h5).map (fun (_, r0, r1, r2, _, _) => r0 * 25 + r1 * 5 + r2)).Nodup := (f5_nodup_beta_t3 ⟨h5, hh5⟩).2
    let gT3 (t : Nat) (r0 r1 r2 : Fin 5) (yv : Nat) (ic : Bool) : ℤ :=
      (yv : ℤ) * sinkWeight m d
        (h.edge ex.val (v r0).val || h.edge ex.val (v r1).val || h.edge ex.val (v r2).val)
        (h.edge (v r0).val ex.val && h.edge (v r1).val ex.val && h.edge (v r2).val ex.val) +
      (if ic then
        let c := h.code4_3 (v r0).val (v r1).val (v r2).val ex.val
        let wi := if t == 2 then R8Tree.get2 0 G2T3_2Tree (R8Tree.get2 0 T3FlagIdxTree_2 c)
                  else R8Tree.get2 0 G2T3_5Tree (R8Tree.get2 0 T3FlagIdxTree_5 c)
        (m : ℤ) * (wi : ℤ)
      else 0)
    have hfold_t3 : ∀ (L : List (Nat × Nat × Nat × Nat × Nat × Bool)) (init : ABVal),
        (∀ x ∈ L, x.2.1 < 5 ∧ x.2.2.1 < 5 ∧ x.2.2.2.1 < 5 ∧
          x.2.1 ≠ x.2.2.1 ∧ x.2.1 ≠ x.2.2.2.1 ∧ x.2.2.1 ≠ x.2.2.2.1) →
        evalAB m d (L.foldl stepT3Fn init) = evalAB m d init +
          2 * (L.map (fun (t, r0, r1, r2, yv, ic) =>
            if hb : r0 < 5 ∧ r1 < 5 ∧ r2 < 5 then gT3 t ⟨r0, hb.1⟩ ⟨r1, hb.2.1⟩ ⟨r2, hb.2.2⟩ yv ic else 0)).sum := by
      intro L; induction L with
      | nil => intro init _; simp
      | cons x xs ih =>
        intro init hL
        rcases x with ⟨t, r0, r1, r2, yv, ic⟩
        have hx := hL (t, r0, r1, r2, yv, ic) (List.Mem.head _)
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, hx.1, hx.2.1, hx.2.2.1, and_self, ↓reduceDIte]
        rw [ih _ (fun z hz => hL z (List.Mem.tail _ hz))]
        dsimp only [stepT3Fn, gT3]
        have hu0 : pick5 v0 v1 v2 v3 v4 r0 = (v ⟨r0, hx.1⟩).val := rfl
        have hu1 : pick5 v0 v1 v2 v3 v4 r1 = (v ⟨r1, hx.2.1⟩).val := rfl
        have hu2 : pick5 v0 v1 v2 v3 v4 r2 = (v ⟨r2, hx.2.2.1⟩).val := rfl
        rw [hu0, hu1, hu2]
        have hstep_y : evalAB m d (if (yv == 0) = true then init else
            let y2 := 2 * yv
            let inEx := h.edge ex.val (v ⟨r0, hx.1⟩).val || h.edge ex.val (v ⟨r1, hx.2.1⟩).val || h.edge ex.val (v ⟨r2, hx.2.2.1⟩).val
            let outAll := h.edge (v ⟨r0, hx.1⟩).val ex.val && h.edge (v ⟨r1, hx.2.1⟩).val ex.val && h.edge (v ⟨r2, hx.2.2.1⟩).val ex.val
            if !inEx then (if !outAll then (init.addApos y2).addBneg y2 else init) else init.addBneg y2) =
            evalAB m d init + 2 * ((yv : ℤ) * sinkWeight m d
              (h.edge ex.val (v ⟨r0, hx.1⟩).val || h.edge ex.val (v ⟨r1, hx.2.1⟩).val || h.edge ex.val (v ⟨r2, hx.2.2.1⟩).val)
              (h.edge (v ⟨r0, hx.1⟩).val ex.val && h.edge (v ⟨r1, hx.2.1⟩).val ex.val && h.edge (v ⟨r2, hx.2.2.1⟩).val ex.val)) := by
          by_cases hy : yv = 0
          · subst hy; simp
          · have hb0 : (yv == 0) = false := beq_false_of_ne hy
            simp only [hb0, Bool.false_eq_true, ↓reduceIte]
            rw [evalAB_sinkStep m d init (2 * yv) _ _ (disj_in_out_n3 h hasymm (v ⟨r0, hx.1⟩).isLt (v ⟨r1, hx.2.1⟩).isLt (v ⟨r2, hx.2.2.1⟩).isLt ex.isLt)]
            push_cast; ring
        cases ic
        · simp only [Bool.false_eq_true, ↓reduceIte, hstep_y]; ring
        · simp only [↓reduceIte, evalAB_addApos, hstep_y]; push_cast; ring
    rw [hfold_t3 _ st ht3_all, sum_t3_list_eq _ ht3_all ht3_nd gT3 (fun _ _ _ => by simp [gT3])]
    rw [sum_perm5_dep3 _ (fun r0 r1 r2 : Fin 5 =>
        let res := lookupF5T3 (R8Tree.get3 [] F5T3Tree h5) r0.val r1.val r2.val
        gT3 res.1 r0 r1 r2 res.2.1 res.2.2) (fun σ => ?_)]
    let π := extPerm6 ex v hv_inj hv_ne σ
    have hw := (f5Weights_of_iso ⟨h5, hh5⟩ σ).2.2
    dsimp only [gT3]
    rw [hG5_eq σ, hw]
    dsimp only
    refine add_left_cancel_iff.mpr ?_
    unfold rawChiT3Swapped rawChiT3
    dsimp only
    let π' := π * Equiv.swap (3 : Fin 6) 5
    have hp0 : π' 0 = v (σ 0) :=
      (congrArg π (by decide : Equiv.swap (3 : Fin 6) 5 0 = (0 : Fin 5).castSucc)).trans (extPerm6_castSucc ex v hv_inj hv_ne σ 0)
    have hp1 : π' 1 = v (σ 1) :=
      (congrArg π (by decide : Equiv.swap (3 : Fin 6) 5 1 = (1 : Fin 5).castSucc)).trans (extPerm6_castSucc ex v hv_inj hv_ne σ 1)
    have hp2 : π' 2 = v (σ 2) :=
      (congrArg π (by decide : Equiv.swap (3 : Fin 6) 5 2 = (2 : Fin 5).castSucc)).trans (extPerm6_castSucc ex v hv_inj hv_ne σ 2)
    have hp3 : π' 3 = ex :=
      (congrArg π (by decide : Equiv.swap (3 : Fin 6) 5 3 = 5)).trans (extPerm6_last ex v hv_inj hv_ne σ)
    have hp4 : π' 4 = v (σ 4) :=
      (congrArg π (by decide : Equiv.swap (3 : Fin 6) 5 4 = (4 : Fin 5).castSucc)).trans (extPerm6_castSucc ex v hv_inj hv_ne σ 4)
    have hp5 : π' 5 = v (σ 3) :=
      (congrArg π (by decide : Equiv.swap (3 : Fin 6) 5 5 = (3 : Fin 5).castSucc)).trans (extPerm6_castSucc ex v hv_inj hv_ne σ 3)
    have hc012 : (G6.ofRel (fun u1 u2 => h.toRel (π' u1) (π' u2))).code3 0 1 2 =
        g5.code3 (σ 0).val (σ 1).val (σ 2).val := by
      refine (ofRel_perm_code3 h π' 0 1 2).trans ?_
      rw [hp0, hp1, hp2]
      unfold G6.code3 G6.trit
      rw [hmat_e (σ 0) (σ 1), hmat_e (σ 1) (σ 0), hmat_e (σ 0) (σ 2), hmat_e (σ 2) (σ 0),
          hmat_e (σ 1) (σ 2), hmat_e (σ 2) (σ 1)]
    have hc43 : (G6.ofRel (fun u1 u2 => h.toRel (π' u1) (π' u2))).code4_3 0 1 2 3 =
        h.code4_3 (v (σ 0)).val (v (σ 1)).val (v (σ 2)).val ex.val :=
      (ofRel_perm_code4_3 h π' 0 1 2 3).trans (by rw [hp0, hp1, hp2, hp3])
    change (if ((G6.ofRel (fun u1 u2 => h.toRel (π' u1) (π' u2))).code3 0 1 2 == 12 ||
                (G6.ofRel (fun u1 u2 => h.toRel (π' u1) (π' u2))).code3 0 1 2 == 13) &&
               h.toRel (π' 0) (π' 4) && h.toRel (π' 1) (π' 4) && h.toRel (π' 2) (π' 4) &&
               h.toRel (π' 0) (π' 5) && h.toRel (π' 1) (π' 5) && h.toRel (π' 2) (π' 5) &&
               !h.toRel (π' 4) (π' 5) && !h.toRel (π' 5) (π' 4) then
              (m : ℤ) * (((if (G6.ofRel (fun u1 u2 => h.toRel (π' u1) (π' u2))).code3 0 1 2 == 12 then
                R8Tree.get2 0 G2T3_2Tree (R8Tree.get2 0 T3FlagIdxTree_2 ((G6.ofRel (fun u1 u2 => h.toRel (π' u1) (π' u2))).code4_3 0 1 2 3))
              else
                R8Tree.get2 0 G2T3_5Tree (R8Tree.get2 0 T3FlagIdxTree_5 ((G6.ofRel (fun u1 u2 => h.toRel (π' u1) (π' u2))).code4_3 0 1 2 3))) : Nat) : ℤ)
            else 0) = _
    rw [hc012, hc43, hp0, hp1, hp2, hp4, hp5]
    simp only [G6.toRel, ← hmat_e]
    have h01 : σ 0 ≠ σ 1 := fun heq => (by decide : (0 : Fin 5) ≠ 1) (σ.injective heq)
    have h02 : σ 0 ≠ σ 2 := fun heq => (by decide : (0 : Fin 5) ≠ 2) (σ.injective heq)
    have h12 : σ 1 ≠ σ 2 := fun heq => (by decide : (1 : Fin 5) ≠ 2) (σ.injective heq)
    have h40 : σ 4 ≠ σ 0 := fun heq => (by decide : (4 : Fin 5) ≠ 0) (σ.injective heq)
    have h41 : σ 4 ≠ σ 1 := fun heq => (by decide : (4 : Fin 5) ≠ 1) (σ.injective heq)
    have h42 : σ 4 ≠ σ 2 := fun heq => (by decide : (4 : Fin 5) ≠ 2) (σ.injective heq)
    have h30 : σ 3 ≠ σ 0 := fun heq => (by decide : (3 : Fin 5) ≠ 0) (σ.injective heq)
    have h31 : σ 3 ≠ σ 1 := fun heq => (by decide : (3 : Fin 5) ≠ 1) (σ.injective heq)
    have h32 : σ 3 ≠ σ 2 := fun heq => (by decide : (3 : Fin 5) ≠ 2) (σ.injective heq)
    have h43' : σ 4 ≠ σ 3 := fun heq => (by decide : (4 : Fin 5) ≠ 3) (σ.injective heq)
    have hot := otherTwo5_spec (σ 0) (σ 1) (σ 2) h01 h02 h12 (σ 4) (σ 3) h40 h41 h42 h30 h31 h32 h43'
    have hchi_other :
        (g5.edge (σ 0).val (otherTwo5 (σ 0).val (σ 1).val (σ 2).val).1 &&
         g5.edge (σ 1).val (otherTwo5 (σ 0).val (σ 1).val (σ 2).val).1 &&
         g5.edge (σ 2).val (otherTwo5 (σ 0).val (σ 1).val (σ 2).val).1 &&
         g5.edge (σ 0).val (otherTwo5 (σ 0).val (σ 1).val (σ 2).val).2 &&
         g5.edge (σ 1).val (otherTwo5 (σ 0).val (σ 1).val (σ 2).val).2 &&
         g5.edge (σ 2).val (otherTwo5 (σ 0).val (σ 1).val (σ 2).val).2 &&
         !g5.edge (otherTwo5 (σ 0).val (σ 1).val (σ 2).val).1 (otherTwo5 (σ 0).val (σ 1).val (σ 2).val).2 &&
         !g5.edge (otherTwo5 (σ 0).val (σ 1).val (σ 2).val).2 (otherTwo5 (σ 0).val (σ 1).val (σ 2).val).1) =
        (g5.edge (σ 0).val (σ 4).val && g5.edge (σ 1).val (σ 4).val && g5.edge (σ 2).val (σ 4).val &&
         g5.edge (σ 0).val (σ 3).val && g5.edge (σ 1).val (σ 3).val && g5.edge (σ 2).val (σ 3).val &&
         !g5.edge (σ 4).val (σ 3).val && !g5.edge (σ 3).val (σ 4).val) := by
      rcases hot with h1 | h1
      · rw [h1]
      · rw [h1]; dsimp only
        cases g5.edge (σ 0).val (σ 4).val <;> cases g5.edge (σ 1).val (σ 4).val <;>
        cases g5.edge (σ 2).val (σ 4).val <;> cases g5.edge (σ 0).val (σ 3).val <;>
        cases g5.edge (σ 1).val (σ 3).val <;> cases g5.edge (σ 2).val (σ 3).val <;>
        cases g5.edge (σ 4).val (σ 3).val <;> cases g5.edge (σ 3).val (σ 4).val <;> rfl
    have hres_mem_of_ic : ∀ (l : List (Nat × Nat × Nat × Nat × Nat × Bool)),
        (lookupF5T3 l (σ 0).val (σ 1).val (σ 2).val).2.2 = true →
        ((lookupF5T3 l (σ 0).val (σ 1).val (σ 2).val).1, (σ 0).val, (σ 1).val, (σ 2).val,
         (lookupF5T3 l (σ 0).val (σ 1).val (σ 2).val).2.1,
         (lookupF5T3 l (σ 0).val (σ 1).val (σ 2).val).2.2) ∈ l := by
      intro l; induction l with
      | nil => simp [lookupF5T3]
      | cons x xs ihx =>
        rcases x with ⟨xt, x0, x1, x2, xy, xic⟩
        unfold lookupF5T3
        by_cases he : (x0 == (σ 0).val && x1 == (σ 1).val && x2 == (σ 2).val) = true
        · intro _; simp only [he, ↓reduceIte]
          simp only [Bool.and_eq_true, beq_iff_eq] at he
          rw [← he.1.1, ← he.1.2, ← he.2]; exact List.Mem.head _
        · intro h'; simp only [he, Bool.false_eq_true, ↓reduceIte] at h' ⊢
          exact List.Mem.tail _ (ihx h')
    set res := lookupF5T3 (R8Tree.get3 [] F5T3Tree h5) (σ 0).val (σ 1).val (σ 2).val
    by_cases hcond : ((g5.code3 (σ 0).val (σ 1).val (σ 2).val == 12 || g5.code3 (σ 0).val (σ 1).val (σ 2).val == 13) &&
        g5.edge (σ 0).val (σ 4).val && g5.edge (σ 1).val (σ 4).val && g5.edge (σ 2).val (σ 4).val &&
        g5.edge (σ 0).val (σ 3).val && g5.edge (σ 1).val (σ 3).val && g5.edge (σ 2).val (σ 3).val &&
        !g5.edge (σ 4).val (σ 3).val && !g5.edge (σ 3).val (σ 4).val) = true
    · have hmem_p := mem_perms5_of_perm (σ * Equiv.swap (3 : Fin 5) 4)
      have hchi_p := List.all_eq_true.mp hokT3Chi _ hmem_p
      have hs0 : (σ * Equiv.swap (3 : Fin 5) 4) 0 = σ 0 := by simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
      have hs1 : (σ * Equiv.swap (3 : Fin 5) 4) 1 = σ 1 := by simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
      have hs2 : (σ * Equiv.swap (3 : Fin 5) 4) 2 = σ 2 := by simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
      have hs3 : (σ * Equiv.swap (3 : Fin 5) 4) 3 = σ 4 := by simp [Equiv.Perm.mul_apply]
      have hs4 : (σ * Equiv.swap (3 : Fin 5) 4) 4 = σ 3 := by simp [Equiv.Perm.mul_apply]
      have hcond_and := hcond
      simp only [g5, Bool.and_eq_true] at hcond_and
      simp only [hs0, hs1, hs2, hs3, hs4, hcond_and] at hchi_p
      have hres_ic : res.2.2 = true := hchi_p
      have hres_mem := hres_mem_of_ic _ hres_ic
      have hok_e := List.all_eq_true.mp hokT3.1 _ hres_mem
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok_e
      have ht_cases : res.1 = 2 ∨ res.1 = 5 := hok_e.1.1.2
      have hcode_sig : g5.code3 (σ 0).val (σ 1).val (σ 2).val = sig3Code res.1 := hok_e.1.2
      have ht_eq : (g5.code3 (σ 0).val (σ 1).val (σ 2).val == 12) = (res.1 == 2) := by
        rcases ht_cases with h2 | h5'
        · rw [hcode_sig, h2]; rfl
        · rw [hcode_sig, h5']; rfl
      rw [ite_eq_left hcond]
      simp only [hres_ic, ht_eq, ↓reduceIte]
    · have hres_ic : res.2.2 = false := by
        cases hrt : res.2.2
        · rfl
        · exfalso
          have hres_mem := hres_mem_of_ic _ hrt
          have hok_e := List.all_eq_true.mp hokT3.1 _ hres_mem
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok_e
          have ht_cases : res.1 = 2 ∨ res.1 = 5 := hok_e.1.1.2
          have hcode_sig : g5.code3 (σ 0).val (σ 1).val (σ 2).val = sig3Code res.1 := hok_e.1.2
          have hcc : (g5.code3 (σ 0).val (σ 1).val (σ 2).val == 12 || g5.code3 (σ 0).val (σ 1).val (σ 2).val == 13) = true := by
            rcases ht_cases with h2 | h5'
            · rw [hcode_sig, h2]; rfl
            · rw [hcode_sig, h5']; rfl
          have hic_eq : res.2.2 =
              (g5.edge (σ 0).val (otherTwo5 (σ 0).val (σ 1).val (σ 2).val).1 &&
               g5.edge (σ 1).val (otherTwo5 (σ 0).val (σ 1).val (σ 2).val).1 &&
               g5.edge (σ 2).val (otherTwo5 (σ 0).val (σ 1).val (σ 2).val).1 &&
               g5.edge (σ 0).val (otherTwo5 (σ 0).val (σ 1).val (σ 2).val).2 &&
               g5.edge (σ 1).val (otherTwo5 (σ 0).val (σ 1).val (σ 2).val).2 &&
               g5.edge (σ 2).val (otherTwo5 (σ 0).val (σ 1).val (σ 2).val).2 &&
               !g5.edge (otherTwo5 (σ 0).val (σ 1).val (σ 2).val).1 (otherTwo5 (σ 0).val (σ 1).val (σ 2).val).2 &&
               !g5.edge (otherTwo5 (σ 0).val (σ 1).val (σ 2).val).2 (otherTwo5 (σ 0).val (σ 1).val (σ 2).val).1) := hok_e.2
          rw [hchi_other] at hic_eq
          have hchi_t : (g5.edge (σ 0).val (σ 4).val && g5.edge (σ 1).val (σ 4).val && g5.edge (σ 2).val (σ 4).val &&
              g5.edge (σ 0).val (σ 3).val && g5.edge (σ 1).val (σ 3).val && g5.edge (σ 2).val (σ 3).val &&
              !g5.edge (σ 4).val (σ 3).val && !g5.edge (σ 3).val (σ 4).val) = true := hic_eq.symm.trans hrt
          apply hcond
          simp only [Bool.and_eq_true] at hchi_t ⊢
          exact ⟨⟨⟨⟨⟨⟨⟨⟨hcc, hchi_t.1.1.1.1.1.1.1⟩, hchi_t.1.1.1.1.1.1.2⟩, hchi_t.1.1.1.1.1.2⟩,
                 hchi_t.1.1.1.1.2⟩, hchi_t.1.1.1.2⟩, hchi_t.1.1.2⟩, hchi_t.1.2⟩, hchi_t.2⟩
      simp only [hcond, hres_ic, Bool.false_eq_true, ↓reduceIte]
  
  let inEx5 := h.edge ex.val v0 || h.edge ex.val v1 || h.edge ex.val v2 || h.edge ex.val v3 || h.edge ex.val v4
  let outAll5 := h.edge v0 ex.val && h.edge v1 ex.val && h.edge v2 ex.val && h.edge v3 ex.val && h.edge v4 ex.val
  let stepP5Fn := fun (a : ABVal) (x : Nat × Nat) =>
    let (_sv, yw) := x
    if !inEx5 then (if !outAll5 then (a.addApos yw).addBneg yw else a)
    else a.addBneg yw
  have hstep5 : ∀ (st : ABVal),
      evalAB m d ((R8Tree.get3 [] F5P5Tree h5).foldl stepP5Fn st) = evalAB m d st +
      ∑ σ : Equiv.Perm (Fin 5),
        let π := extPerm6 ex v hv_inj hv_ne σ
        let H : Fin 6 → Fin 6 → Bool := fun a b => h.toRel (π a) (π b)
        let g := G6.ofRel H
        if H 1 0 && H 2 0 && H 3 0 && H 4 0 then
          ((R8Tree.get4 (0 : Nat) YP5CodeTree (g.code4 1 2 3 4) : Nat) : ℤ) * sinkWeight m d
            (H 5 0 || H 5 1 || H 5 2 || H 5 3 || H 5 4)
            (H 0 5 && H 1 5 && H 2 5 && H 3 5 && H 4 5)
        else 0 := by
    intro st
    have hfold_p5 : evalAB m d ((R8Tree.get3 [] F5P5Tree h5).foldl stepP5Fn st) =
        evalAB m d st + ((R8Tree.get3 [] F5P5Tree h5).map (fun (_, yw) => (yw : ℤ))).sum * sinkWeight m d inEx5 outAll5 := by
      rw [evalAB_foldl m d stepP5Fn (fun (_, yw) => (yw : ℤ) * sinkWeight m d inEx5 outAll5) (fun a (_, yw) =>
        evalAB_sinkStep m d a yw inEx5 outAll5 (disj_in_out_n5 h hasymm hv0 hv1 hv2 hv3 hv4 ex.isLt))]
      congr 1
      clear st
      induction R8Tree.get3 [] F5P5Tree h5 with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [hfold_p5]
    congr 1
    have hp5_valid : ∀ x ∈ R8Tree.get3 [] F5P5Tree h5, x.1 < 5 := by
      intro x hx
      have h1 := List.all_eq_true.mp hokP5.1.1 x hx
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      exact h1.1
    have hp5_nd : ((R8Tree.get3 [] F5P5Tree h5).map (fun (v, _) => v)).Nodup := f5_p5_nodup ⟨h5, hh5⟩
    rw [sum_p5_list_eq _ hp5_valid hp5_nd]
    have hin_perm : ∀ σ : Equiv.Perm (Fin 5),
        (h.edge ex.val (v (σ 0)).val || h.edge ex.val (v (σ 1)).val || h.edge ex.val (v (σ 2)).val ||
         h.edge ex.val (v (σ 3)).val || h.edge ex.val (v (σ 4)).val) = inEx5 := by
      intro σ
      have h_or5 : ∀ (f : Fin 5 → Bool),
          (f 0 || f 1 || f 2 || f 3 || f 4) = true ↔ ∃ i : Fin 5, f i = true := fun f => by
        simp only [Bool.or_eq_true]
        constructor
        · rintro ((((h0 | h1) | h2) | h3) | h4)
          · exact ⟨0, h0⟩
          · exact ⟨1, h1⟩
          · exact ⟨2, h2⟩
          · exact ⟨3, h3⟩
          · exact ⟨4, h4⟩
        · rintro ⟨i, hi⟩
          fin_cases i
          · exact Or.inl (Or.inl (Or.inl (Or.inl hi)))
          · exact Or.inl (Or.inl (Or.inl (Or.inr hi)))
          · exact Or.inl (Or.inl (Or.inr hi))
          · exact Or.inl (Or.inr hi)
          · exact Or.inr hi
      apply Bool.eq_iff_iff.mpr
      change (h.edge ex.val (v (σ 0)).val || h.edge ex.val (v (σ 1)).val || h.edge ex.val (v (σ 2)).val ||
              h.edge ex.val (v (σ 3)).val || h.edge ex.val (v (σ 4)).val) = true ↔
             (h.edge ex.val (v 0).val || h.edge ex.val (v 1).val || h.edge ex.val (v 2).val ||
              h.edge ex.val (v 3).val || h.edge ex.val (v 4).val) = true
      rw [h_or5 (fun i => h.edge ex.val (v (σ i)).val), h_or5 (fun i => h.edge ex.val (v i).val)]
      exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨i, hi⟩ => ⟨σ⁻¹ i, by simpa using hi⟩⟩
    have hout_perm : ∀ σ : Equiv.Perm (Fin 5),
        (h.edge (v (σ 0)).val ex.val && h.edge (v (σ 1)).val ex.val && h.edge (v (σ 2)).val ex.val &&
         h.edge (v (σ 3)).val ex.val && h.edge (v (σ 4)).val ex.val) = outAll5 := by
      intro σ
      have h_and5 : ∀ (f : Fin 5 → Bool),
          (f 0 && f 1 && f 2 && f 3 && f 4) = true ↔ ∀ i : Fin 5, f i = true := fun f => by
        simp only [Bool.and_eq_true]
        constructor
        · intro ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ i; fin_cases i <;> assumption
        · intro hall; exact ⟨⟨⟨⟨hall 0, hall 1⟩, hall 2⟩, hall 3⟩, hall 4⟩
      apply Bool.eq_iff_iff.mpr
      change (h.edge (v (σ 0)).val ex.val && h.edge (v (σ 1)).val ex.val && h.edge (v (σ 2)).val ex.val &&
              h.edge (v (σ 3)).val ex.val && h.edge (v (σ 4)).val ex.val) = true ↔
             (h.edge (v 0).val ex.val && h.edge (v 1).val ex.val && h.edge (v 2).val ex.val &&
              h.edge (v 3).val ex.val && h.edge (v 4).val ex.val) = true
      rw [h_and5 (fun i => h.edge (v (σ i)).val ex.val), h_and5 (fun i => h.edge (v i).val ex.val)]
      exact ⟨fun hall i => by simpa using hall (σ⁻¹ i), fun hall i => hall (σ i)⟩
    have hrhs : (∑ σ : Equiv.Perm (Fin 5),
        let π := extPerm6 ex v hv_inj hv_ne σ
        let H : Fin 6 → Fin 6 → Bool := fun a b => h.toRel (π a) (π b)
        let g := G6.ofRel H
        if H 1 0 && H 2 0 && H 3 0 && H 4 0 then
          ((R8Tree.get4 (0 : Nat) YP5CodeTree (g.code4 1 2 3 4) : Nat) : ℤ) * sinkWeight m d
            (H 5 0 || H 5 1 || H 5 2 || H 5 3 || H 5 4)
            (H 0 5 && H 1 5 && H 2 5 && H 3 5 && H 4 5)
        else 0) =
        (∑ σ : Equiv.Perm (Fin 5),
          if g5.edge (σ 1).val (σ 0).val && g5.edge (σ 2).val (σ 0).val &&
             g5.edge (σ 3).val (σ 0).val && g5.edge (σ 4).val (σ 0).val then
            ((R8Tree.get4 (0 : Nat) YP5CodeTree (g5.code4 (σ 1).val (σ 2).val (σ 3).val (σ 4).val) : Nat) : ℤ)
          else 0) * sinkWeight m d inEx5 outAll5 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hc4 : (G6.ofRel (fun a b => h.toRel (extPerm6 ex v hv_inj hv_ne σ a) (extPerm6 ex v hv_inj hv_ne σ b))).code4 1 2 3 4 =
          g5.code4 (σ 1).val (σ 2).val (σ 3).val (σ 4).val := by
        have hp1 : extPerm6 ex v hv_inj hv_ne σ 1 = v (σ 1) := extPerm6_castSucc ex v hv_inj hv_ne σ 1
        have hp2 : extPerm6 ex v hv_inj hv_ne σ 2 = v (σ 2) := extPerm6_castSucc ex v hv_inj hv_ne σ 2
        have hp3 : extPerm6 ex v hv_inj hv_ne σ 3 = v (σ 3) := extPerm6_castSucc ex v hv_inj hv_ne σ 3
        have hp4 : extPerm6 ex v hv_inj hv_ne σ 4 = v (σ 4) := extPerm6_castSucc ex v hv_inj hv_ne σ 4
        refine (ofRel_perm_code4 h (extPerm6 ex v hv_inj hv_ne σ) 1 2 3 4).trans ?_
        rw [hp1, hp2, hp3, hp4]
        unfold G6.code4 G6.trit
        rw [hmat_e (σ 1) (σ 2), hmat_e (σ 2) (σ 1), hmat_e (σ 1) (σ 3), hmat_e (σ 3) (σ 1),
            hmat_e (σ 1) (σ 4), hmat_e (σ 4) (σ 1), hmat_e (σ 2) (σ 3), hmat_e (σ 3) (σ 2),
            hmat_e (σ 2) (σ 4), hmat_e (σ 4) (σ 2), hmat_e (σ 3) (σ 4), hmat_e (σ 4) (σ 3)]
      have hp0 : extPerm6 ex v hv_inj hv_ne σ 0 = v (σ 0) := extPerm6_castSucc ex v hv_inj hv_ne σ 0
      have hp1 : extPerm6 ex v hv_inj hv_ne σ 1 = v (σ 1) := extPerm6_castSucc ex v hv_inj hv_ne σ 1
      have hp2 : extPerm6 ex v hv_inj hv_ne σ 2 = v (σ 2) := extPerm6_castSucc ex v hv_inj hv_ne σ 2
      have hp3 : extPerm6 ex v hv_inj hv_ne σ 3 = v (σ 3) := extPerm6_castSucc ex v hv_inj hv_ne σ 3
      have hp4 : extPerm6 ex v hv_inj hv_ne σ 4 = v (σ 4) := extPerm6_castSucc ex v hv_inj hv_ne σ 4
      have hp5 : extPerm6 ex v hv_inj hv_ne σ 5 = ex := extPerm6_last ex v hv_inj hv_ne σ
      dsimp only
      rw [hc4]
      simp only [G6.toRel, hp0, hp1, hp2, hp3, hp4, hp5, ← hmat_e, hin_perm σ, hout_perm σ]
      split_ifs <;> ring
    rw [hrhs]
    congr 1
    have hper_v : ∀ r : Fin 5,
        (lookupF5P5 (R8Tree.get3 [] F5P5Tree h5) r.val : ℤ) =
        ∑ σ : Equiv.Perm (Fin 5),
          if σ 0 = r ∧ g5.edge (σ 1).val (σ 0).val && g5.edge (σ 2).val (σ 0).val &&
                       g5.edge (σ 3).val (σ 0).val && g5.edge (σ 4).val (σ 0).val then
            ((R8Tree.get4 (0 : Nat) YP5CodeTree (g5.code4 (σ 1).val (σ 2).val (σ 3).val (σ 4).val) : Nat) : ℤ)
          else 0 := by
      intro r
      have hmem5 : r.val ∈ ([0, 1, 2, 3, 4] : List Nat) := by fin_cases r <;> decide
      have hv_ok := List.all_eq_true.mp hokP5.2 r.val hmem5
      have hisSink_iff : (∀ σ : Equiv.Perm (Fin 5), σ 0 = r →
          (g5.edge (σ 1).val (σ 0).val && g5.edge (σ 2).val (σ 0).val &&
           g5.edge (σ 3).val (σ 0).val && g5.edge (σ 4).val (σ 0).val) =
          ([0, 1, 2, 3, 4].all (fun k => k == r.val || g5.edge k r.val))) := by
        intro σ hσ0
        rw [hσ0]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq]
        constructor
        · intro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ k hk
          have hklt : k < 5 := by simp at hk; omega
          let kf : Fin 5 := ⟨k, hklt⟩
          by_cases hkr : kf = r
          · left; exact congrArg Fin.val hkr
          · right
            have hinv : σ⁻¹ kf ≠ 0 := fun h0 => hkr (by
              have h' : σ (σ⁻¹ kf) = σ 0 := congrArg σ h0
              simpa [hσ0] using h')
            have hkf : kf = σ (σ⁻¹ kf) := by simp
            change g5.edge kf.val r.val = true
            rw [hkf]
            generalize hx : σ⁻¹ kf = x at hinv ⊢
            fin_cases x
            · exact absurd rfl hinv
            · exact h1
            · exact h2
            · exact h3
            · exact h4
        · intro hall
          have hne0 : ∀ i : Fin 5, i ≠ 0 → g5.edge (σ i).val r.val = true := fun i hi => by
            have hm : (σ i).val ∈ ([0, 1, 2, 3, 4] : List Nat) := by
              generalize (σ i) = x; fin_cases x <;> decide
            rcases hall (σ i).val hm with heq | hedge
            · exact absurd (σ.injective ((Fin.ext heq).trans hσ0.symm)) hi
            · exact hedge
          exact ⟨⟨⟨hne0 1 (by decide), hne0 2 (by decide)⟩, hne0 3 (by decide)⟩, hne0 4 (by decide)⟩
      by_cases hsink : ([0, 1, 2, 3, 4].all (fun k => k == r.val || g5.edge k r.val)) = true
      · have hsink' : ([0, 1, 2, 3, 4].all (fun k => k == r.val || (getF5G h5).edge k r.val)) = true := hsink
        simp only [hsink', Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hv_ok
        rw [← hv_ok]
        have hfold_eq := foldl_nat_add_eq_sum perms5
          (fun (p0, p1, p2, p3, p4) => if p0 == r.val then R8Tree.get4 0 YP5CodeTree (g5.code4 p1 p2 p3 p4) else 0) 0
        have hstep_same :
            (perms5.foldl (fun (acc : Nat) (p : Nat × Nat × Nat × Nat × Nat) =>
              if p.1 = r.val then acc + R8Tree.get4 0 YP5CodeTree ((getF5G h5).code4 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) else acc) 0) =
            (perms5.foldl (fun (acc : Nat) (p : Nat × Nat × Nat × Nat × Nat) =>
              acc + (let (p0, p1, p2, p3, p4) := p
                     if p0 == r.val then R8Tree.get4 0 YP5CodeTree (g5.code4 p1 p2 p3 p4) else 0)) 0) := by
          congr 1; funext acc ⟨p0, p1, p2, p3, p4⟩; dsimp only [g5]; simp only [beq_iff_eq]; split_ifs <;> omega
        rw [hstep_same, hfold_eq, Nat.cast_zero, zero_add, ← sum_perm5_eq_list]
        refine Finset.sum_congr rfl fun σ _ => ?_
        by_cases hσ0 : σ 0 = r
        · rw [hisSink_iff σ hσ0]
          simp only [hsink, hσ0, beq_self_eq_true, true_and, ↓reduceIte]
        · have hbe : ((σ 0).val == r.val) = false := beq_false_of_ne (fun heq => hσ0 (Fin.ext heq))
          simp only [hbe, Bool.false_eq_true, ↓reduceIte, hσ0, false_and, Nat.cast_zero]
      · have hsinkf : ([0, 1, 2, 3, 4].all (fun k => k == r.val || g5.edge k r.val)) = false :=
          Bool.eq_false_iff.mpr hsink
        have hsinkf' : ([0, 1, 2, 3, 4].all (fun k => k == r.val || (getF5G h5).edge k r.val)) = false := hsinkf
        simp only [hsinkf', Bool.not_false, ↓reduceIte, beq_iff_eq] at hv_ok
        rw [hv_ok, Nat.cast_zero]
        symm
        refine Finset.sum_eq_zero fun σ _ => ?_
        by_cases hσ0 : σ 0 = r
        · rw [hisSink_iff σ hσ0]
          simp only [hσ0, true_and, hsinkf, Bool.false_eq_true, ↓reduceIte]
        · simp only [hσ0, false_and, ↓reduceIte]
    simp_rw [hper_v]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_eq_single (σ 0)]
    · simp
    · intro r _ hne; simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  
  rw [hstep5, hstep4, hstep3, hstep2, hstep1]
  have hadd_assoc : ∀ a b c d1 e f : ℤ, a + b + c + d1 + e + f = a + (b + c + d1 + e + f) := fun _ _ _ _ _ _ => by ring
  rw [hadd_assoc]
  refine congrArg (evalAB m d acc + ·) ?_
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  unfold rawF5Edge6
  dsimp only
  have hp0 : extPerm6 ex v hv_inj hv_ne σ 0 = v (σ 0) := extPerm6_castSucc ex v hv_inj hv_ne σ 0
  have hp1 : extPerm6 ex v hv_inj hv_ne σ 1 = v (σ 1) := extPerm6_castSucc ex v hv_inj hv_ne σ 1
  have hp2 : extPerm6 ex v hv_inj hv_ne σ 2 = v (σ 2) := extPerm6_castSucc ex v hv_inj hv_ne σ 2
  have hp5 : extPerm6 ex v hv_inj hv_ne σ 5 = ex := extPerm6_last ex v hv_inj hv_ne σ
  simp only [G6.toRel, hp0, hp1, hp2, hp5]
  rcases wLam5 (fun u1 u2 : Fin 5 => h.edge (extPerm6 ex v hv_inj hv_ne σ u1.castSucc).val (extPerm6 ex v hv_inj hv_ne σ u2.castSucc).val) with ⟨bv, yLam⟩
  dsimp only
  ring

end Part0DelHelpers

section MasterEvalBridge

private theorem evalAB_foldl_shift {α : Type*} (m d : ℕ) (step : ABVal → α → ABVal) (l : List α)
    (hshift : ∀ (st : ABVal) (x : α), evalAB m d (step st x) = evalAB m d st + evalAB m d (step ABVal.zero x))
    (acc : ABVal) :
    evalAB m d (l.foldl step acc) = evalAB m d acc + evalAB m d (l.foldl step ABVal.zero) := by
  have h1 := evalAB_foldl m d step (fun x => evalAB m d (step ABVal.zero x)) hshift l acc
  have h0 := evalAB_foldl m d step (fun x => evalAB m d (step ABVal.zero x)) hshift l ABVal.zero
  rw [evalAB_zero, zero_add] at h0
  rw [h1, h0]

private theorem evalAB_addSinkWeighted_shift (m d : ℕ) (q : SVal) (anyIn allOut : Bool) (st : ABVal) :
    evalAB m d (addSinkWeighted st q anyIn allOut) =
      evalAB m d st + evalAB m d (addSinkWeighted ABVal.zero q anyIn allOut) := by
  unfold addSinkWeighted
  cases anyIn <;> cases allOut <;> simp [evalAB_addA, evalAB_addB]
  ring

private theorem evalAB_evalBetaNeSplit_shift (m d : ℕ) (h : G6) (r0 r1 a b c d' : Nat) (isBeta : Bool) (st : ABVal) :
    evalAB m d (evalBetaNeSplit h r0 r1 a b c d' isBeta st) =
      evalAB m d st + evalAB m d (evalBetaNeSplit h r0 r1 a b c d' isBeta ABVal.zero) := by
  unfold evalBetaNeSplit
  cases isBeta <;> dsimp only
  · simp [evalAB_addA]
  · split_ifs <;> simp [evalAB_addA, evalAB_addApos] <;> ring

private theorem evalAB_evalWSOSBlock3_shift (m d : ℕ) (h : G6) (r0 r1 r2 a b c ia ib ic : Nat)
    (Q : Nat → Nat → SVal) (st : ABVal) :
    evalAB m d (evalWSOSBlock3 h r0 r1 r2 a b c ia ib ic Q st) =
      evalAB m d st + evalAB m d (evalWSOSBlock3 h r0 r1 r2 a b c ia ib ic Q ABVal.zero) := by
  unfold evalWSOSBlock3
  rw [evalAB_addSinkWeighted_shift, evalAB_addSinkWeighted_shift, evalAB_addSinkWeighted_shift]
  conv_rhs =>
    rw [evalAB_addSinkWeighted_shift, evalAB_addSinkWeighted_shift, evalAB_addSinkWeighted_shift]
  simp only [evalAB_zero, zero_add]; ring

private theorem evalAB_evalWSOSBlock2_shift (m d : ℕ) (h : G6) (u v a b c ia ib ic : Nat)
    (Q : Nat → Nat → SVal) (st : ABVal) :
    evalAB m d (evalWSOSBlock2 h u v a b c ia ib ic Q st) =
      evalAB m d st + evalAB m d (evalWSOSBlock2 h u v a b c ia ib ic Q ABVal.zero) := by
  unfold evalWSOSBlock2
  rw [evalAB_addSinkWeighted_shift, evalAB_addSinkWeighted_shift, evalAB_addSinkWeighted_shift]
  conv_rhs =>
    rw [evalAB_addSinkWeighted_shift, evalAB_addSinkWeighted_shift, evalAB_addSinkWeighted_shift]
  simp only [evalAB_zero, zero_add]; ring

private theorem evalAB_evalSinkT4_shift (m d : ℕ) (h : G6) (r0 r1 r2 r3 a b i1 i2 : Nat)
    (yTree : R8Tree Nat) (g3 : Nat × Nat × Nat) (st : ABVal) :
    evalAB m d (evalSinkT4 h r0 r1 r2 r3 a b i1 i2 yTree g3 st) =
      evalAB m d st + evalAB m d (evalSinkT4 h r0 r1 r2 r3 a b i1 i2 yTree g3 ABVal.zero) := by
  rcases g3 with ⟨pi, wi, mui⟩
  unfold evalSinkT4
  have hy_sh : ∀ (y : Nat) (inX outX : Bool) (s : ABVal),
      evalAB m d (if y == 0 then s else if !inX then (if !outX then (s.addApos y).addBneg y else s) else s.addBneg y) =
      evalAB m d s + evalAB m d (if y == 0 then ABVal.zero else if !inX then (if !outX then (ABVal.zero.addApos y).addBneg y else ABVal.zero) else ABVal.zero.addBneg y) := by
    intro y inX outX s
    split_ifs <;> simp [evalAB_addApos, evalAB_addBneg] <;> ring
  dsimp only
  generalize (h.edge a r0 || h.edge a r1 || h.edge a r2 || h.edge a r3) = inA
  generalize (h.edge r0 a && h.edge r1 a && h.edge r2 a && h.edge r3 a) = outA
  generalize (h.edge b r0 || h.edge b r1 || h.edge b r2 || h.edge b r3) = inB
  generalize (h.edge r0 b && h.edge r1 b && h.edge r2 b && h.edge r3 b) = outB
  generalize (outA && outB && !h.edge a b && !h.edge b a) = isChi
  cases isChi <;> cases (!inA && !outA) <;> cases (!inB && !outB) <;>
    (simp only [↓reduceIte, Bool.false_eq_true, evalAB_addApos, evalAB_addBneg]
     rw [hy_sh, hy_sh]
     conv_rhs => rw [hy_sh, hy_sh]
     simp only [evalAB_zero, zero_add]; ring)



 
theorem certSym_eq_evalF6Graph (m d : ℕ) (h : G6)
    (hasymm : ∀ u v : Fin 6, h.edge u.val v.val = true → h.edge v.val u.val = false)
    (hc3 : ∀ u v w : Fin 6, h.edge u.val v.val = true → h.edge v.val w.val = true → h.edge w.val u.val = false)
    (dw : DelWit6) (hdw : checkDelWit6 h dw = true) :
    certSym m d h.toRel = evalAB m d (evalF6Graph h dw) := by
  unfold checkDelWit6 at hdw
  simp only [Bool.and_eq_true] at hdw
  obtain ⟨⟨⟨⟨⟨hw0, hw1⟩, hw2⟩, hw3⟩, hw4⟩, hw5⟩ := hdw
  unfold evalF6Graph
  dsimp only
  
  rw [evalAB_foldl_shift m d _ sub4Splits (fun st (x0, x1, x2, x3, a, b) => by
    exact evalAB_foldl_shift m d _ (R8Tree.get4 [] T4MatchTree (h.code4 x0 x1 x2 x3)) (fun st' mt => by
      dsimp only
      split_ifs <;>
        (try (rw [evalAB_evalSinkT4_shift]; conv_rhs => rw [evalAB_evalSinkT4_shift])) <;>
        simp only [evalAB_addA, evalAB_zero, zero_add] <;> ring) st)]
  
  rw [evalAB_foldl_shift m d _ e33Splits (fun st (x0, x1, x2, a, b, c) => by
    exact evalAB_foldl_shift m d _ (R8Tree.get2 [] T3MatchTree (h.code3 x0 x1 x2)) (fun st' mt => by
      dsimp only
      split_ifs
      · rw [evalAB_evalWSOSBlock2_shift, evalAB_evalWSOSBlock3_shift]
        conv_rhs => rw [evalAB_evalWSOSBlock2_shift, evalAB_evalWSOSBlock3_shift]
        simp only [evalAB_zero, zero_add]; ring
      · rw [evalAB_evalWSOSBlock2_shift, evalAB_evalWSOSBlock2_shift]
        conv_rhs => rw [evalAB_evalWSOSBlock2_shift, evalAB_evalWSOSBlock2_shift]
        simp only [evalAB_zero, zero_add]; ring
      · exact evalAB_evalWSOSBlock2_shift m d h _ _ _ _ _ _ _ _ _ st'
      · rw [evalAB_evalWSOSBlock2_shift, evalAB_evalWSOSBlock3_shift]
        conv_rhs => rw [evalAB_evalWSOSBlock2_shift, evalAB_evalWSOSBlock3_shift]
        simp only [evalAB_zero, zero_add]; ring) st)]
  
  rw [evalAB_foldl_shift m d _ ord2Pairs (fun st (r0, r1, x0, x1, x2, x3) => by
    dsimp only
    split_ifs
    · rw [evalAB_evalBetaNeSplit_shift, evalAB_evalBetaNeSplit_shift, evalAB_evalBetaNeSplit_shift]
      conv_rhs => rw [evalAB_evalBetaNeSplit_shift, evalAB_evalBetaNeSplit_shift, evalAB_evalBetaNeSplit_shift]
      simp only [evalAB_zero, zero_add]; ring
    · simp)]
  
  rw [evalAB_foldl_shift m d _ lam43List_1 (fun st (r, a, b, c, x, y) => by
    dsimp only; split_ifs <;> simp [evalAB_addApos])]
  rw [evalAB_foldl_shift m d _ lam43List_0 (fun st (r, a, b, c, x, y) => by
    dsimp only; split_ifs <;> simp [evalAB_addApos])]
  
  rw [evalAB_foldl_shift m d _ e33HalfSplits (fun st (a, b, c, d', e, f) => by
    dsimp only; simp [evalAB_addA])]
  
  have hlam_comb :
      evalAB m d (lam43List_0.foldl (fun st (r, a, b, c, x, y) =>
        if h.edge r x && h.edge r y && !h.edge x y && !h.edge y x then
          st.addApos (12 * R8Tree.get4 0 G2Lam4Tree (h.code4 r a b c))
        else st) ABVal.zero) +
      evalAB m d (lam43List_1.foldl (fun st (r, a, b, c, x, y) =>
        if h.edge r x && h.edge r y && !h.edge x y && !h.edge y x then
          st.addApos (12 * R8Tree.get4 0 G2Lam4Tree (h.code4 r a b c))
        else st) ABVal.zero) =
      evalAB m d (lam43List_1.foldl (fun st (r, a, b, c, x, y) =>
        if h.edge r x && h.edge r y && !h.edge x y && !h.edge y x then
          st.addApos (12 * R8Tree.get4 0 G2Lam4Tree (h.code4 r a b c))
        else st) (lam43List_0.foldl (fun st (r, a, b, c, x, y) =>
        if h.edge r x && h.edge r y && !h.edge x y && !h.edge y x then
          st.addApos (12 * R8Tree.get4 0 G2Lam4Tree (h.code4 r a b c))
        else st) ABVal.zero)) := by
    symm
    exact evalAB_foldl_shift m d _ lam43List_1 (fun st (r, a, b, c, x, y) => by
      dsimp only; split_ifs <;> simp [evalAB_addApos]) _
  
  obtain ⟨v0f, h0i, h0n, _, he0⟩ := evalAB_evalDel1 m d h hasymm 0 dw.w0 hw0 ABVal.zero
  obtain ⟨v1f, h1i, h1n, _, he1⟩ := evalAB_evalDel1 m d h hasymm 1 dw.w1 hw1 (evalDel1 h 0 dw.w0 ABVal.zero)
  obtain ⟨v2f, h2i, h2n, _, he2⟩ := evalAB_evalDel1 m d h hasymm 2 dw.w2 hw2 (evalDel1 h 1 dw.w1 (evalDel1 h 0 dw.w0 ABVal.zero))
  obtain ⟨v3f, h3i, h3n, _, he3⟩ := evalAB_evalDel1 m d h hasymm 3 dw.w3 hw3 (evalDel1 h 2 dw.w2 (evalDel1 h 1 dw.w1 (evalDel1 h 0 dw.w0 ABVal.zero)))
  obtain ⟨v4f, h4i, h4n, _, he4⟩ := evalAB_evalDel1 m d h hasymm 4 dw.w4 hw4 (evalDel1 h 3 dw.w3 (evalDel1 h 2 dw.w2 (evalDel1 h 1 dw.w1 (evalDel1 h 0 dw.w0 ABVal.zero))))
  obtain ⟨v5f, h5i, h5n, _, he5⟩ := evalAB_evalDel1 m d h hasymm 5 dw.w5 hw5 (evalDel1 h 4 dw.w4 (evalDel1 h 3 dw.w3 (evalDel1 h 2 dw.w2 (evalDel1 h 1 dw.w1 (evalDel1 h 0 dw.w0 ABVal.zero)))))
  have he0' : evalAB m d (evalDel1 h 0 dw.w0 ABVal.zero) = _ := he0
  have he1' : evalAB m d (evalDel1 h 1 dw.w1 (evalDel1 h 0 dw.w0 ABVal.zero)) = _ := he1
  have he2' : evalAB m d (evalDel1 h 2 dw.w2 (evalDel1 h 1 dw.w1 (evalDel1 h 0 dw.w0 ABVal.zero))) = _ := he2
  have he3' : evalAB m d (evalDel1 h 3 dw.w3 (evalDel1 h 2 dw.w2 (evalDel1 h 1 dw.w1 (evalDel1 h 0 dw.w0 ABVal.zero)))) = _ := he3
  have he4' : evalAB m d (evalDel1 h 4 dw.w4 (evalDel1 h 3 dw.w3 (evalDel1 h 2 dw.w2 (evalDel1 h 1 dw.w1 (evalDel1 h 0 dw.w0 ABVal.zero))))) = _ := he4
  have he5' : evalAB m d (evalDel1 h 5 dw.w5 (evalDel1 h 4 dw.w4 (evalDel1 h 3 dw.w3 (evalDel1 h 2 dw.w2 (evalDel1 h 1 dw.w1 (evalDel1 h 0 dw.w0 ABVal.zero)))))) = _ := he5
  rw [he5', he4', he3', he2', he1', he0', evalAB_zero, zero_add]
  let vAll : Fin 6 → Fin 5 → Fin 6 := ![v0f, v1f, v2f, v3f, v4f, v5f]
  have hvAll_inj : ∀ ex : Fin 6, Function.Injective (vAll ex) := fun ex => by
    fin_cases ex <;> assumption
  have hvAll_ne : ∀ ex : Fin 6, ∀ i : Fin 5, vAll ex i ≠ ex := fun ex => by
    fin_cases ex <;> assumption
  have hpart0 :
      (∑ π : Equiv.Perm (Fin 6),
        (evalAB m d (evalRaw5At (G6.ofRel (fun u v => h.toRel (π u) (π v))) 0 1 2 3 4) +
         rawF5Edge6 m d (fun u v => h.toRel (π u) (π v)) +
         rawChiT3Swapped m (fun u v => h.toRel (π u) (π v)))) =
      (∑ σ : Equiv.Perm (Fin 5),
        let π := extPerm6 0 v0f h0i h0n σ
        evalAB m d (evalRaw5At (G6.ofRel (fun u v => h.toRel (π u) (π v))) 0 1 2 3 4) +
        rawF5Edge6 m d (fun u v => h.toRel (π u) (π v)) + rawChiT3Swapped m (fun u v => h.toRel (π u) (π v))) +
      (∑ σ : Equiv.Perm (Fin 5),
        let π := extPerm6 1 v1f h1i h1n σ
        evalAB m d (evalRaw5At (G6.ofRel (fun u v => h.toRel (π u) (π v))) 0 1 2 3 4) +
        rawF5Edge6 m d (fun u v => h.toRel (π u) (π v)) + rawChiT3Swapped m (fun u v => h.toRel (π u) (π v))) +
      (∑ σ : Equiv.Perm (Fin 5),
        let π := extPerm6 2 v2f h2i h2n σ
        evalAB m d (evalRaw5At (G6.ofRel (fun u v => h.toRel (π u) (π v))) 0 1 2 3 4) +
        rawF5Edge6 m d (fun u v => h.toRel (π u) (π v)) + rawChiT3Swapped m (fun u v => h.toRel (π u) (π v))) +
      (∑ σ : Equiv.Perm (Fin 5),
        let π := extPerm6 3 v3f h3i h3n σ
        evalAB m d (evalRaw5At (G6.ofRel (fun u v => h.toRel (π u) (π v))) 0 1 2 3 4) +
        rawF5Edge6 m d (fun u v => h.toRel (π u) (π v)) + rawChiT3Swapped m (fun u v => h.toRel (π u) (π v))) +
      (∑ σ : Equiv.Perm (Fin 5),
        let π := extPerm6 4 v4f h4i h4n σ
        evalAB m d (evalRaw5At (G6.ofRel (fun u v => h.toRel (π u) (π v))) 0 1 2 3 4) +
        rawF5Edge6 m d (fun u v => h.toRel (π u) (π v)) + rawChiT3Swapped m (fun u v => h.toRel (π u) (π v))) +
      (∑ σ : Equiv.Perm (Fin 5),
        let π := extPerm6 5 v5f h5i h5n σ
        evalAB m d (evalRaw5At (G6.ofRel (fun u v => h.toRel (π u) (π v))) 0 1 2 3 4) +
        rawF5Edge6 m d (fun u v => h.toRel (π u) (π v)) + rawChiT3Swapped m (fun u v => h.toRel (π u) (π v))) := by
    rw [sum_perm6_by_del vAll hvAll_inj hvAll_ne]
    rw [Fin.sum_univ_six]
    rfl
  have hcert_split :
      certSym m d h.toRel =
      (∑ π : Equiv.Perm (Fin 6),
        (evalAB m d (evalRaw5At (G6.ofRel (fun u v => h.toRel (π u) (π v))) 0 1 2 3 4) +
         rawF5Edge6 m d (fun u v => h.toRel (π u) (π v)) +
         rawChiT3Swapped m (fun u v => h.toRel (π u) (π v)))) +
      (∑ π : Equiv.Perm (Fin 6), rawE33 m (fun u v => h.toRel (π u) (π v))) +
      (∑ π : Equiv.Perm (Fin 6), rawChiLam4 m (fun u v => h.toRel (π u) (π v))) +
      (∑ π : Equiv.Perm (Fin 6), (rawBetaNe44 m (fun u v => h.toRel (π u) (π v)) + rawChiBeta4 m (fun u v => h.toRel (π u) (π v)))) +
      (∑ π : Equiv.Perm (Fin 6), rawWSOS m d (fun u v => h.toRel (π u) (π v))) +
      (∑ π : Equiv.Perm (Fin 6), rawT4 m d (fun u v => h.toRel (π u) (π v))) := by
    unfold certSym certRaw rawF5AndG2Chi
    simp only [Finset.sum_add_distrib]
    have hsw := sum_rawChiT3_swap m h.toRel
    rw [← hsw]
    unfold rawChiLam4 rawChiBeta4 rawChiT3
    ring
  rw [hcert_split, hpart0,
      sym_rawE33_eq m d h hasymm hc3,
      sym_chiLam4_eq m d h hasymm hc3,
      sym_betaNe44_and_chiBeta4_eq m d h hasymm hc3,
      sym_rawWSOS_eq m d h hasymm hc3,
      sym_rawT4_eq m d h hasymm hc3,
      ← hlam_comb]
  ring

end MasterEvalBridge

end HknPort.CH96a
