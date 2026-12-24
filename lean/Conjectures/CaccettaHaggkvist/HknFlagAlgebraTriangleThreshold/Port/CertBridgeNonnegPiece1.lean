import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.CertBridgeNonnegF5
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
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

section Cond3Sound

variable {X : Type*}

private theorem relCode4_3_trits (E : X → X → Prop) [DecidableRel E] (a b c x : X) :
    relTrit E a x = relCode4_3 E a b c x % 3 ∧
    relTrit E b x = (relCode4_3 E a b c x / 3) % 3 ∧
    relTrit E c x = (relCode4_3 E a b c x / 9) % 3 := by
  unfold relCode4_3
  have h1 : relTrit E a x < 3 := pairTrit_lt_three _ _
  have h2 : relTrit E b x < 3 := pairTrit_lt_three _ _
  have h3 : relTrit E c x < 3 := pairTrit_lt_three _ _
  omega

private def tritVal (euv evu : Bool) : Nat := pairTrit euv evu

private theorem g6OfCode4_3_edge_decide :
    ∀ (t : Fin 6) (c : Fin 27) (u v : Fin 4),
      (g6OfCode4_3 t.val c.val).edge u.val v.val =
        if u.val < 3 ∧ v.val < 3 then (g6OfCode3 (sig3Code t.val)).edge u.val v.val
        else if u.val < 3 ∧ v.val = 3 then
          ((if u.val = 0 then c.val % 3 else if u.val = 1 then (c.val / 3) % 3 else (c.val / 9) % 3) == 1)
        else if u.val = 3 ∧ v.val < 3 then
          ((if v.val = 0 then c.val % 3 else if v.val = 1 then (c.val / 3) % 3 else (c.val / 9) % 3) == 2)
        else false := by
  decide

private theorem g6OfCode3_edge_decide :
    ∀ (c : Fin 27) (u v : Fin 3),
      (g6OfCode3 c.val).edge u.val v.val =
        if u.val = 0 ∧ v.val = 1 then (c.val % 3 == 1)
        else if u.val = 1 ∧ v.val = 0 then (c.val % 3 == 2)
        else if u.val = 0 ∧ v.val = 2 then ((c.val / 3) % 3 == 1)
        else if u.val = 2 ∧ v.val = 0 then ((c.val / 3) % 3 == 2)
        else if u.val = 1 ∧ v.val = 2 then ((c.val / 9) % 3 == 1)
        else if u.val = 2 ∧ v.val = 1 then ((c.val / 9) % 3 == 2)
        else false := by
  decide

private theorem g6OfCode4_3_edge (E : X → X → Prop) [DecidableRel E]
    (hE : ∀ u v, E u v → ¬ E v u)
    (t : Nat) (ht : t < 6) (a b c x : X) (hsig : relCode3 E a b c = sig3Code t) :
    ∀ u v : Fin 4, (g6OfCode4_3 t (relCode4_3 E a b c x)).edge u.val v.val =
      decide (E (![a, b, c, x] u) (![a, b, c, x] v)) := by
  have ⟨t01, t02, t12⟩ := relCode3_trits E a b c
  have ⟨t03, t13, t23⟩ := relCode4_3_trits E a b c x
  have htrit1 : ∀ p q : X, (relTrit E p q == 1) = decide (E p q) := by
    intro p q; unfold relTrit pairTrit
    by_cases hpq : E p q
    · simp [hpq]
    · by_cases hqp : E q p <;> simp [hpq, hqp]
  have htrit2 : ∀ p q : X, (relTrit E p q == 2) = decide (E q p) := by
    intro p q; unfold relTrit pairTrit
    by_cases hpq : E p q
    · have hqp := hE p q hpq; simp [hpq, hqp]
    · by_cases hqp : E q p <;> simp [hpq, hqp]
  have hself : ∀ p : X, decide (E p p) = false := fun p => by
    rw [decide_eq_false_iff_not]; exact fun hp => hE p p hp hp
  have hcx_lt : relCode4_3 E a b c x < 27 := by
    unfold relCode4_3 relTrit
    have := pairTrit_lt_three (decide (E a x)) (decide (E x a))
    have := pairTrit_lt_three (decide (E b x)) (decide (E x b))
    have := pairTrit_lt_three (decide (E c x)) (decide (E x c))
    omega
  have hsig_lt : sig3Code t < 27 := by
    have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  intro u v
  have h4 := g6OfCode4_3_edge_decide ⟨t, ht⟩ ⟨relCode4_3 E a b c x, hcx_lt⟩ u v
  rw [h4]
  have h3_eq : ∀ i j : Fin 3, (g6OfCode3 (sig3Code t)).edge i.val j.val = decide (E (![a, b, c] i) (![a, b, c] j)) := by
    intro i j
    rw [g6OfCode3_edge_decide ⟨sig3Code t, hsig_lt⟩ i j]
    fin_cases i <;> fin_cases j <;> dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    · exact (hself a).symm
    · rw [← hsig, ← t01]; exact htrit1 a b
    · rw [← hsig]; simp only [show ¬ ((0 : Nat) = 1 ∧ (2 : Nat) = 0) by decide, ↓reduceIte, ← t02]; exact htrit1 a c
    · rw [← hsig]; simp only [show ¬ ((1 : Nat) = 0 ∧ (0 : Nat) = 1) by decide, ↓reduceIte, ← t01]; exact htrit2 a b
    · exact (hself b).symm
    · rw [← hsig]; simp only [show ¬ ((1 : Nat) = 0 ∧ (2 : Nat) = 1) by decide,
        show ¬ ((1 : Nat) = 2 ∧ (2 : Nat) = 0) by decide, ↓reduceIte, ← t12]; exact htrit1 b c
    · rw [← hsig]; simp only [show ¬ ((2 : Nat) = 0 ∧ (0 : Nat) = 1) by decide,
        show ¬ ((2 : Nat) = 0 ∧ (0 : Nat) = 2) by decide, ↓reduceIte, ← t02]; exact htrit2 a c
    · rw [← hsig]; simp only [show ¬ ((2 : Nat) = 1 ∧ (1 : Nat) = 0) by decide,
        show ¬ ((2 : Nat) = 0 ∧ (1 : Nat) = 2) by decide,
        show ¬ ((2 : Nat) = 1 ∧ (1 : Nat) = 2) by decide, ↓reduceIte, ← t12]; exact htrit2 b c
    · exact (hself c).symm
  fin_cases u <;> fin_cases v
  · exact h3_eq 0 0
  · exact h3_eq 0 1
  · exact h3_eq 0 2
  · dsimp only; rw [← t03]; exact htrit1 a x
  · exact h3_eq 1 0
  · exact h3_eq 1 1
  · exact h3_eq 1 2
  · dsimp only; rw [← t13]; exact htrit1 b x
  · exact h3_eq 2 0
  · exact h3_eq 2 1
  · exact h3_eq 2 2
  · dsimp only; rw [← t23]; exact htrit1 c x
  · dsimp only; rw [← t03]; exact htrit2 a x
  · dsimp only; rw [← t13]; exact htrit2 b x
  · dsimp only; rw [← t23]; exact htrit2 c x
  · exact (hself x).symm

theorem isC3FreeSmall_of_no_tri (n : Nat) (g : G6)
    (hno : ∀ a b c, a < n → b < n → c < n → g.edge a b = true → g.edge b c = true → g.edge c a = false) :
    isC3FreeSmall n g = true := by
  unfold isC3FreeSmall
  have hA : ∀ k, k ≤ n → isC3FreeSmall.loopA n g k = true := by
    intro k hk
    induction k with
    | zero => rfl
    | succ a iha =>
      simp only [isC3FreeSmall.loopA, Bool.and_eq_true]
      refine ⟨?_, iha (by omega)⟩
      have hB : ∀ m, m ≤ n → isC3FreeSmall.loopA.loopB n g a m = true := by
        intro m hm
        induction m with
        | zero => rfl
        | succ b ihb =>
          simp only [isC3FreeSmall.loopA.loopB, Bool.and_eq_true]
          refine ⟨?_, ihb (by omega)⟩
          cases hab : g.edge a b
          · rfl
          · simp only [↓reduceIte]
            have hC : ∀ r, r ≤ n → isC3FreeSmall.loopA.loopB.loopC g a b r = true := by
              intro r hr
              induction r with
              | zero => rfl
              | succ c ihc =>
                simp only [isC3FreeSmall.loopA.loopB.loopC, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff]
                refine ⟨?_, ihc (by omega)⟩
                cases hbc : g.edge b c
                · exact Or.inl rfl
                · exact Or.inr (hno a b c (by omega) (by omega) (by omega) hab hbc)
            exact hC n (le_refl n)
      exact hB n (le_refl n)
  exact hA n (le_refl n)

private theorem isC3FreeSmall_of_c3free (E : X → X → Prop) [DecidableRel E]
    (hE : ∀ u v, E u v → ¬ E v u) (h3 : ∀ u v w, E u v → E v w → ¬ E w u)
    (t : Nat) (ht : t < 6) (a b c x : X) (hsig : relCode3 E a b c = sig3Code t) :
    isC3FreeSmall 4 (g6OfCode4_3 t (relCode4_3 E a b c x)) = true := by
  have hedges := g6OfCode4_3_edge E hE t ht a b c x hsig
  refine isC3FreeSmall_of_no_tri 4 _ fun i j k hi hj hk hij hjk => ?_
  have h1 := hedges ⟨i, hi⟩ ⟨j, hj⟩
  have h2 := hedges ⟨j, hj⟩ ⟨k, hk⟩
  have h3' := hedges ⟨k, hk⟩ ⟨i, hi⟩
  rw [h1, decide_eq_true_eq] at hij
  rw [h2, decide_eq_true_eq] at hjk
  rw [h3', decide_eq_false_iff_not]
  exact h3 _ _ _ hij hjk

private theorem disjointMask3_of_edge (E : X → X → Prop) [DecidableRel E]
    (h3 : ∀ u v w, E u v → E v w → ¬ E w u)
    (a b c x y : X) (hxy : E x y) :
    disjointMask3 (outMask3 (relCode4_3 E a b c x)) (inMask3 (relCode4_3 E a b c y)) = true := by
  have ⟨hx0, hx1, hx2⟩ := relCode4_3_trits E a b c x
  have ⟨hy0, hy1, hy2⟩ := relCode4_3_trits E a b c y
  have hno0 : ¬ (relCode4_3 E a b c x % 3 = 1 ∧ relCode4_3 E a b c y % 3 = 2) := by
    rintro ⟨h1, h2⟩; rw [← hx0] at h1; rw [← hy0] at h2
    exact h3 a x y (edge_of_relTrit_eq_1 E h1) hxy (edge_of_relTrit_eq_2 E h2)
  have hno1 : ¬ ((relCode4_3 E a b c x / 3) % 3 = 1 ∧ (relCode4_3 E a b c y / 3) % 3 = 2) := by
    rintro ⟨h1, h2⟩; rw [← hx1] at h1; rw [← hy1] at h2
    exact h3 b x y (edge_of_relTrit_eq_1 E h1) hxy (edge_of_relTrit_eq_2 E h2)
  have hno2 : ¬ ((relCode4_3 E a b c x / 9) % 3 = 1 ∧ (relCode4_3 E a b c y / 9) % 3 = 2) := by
    rintro ⟨h1, h2⟩; rw [← hx2] at h1; rw [← hy2] at h2
    exact h3 c x y (edge_of_relTrit_eq_1 E h1) hxy (edge_of_relTrit_eq_2 E h2)
  unfold disjointMask3 outMask3 inMask3
  by_cases a0 : relCode4_3 E a b c x % 3 == 1 <;>
  by_cases a1 : (relCode4_3 E a b c x / 3) % 3 == 1 <;>
  by_cases a2 : (relCode4_3 E a b c x / 9) % 3 == 1 <;>
  by_cases b0 : relCode4_3 E a b c y % 3 == 2 <;>
  by_cases b1 : (relCode4_3 E a b c y / 3) % 3 == 2 <;>
  by_cases b2 : (relCode4_3 E a b c y / 9) % 3 == 2 <;>
  simp_all

private theorem checkCond3Group_sound {t tm rm : Nat} {hw : List (Nat × Nat)}
    (h : checkCond3Group t tm rm hw = true) :
    (∀ p ∈ hw, bitNat tm p.1 = true) ∧
    (∀ cx cy, cx < 27 → cy < 27 → bitNat tm cx = true →
      isC3FreeSmall 4 (g6OfCode4_3 t cx) = true →
      isC3FreeSmall 4 (g6OfCode4_3 t cy) = true →
      disjointMask3 (outMask3 cx) (inMask3 cy) = true →
      bitNat tm cy = true ∨ bitNat rm cy = true) := by
  unfold checkCond3Group at h
  simp only [Bool.and_eq_true] at h
  refine ⟨fun p hp => List.all_eq_true.mp h.1 p hp, ?_⟩
  have hloopX : ∀ n, checkCond3Group.loopX t tm rm n = true →
      ∀ cx cy, cx < n → cy < 27 → bitNat tm cx = true →
        isC3FreeSmall 4 (g6OfCode4_3 t cx) = true →
        isC3FreeSmall 4 (g6OfCode4_3 t cy) = true →
        disjointMask3 (outMask3 cx) (inMask3 cy) = true →
        bitNat tm cy = true ∨ bitNat rm cy = true := by
    intro n
    induction n with
    | zero => intro _ cx _ hcx; omega
    | succ k ih =>
      intro hk cx cy hcx hcy htm hfx hfy hdisj
      simp only [checkCond3Group.loopX, Bool.and_eq_true] at hk
      by_cases heq : cx = k
      · subst heq
        have hy := hk.1
        simp only [htm, hfx, and_self, ↓reduceIte] at hy
        have hloopY : ∀ m, checkCond3Group.loopX.loopY t tm rm (outMask3 cx) m = true →
            ∀ cy', cy' < m → isC3FreeSmall 4 (g6OfCode4_3 t cy') = true →
              disjointMask3 (outMask3 cx) (inMask3 cy') = true →
              bitNat tm cy' = true ∨ bitNat rm cy' = true := by
          intro m
          induction m with
          | zero => intro _ cy' hcy'; omega
          | succ m' ihm =>
            intro hm' cy' hcy' hf' hd'
            simp only [checkCond3Group.loopX.loopY, Bool.and_eq_true] at hm'
            by_cases heq' : cy' = m'
            · subst heq'
              have h1 := hm'.1
              simp only [hf', hd', and_self, ↓reduceIte, Bool.or_eq_true] at h1
              exact h1
            · exact ihm hm'.2 cy' (by omega) hf' hd'
        exact hloopY 27 hy cy hcy hfy hdisj
      · exact ih hk.2 cx cy (by omega) hcy htm hfx hfy hdisj
  exact hloopX 27 h.2

end Cond3Sound

section Piece1Nonneg

open scoped BigOperators
open HknPort.CH96a.CertData

variable {X : Type*} [Fintype X]


 
def eIdx121 : Fin 6 ≃ (Fin 1 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 1) where
  toFun
    | 0 => Sum.inl (Sum.inl 0)
    | 1 => Sum.inl (Sum.inr 0)
    | 2 => Sum.inl (Sum.inr 1)
    | 3 => Sum.inr (Sum.inl 0)
    | 4 => Sum.inr (Sum.inl 1)
    | 5 => Sum.inr (Sum.inr 0)
  invFun
    | Sum.inl (Sum.inl 0) => 0
    | Sum.inl (Sum.inr 0) => 1
    | Sum.inl (Sum.inr 1) => 2
    | Sum.inr (Sum.inl 0) => 3
    | Sum.inr (Sum.inl 1) => 4
    | Sum.inr (Sum.inr 0) => 5
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with (i | i) | (i | i) <;> fin_cases i <;> rfl


 
def eSplit411 : (Fin 6 → X) ≃ ((Fin 4 → X) × X) × X where
  toFun φ := ((fun i => φ i.castSucc.castSucc, φ 5), φ 4)
  invFun p i := match i with
    | ⟨0, _⟩ => p.1.1 0 | ⟨1, _⟩ => p.1.1 1 | ⟨2, _⟩ => p.1.1 2 | ⟨3, _⟩ => p.1.1 3
    | ⟨4, _⟩ => p.2 | ⟨5, _⟩ => p.1.2
  left_inv φ := by funext i; fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨⟨θ, z⟩, y⟩
    apply Prod.ext
    · apply Prod.ext
      · funext i; fin_cases i <;> rfl
      · rfl
    · rfl

 
def eSplit321 : (Fin 6 → X) ≃ ((Fin 3 → X) × (X × X)) × X where
  toFun φ := ((fun i => φ i.castSucc.castSucc.castSucc, (φ 4, φ 5)), φ 3)
  invFun p i := match i with
    | ⟨0, _⟩ => p.1.1 0 | ⟨1, _⟩ => p.1.1 1 | ⟨2, _⟩ => p.1.1 2
    | ⟨3, _⟩ => p.2 | ⟨4, _⟩ => p.1.2.1 | ⟨5, _⟩ => p.1.2.2
  left_inv φ := by funext i; fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨⟨θ, a, b⟩, y⟩
    apply Prod.ext
    · apply Prod.ext
      · funext i; fin_cases i <;> rfl
      · rfl
    · rfl

 
def eSplit312 : (Fin 6 → X) ≃ ((Fin 3 → X) × X) × (X × X) where
  toFun φ := ((fun i => φ i.castSucc.castSucc.castSucc, φ 5), (φ 3, φ 4))
  invFun p i := match i with
    | ⟨0, _⟩ => p.1.1 0 | ⟨1, _⟩ => p.1.1 1 | ⟨2, _⟩ => p.1.1 2
    | ⟨3, _⟩ => p.2.1 | ⟨4, _⟩ => p.2.2 | ⟨5, _⟩ => p.1.2
  left_inv φ := by funext i; fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨⟨θ, z⟩, x, y⟩
    apply Prod.ext
    · apply Prod.ext
      · funext i; fin_cases i <;> rfl
      · rfl
    · rfl

private theorem evalAB_sink_step (m d : ℕ) (st : ABVal) (yi : Nat) (anyIn allOut : Bool) :
    evalAB m d
      (if yi == 0 then st
       else
         let st := if !anyIn && !allOut then st.addApos yi else st
         if !allOut then st.addBneg yi else st) =
    evalAB m d st + (yi : ℤ) * sinkWeight m d anyIn allOut := by
  unfold sinkWeight
  by_cases hy : yi = 0
  · subst hy; simp
  · have hbeq : (yi == 0) = false := beq_false_of_ne hy
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    cases anyIn <;> cases allOut <;> simp [evalAB_addApos, evalAB_addBneg] <;> ring

private theorem evalAB_cond3_fold (m d : ℕ) (t cx cy : Nat) (init : ABVal) :
    evalAB m d
      (List.foldl (fun (a : ABVal) (grp : Nat × Nat × List (Nat × Nat)) =>
        let (tm, rm, hw) := grp
        List.foldl (fun (a' : ABVal) (p : Nat × Nat) =>
          let (hx, yi) := p
          if hx == cx then
            let a' := if bitNat rm cy then a'.addApos yi else a'
            if !bitNat tm cy then a'.addBneg yi else a'
          else a') a hw) init (getCond3Groups t)) =
    evalAB m d init +
      ((getCond3Groups t).map (fun (tm, rm, hw) =>
        (hw.map (fun (hx, yi) =>
          if hx = cx then
            (yi : ℤ) * ((if bitNat rm cy = true then (m : ℤ) else 0) -
              (if bitNat tm cy = false then (d : ℤ) else 0))
          else 0)).sum)).sum := by
  refine evalAB_foldl m d _ _ (fun st grp => ?_) (getCond3Groups t) init
  rcases grp with ⟨tm, rm, hw⟩
  refine evalAB_foldl m d _ _ (fun a' p => ?_) hw st
  rcases p with ⟨hx, yi⟩
  by_cases h : hx = cx
  · subst h
    simp only [beq_self_eq_true, ↓reduceIte]
    cases bitNat rm cy <;> cases bitNat tm cy <;> simp [evalAB_addApos, evalAB_addBneg] <;> ring
  · have hbeq : (hx == cx) = false := beq_false_of_ne h
    simp [h, hbeq]

private theorem evalRaw5At_expand (m d : ℕ) (H : Fin 6 → Fin 6 → Bool) :
    let g := G6.ofRel H
    let c012 := g.code3 0 1 2
    let cx := g.code4_3 0 1 2 3
    let cy := g.code4_3 0 1 2 4
    let c0123 := g.code4 0 1 2 3
    let cb := g.code4_2 0 1 2 3
    evalAB m d (evalRaw5At g 0 1 2 3 4) =
    
    (m : ℤ) * (PSD.Qfn_f5_lam (R8Tree.get2 0 F3LamIdxTree c012) (R8Tree.get2 0 F3LamIdxTree (g.code3 0 3 4))).toInt +
    
    (if H 1 0 && H 2 0 && H 3 0 then
      ((R8Tree.get2 (0 : Nat) YInd4CodeTree (g.code3 1 2 3) : Nat) : ℤ) *
        sinkWeight m d (H 4 0 || H 4 1 || H 4 2 || H 4 3) (H 0 4 && H 1 4 && H 2 4 && H 3 4)
     else 0) +
    
    (if c012 = 12 then (yInd3_2 : ℤ) * sinkWeight m d (H 3 0 || H 3 1 || H 3 2) (H 0 3 && H 1 3 && H 2 3)
     else if c012 = 13 then (yInd3_5 : ℤ) * sinkWeight m d (H 3 0 || H 3 1 || H 3 2) (H 0 3 && H 1 3 && H 2 3)
     else 0) +
    
    (if c012 = 12 then ((R8Tree.get2 (0 : Nat) YInd3G_2Tree cx : Nat) : ℤ) * sinkWeight m d (H 4 0 || H 4 1 || H 4 2) (H 0 4 && H 1 4 && H 2 4)
     else if c012 = 13 then ((R8Tree.get2 (0 : Nat) YInd3G_5Tree cx : Nat) : ℤ) * sinkWeight m d (H 4 0 || H 4 1 || H 4 2) (H 0 4 && H 1 4 && H 2 4)
     else 0) +
    
    (if c012 = 12 then
      let (pi, mui) := R8Tree.get2 (0, 0) G2T3_2PMuTree cx
      (pi : ℤ) * (m : ℤ) + (mui : ℤ) * ((if !(H 4 0 || H 4 1 || H 4 2) && !(H 0 4 && H 1 4 && H 2 4) then (m : ℤ) else 0) - (d : ℤ))
     else if c012 = 13 then
      let (pi, mui) := R8Tree.get2 (0, 0) G2T3_5PMuTree cx
      (pi : ℤ) * (m : ℤ) + (mui : ℤ) * ((if !(H 4 0 || H 4 1 || H 4 2) && !(H 0 4 && H 1 4 && H 2 4) then (m : ℤ) else 0) - (d : ℤ))
     else 0) +
    
    (∑ t : Fin 6, if c012 = sig3Code t.val then
      ((getCond3Groups t.val).map (fun (tm, rm, hw) =>
        (hw.map (fun (hx, yi) =>
          if hx = cx then
            (yi : ℤ) * ((if bitNat rm cy = true then (m : ℤ) else 0) -
              (if bitNat tm cy = false then (d : ℤ) else 0))
          else 0)).sum)).sum
     else 0) +
    
    ((R8Tree.get4 (0 : Nat) YInd1Tree c0123 : Nat) : ℤ) * sinkWeight m d (H 4 0) (H 0 4) +
    
    (let (p1v, mu1) := R8Tree.get4 (0, 0) G2Lam4PMuTree c0123
     (p1v : ℤ) * (m : ℤ) + (mu1 : ℤ) * ((if !H 4 0 && !H 0 4 then (m : ℤ) else 0) - (d : ℤ))) +
    
    (if H 1 0 then ((R8Tree.get3 (0 : Nat) YInd2Tree cb : Nat) : ℤ) * sinkWeight m d (H 4 0 || H 4 1) (H 0 4 && H 1 4) else 0) +
    
    (if H 1 0 then
      let (p2v, mu2) := R8Tree.get3 (0, 0) G2Beta4PMuTree cb
      (p2v : ℤ) * (m : ℤ) + (mu2 : ℤ) * ((if !(H 4 0 || H 4 1) && !(H 0 4 && H 1 4) then (m : ℤ) else 0) - (d : ℤ))
     else 0) := by
  have he : ∀ u v : Fin 6, (G6.ofRel H).edge u.val v.val = H u v := fun u v => G6.toRel_ofRel H u v
  unfold evalRaw5At
  dsimp only
  simp only [
    show (G6.ofRel H).edge 0 4 = H 0 4 from he 0 4,
    show (G6.ofRel H).edge 1 0 = H 1 0 from he 1 0,
    show (G6.ofRel H).edge 1 4 = H 1 4 from he 1 4,
    show (G6.ofRel H).edge 2 0 = H 2 0 from he 2 0,
    show (G6.ofRel H).edge 2 4 = H 2 4 from he 2 4,
    show (G6.ofRel H).edge 3 0 = H 3 0 from he 3 0,
    show (G6.ofRel H).edge 3 4 = H 3 4 from he 3 4,
    show (G6.ofRel H).edge 4 0 = H 4 0 from he 4 0,
    show (G6.ofRel H).edge 4 1 = H 4 1 from he 4 1,
    show (G6.ofRel H).edge 4 2 = H 4 2 from he 4 2,
    show (G6.ofRel H).edge 4 3 = H 4 3 from he 4 3,
    show (G6.ofRel H).edge 0 3 = H 0 3 from he 0 3,
    show (G6.ofRel H).edge 1 3 = H 1 3 from he 1 3,
    show (G6.ofRel H).edge 2 3 = H 2 3 from he 2 3,
    show (G6.ofRel H).edge 3 1 = H 3 1 from he 3 1,
    show (G6.ofRel H).edge 3 2 = H 3 2 from he 3 2]
  
  have hpmu : ∀ (st : ABVal) (p mu : Nat) (cond : Bool),
      evalAB m d ((if cond then (st.addApos p).addApos mu else st.addApos p).addBneg mu) =
      evalAB m d st + ((p : ℤ) * (m : ℤ) + (mu : ℤ) * ((if cond then (m : ℤ) else 0) - (d : ℤ))) := by
    intro st p mu cond; cases cond <;> simp [evalAB_addApos, evalAB_addBneg] <;> ring
  
  have hstep5 : ∀ (st : ABVal),
      evalAB m d
        (if H 1 0 = true then
          let cb := (G6.ofRel H).code4_2 0 1 2 3
          let anyIn2 := H 4 0 || H 4 1
          let allOut2 := H 0 4 && H 1 4
          let y2 := R8Tree.get3 0 YInd2Tree cb
          let st := if y2 == 0 then st else
            let st := if !anyIn2 && !allOut2 then st.addApos y2 else st
            if !allOut2 then st.addBneg y2 else st
          let (p2v, mu2) := R8Tree.get3 (0, 0) G2Beta4PMuTree cb
          let st := st.addApos p2v
          let st := if !anyIn2 && !allOut2 then st.addApos mu2 else st
          st.addBneg mu2
        else st) =
      evalAB m d st +
      (if H 1 0 then ((R8Tree.get3 (0 : Nat) YInd2Tree ((G6.ofRel H).code4_2 0 1 2 3) : Nat) : ℤ) * sinkWeight m d (H 4 0 || H 4 1) (H 0 4 && H 1 4) else 0) +
      (if H 1 0 then
        let (p2v, mu2) := R8Tree.get3 (0, 0) G2Beta4PMuTree ((G6.ofRel H).code4_2 0 1 2 3)
        (p2v : ℤ) * (m : ℤ) + (mu2 : ℤ) * ((if !(H 4 0 || H 4 1) && !(H 0 4 && H 1 4) then (m : ℤ) else 0) - (d : ℤ))
       else 0) := by
    intro st; cases H 1 0
    · simp
    · simp only [↓reduceIte]
      rcases hpm : R8Tree.get3 (0, 0) G2Beta4PMuTree ((G6.ofRel H).code4_2 0 1 2 3) with ⟨p2v, mu2⟩
      dsimp only
      rw [hpmu, evalAB_sink_step]
  rw [hstep5]
  rcases hpm1 : R8Tree.get4 (0, 0) G2Lam4PMuTree ((G6.ofRel H).code4 0 1 2 3) with ⟨p1v, mu1⟩
  dsimp only
  rw [hpmu, evalAB_sink_step]
  
  have hstep2 : ∀ (st : ABVal),
      evalAB m d
        (if (H 1 0 && H 2 0 && H 3 0) = true then
          let yi := R8Tree.get2 0 YInd4CodeTree ((G6.ofRel H).code3 1 2 3)
          if yi == 0 then st else
            let st := if !(H 4 0 || H 4 1 || H 4 2 || H 4 3) && !(H 0 4 && H 1 4 && H 2 4 && H 3 4) then st.addApos yi else st
            if !(H 0 4 && H 1 4 && H 2 4 && H 3 4) then st.addBneg yi else st
        else st) =
      evalAB m d st +
        (if H 1 0 && H 2 0 && H 3 0 then
          ((R8Tree.get2 (0 : Nat) YInd4CodeTree ((G6.ofRel H).code3 1 2 3) : Nat) : ℤ) *
            sinkWeight m d (H 4 0 || H 4 1 || H 4 2 || H 4 3) (H 0 4 && H 1 4 && H 2 4 && H 3 4)
         else 0) := by
    intro st; cases H 1 0 && H 2 0 && H 3 0
    · simp
    · simp only [↓reduceIte]; exact evalAB_sink_step m d st _ _ _
  have hstep3 : ∀ (st : ABVal),
      let c012 := (G6.ofRel H).code3 0 1 2
      let cx := (G6.ofRel H).code4_3 0 1 2 3
      let cy := (G6.ofRel H).code4_3 0 1 2 4
      let tOpt : Option Nat :=
        if c012 == 0 then some 0 else if c012 == 9 then some 1 else if c012 == 12 then some 2
        else if c012 == 21 then some 3 else if c012 == 24 then some 4 else if c012 == 13 then some 5
        else none
      evalAB m d
        (match tOpt with
         | none => st
         | some t =>
           let st :=
             if t == 2 || t == 5 then
               let y3 := if t == 2 then yInd3_2 else yInd3_5
               let st :=
                 if y3 == 0 then st
                 else
                   let st := if !(H 3 0 || H 3 1 || H 3 2) && !(H 0 3 && H 1 3 && H 2 3) then st.addApos y3 else st
                   if !(H 0 3 && H 1 3 && H 2 3) then st.addBneg y3 else st
               let yg := R8Tree.get2 0 (if t == 2 then YInd3G_2Tree else YInd3G_5Tree) cx
               let st :=
                 if yg == 0 then st
                 else
                   let st := if !(H 4 0 || H 4 1 || H 4 2) && !(H 0 4 && H 1 4 && H 2 4) then st.addApos yg else st
                   if !(H 0 4 && H 1 4 && H 2 4) then st.addBneg yg else st
               let (pi, mui) := R8Tree.get2 (0, 0) (if t == 2 then G2T3_2PMuTree else G2T3_5PMuTree) cx
               let st := st.addApos pi
               let st := if !(H 4 0 || H 4 1 || H 4 2) && !(H 0 4 && H 1 4 && H 2 4) then st.addApos mui else st
               st.addBneg mui
             else st
           List.foldl (fun (a : ABVal) (grp : Nat × Nat × List (Nat × Nat)) =>
             let (tm, rm, hw) := grp
             List.foldl (fun (a' : ABVal) (p : Nat × Nat) =>
               let (hx, yi) := p
               if hx == cx then
                 let a' := if bitNat rm cy then a'.addApos yi else a'
                 if !bitNat tm cy then a'.addBneg yi else a'
               else a') a hw) st (getCond3Groups t)) =
      evalAB m d st +
      (if c012 = 12 then (yInd3_2 : ℤ) * sinkWeight m d (H 3 0 || H 3 1 || H 3 2) (H 0 3 && H 1 3 && H 2 3)
       else if c012 = 13 then (yInd3_5 : ℤ) * sinkWeight m d (H 3 0 || H 3 1 || H 3 2) (H 0 3 && H 1 3 && H 2 3)
       else 0) +
      (if c012 = 12 then ((R8Tree.get2 (0 : Nat) YInd3G_2Tree cx : Nat) : ℤ) * sinkWeight m d (H 4 0 || H 4 1 || H 4 2) (H 0 4 && H 1 4 && H 2 4)
       else if c012 = 13 then ((R8Tree.get2 (0 : Nat) YInd3G_5Tree cx : Nat) : ℤ) * sinkWeight m d (H 4 0 || H 4 1 || H 4 2) (H 0 4 && H 1 4 && H 2 4)
       else 0) +
      (if c012 = 12 then
        let (pi, mui) := R8Tree.get2 (0, 0) G2T3_2PMuTree cx
        (pi : ℤ) * (m : ℤ) + (mui : ℤ) * ((if !(H 4 0 || H 4 1 || H 4 2) && !(H 0 4 && H 1 4 && H 2 4) then (m : ℤ) else 0) - (d : ℤ))
       else if c012 = 13 then
        let (pi, mui) := R8Tree.get2 (0, 0) G2T3_5PMuTree cx
        (pi : ℤ) * (m : ℤ) + (mui : ℤ) * ((if !(H 4 0 || H 4 1 || H 4 2) && !(H 0 4 && H 1 4 && H 2 4) then (m : ℤ) else 0) - (d : ℤ))
       else 0) +
      (∑ t : Fin 6, if c012 = sig3Code t.val then
        ((getCond3Groups t.val).map (fun (tm, rm, hw) =>
          (hw.map (fun (hx, yi) =>
            if hx = cx then
              (yi : ℤ) * ((if bitNat rm cy = true then (m : ℤ) else 0) -
                (if bitNat tm cy = false then (d : ℤ) else 0))
            else 0)).sum)).sum
       else 0) := by
    intro st
    dsimp only
    generalize (G6.ofRel H).code3 0 1 2 = c012
    by_cases h0 : c012 = 0
    · subst h0
      simp only [beq_self_eq_true, ↓reduceIte, show (0 == 2 || 0 == 5) = false by rfl, Bool.false_eq_true,
        Fin.sum_univ_six, sig3Code]
      rw [evalAB_cond3_fold]; simp
    · by_cases h9 : c012 = 9
      · subst h9
        simp only [show (9 == 0) = false by rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
          show (1 == 2 || 1 == 5) = false by rfl, Fin.sum_univ_six, sig3Code]
        rw [evalAB_cond3_fold]; simp
      · by_cases h12 : c012 = 12
        · subst h12
          simp only [show (12 == 0) = false by rfl, show (12 == 9) = false by rfl,
            beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Bool.true_or]
          rw [evalAB_cond3_fold]
          rcases hpm : R8Tree.get2 (0, 0) G2T3_2PMuTree ((G6.ofRel H).code4_3 0 1 2 3) with ⟨pi, mui⟩
          dsimp only
          rw [hpmu, evalAB_sink_step, evalAB_sink_step]
          simp [Fin.sum_univ_six, sig3Code]
        · by_cases h21 : c012 = 21
          · subst h21
            simp only [show (21 == 0) = false by rfl, show (21 == 9) = false by rfl,
              show (21 == 12) = false by rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
              show (3 == 2 || 3 == 5) = false by rfl, Fin.sum_univ_six, sig3Code]
            rw [evalAB_cond3_fold]; simp
          · by_cases h24 : c012 = 24
            · subst h24
              simp only [show (24 == 0) = false by rfl, show (24 == 9) = false by rfl,
                show (24 == 12) = false by rfl, show (24 == 21) = false by rfl,
                beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
                show (4 == 2 || 4 == 5) = false by rfl, Fin.sum_univ_six, sig3Code]
              rw [evalAB_cond3_fold]; simp
            · by_cases h13 : c012 = 13
              · subst h13
                simp only [show (13 == 0) = false by rfl, show (13 == 9) = false by rfl,
                  show (13 == 12) = false by rfl, show (13 == 21) = false by rfl,
                  show (13 == 24) = false by rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
                  Bool.or_true, show (5 == 2) = false by rfl]
                rw [evalAB_cond3_fold]
                rcases hpm : R8Tree.get2 (0, 0) G2T3_5PMuTree ((G6.ofRel H).code4_3 0 1 2 3) with ⟨pi, mui⟩
                dsimp only
                rw [hpmu, evalAB_sink_step, evalAB_sink_step]
                simp [Fin.sum_univ_six, sig3Code]
              · have hb0 : (c012 == 0) = false := beq_false_of_ne h0
                have hb9 : (c012 == 9) = false := beq_false_of_ne h9
                have hb12 : (c012 == 12) = false := beq_false_of_ne h12
                have hb21 : (c012 == 21) = false := beq_false_of_ne h21
                have hb24 : (c012 == 24) = false := beq_false_of_ne h24
                have hb13 : (c012 == 13) = false := beq_false_of_ne h13
                simp only [hb0, hb9, hb12, hb21, hb24, hb13, Bool.false_eq_true, ↓reduceIte,
                  Fin.sum_univ_six, sig3Code]
                simp [h0, h9, h12, h21, h24, h13]
  let st1 : ABVal := ABVal.zero.addA (PSD.Qfn_f5_lam
    (R8Tree.get2 0 F3LamIdxTree ((G6.ofRel H).code3 0 1 2))
    (R8Tree.get2 0 F3LamIdxTree ((G6.ofRel H).code3 0 3 4)))
  let st2 : ABVal :=
    if (H 1 0 && H 2 0 && H 3 0) = true then
      let yi := R8Tree.get2 0 YInd4CodeTree ((G6.ofRel H).code3 1 2 3)
      if yi == 0 then st1 else
        let st := if !(H 4 0 || H 4 1 || H 4 2 || H 4 3) && !(H 0 4 && H 1 4 && H 2 4 && H 3 4) then st1.addApos yi else st1
        if !(H 0 4 && H 1 4 && H 2 4 && H 3 4) then st.addBneg yi else st
    else st1
  have h3_rhs := hstep3 st2
  have h2_rhs := hstep2 st1
  have h1_rhs : evalAB m d st1 = (m : ℤ) * (PSD.Qfn_f5_lam (R8Tree.get2 0 F3LamIdxTree ((G6.ofRel H).code3 0 1 2))
      (R8Tree.get2 0 F3LamIdxTree ((G6.ofRel H).code3 0 3 4))).toInt := by
    simp [st1, evalAB_addA, evalAB_zero]
  have h123 : evalAB m d _ = _ := h3_rhs.trans (by rw [h2_rhs, h1_rhs])
  refine (congrArg (fun z => (((z + _) + _) + _) + _) h123).trans (by ring)

set_option maxHeartbeats 400000 in
 
theorem sum_rawF5AndG2Chi_nonneg [DecidableEq X] (m d : ℕ) (hm : Fintype.card X = m)
    (E : X → X → Prop) [DecidableRel E]
    (hE : ∀ u v, E u v → ¬ E v u)
    (h3 : ∀ u v w, E u v → E v w → ¬ E w u)
    (hreg : ∀ x : X, (Finset.univ.filter (fun y => E x y)).card = d)
    (hext : ∀ Y : Finset X, Y.Nonempty → ∃ x ∈ Y, m * (Y.filter (fun y => E x y)).card ≤ d * Y.card) :
    0 ≤ ∑ φ : Fin 6 → X, rawF5AndG2Chi m d (pullback E φ) := by
  have hltLam : ∀ c, R8Tree.get2 0 F3LamIdxTree c < 14 := fun c =>
    Nat.blt_eq.mp (R8Tree.get2_ok (p := fun v => Nat.blt v 14) (by decide) f3LamIdx_lt c)
  have hrew : ∀ φ : Fin 6 → X, rawF5AndG2Chi m d (pullback E φ) =
      
      (m : ℤ) * (PSD.Qfn_f5_lam (R8Tree.get2 0 F3LamIdxTree (relCode3 E (φ 0) (φ 1) (φ 2)))
                                (R8Tree.get2 0 F3LamIdxTree (relCode3 E (φ 0) (φ 3) (φ 4)))).toInt +
      
      (if E (φ 1) (φ 0) ∧ E (φ 2) (φ 0) ∧ E (φ 3) (φ 0) then
        ((R8Tree.get2 (0 : Nat) YInd4CodeTree (relCode3 E (φ 1) (φ 2) (φ 3)) : Nat) : ℤ) *
          sinkWeight m d (decide (E (φ 4) (φ 0)) || decide (E (φ 4) (φ 1)) || decide (E (φ 4) (φ 2)) || decide (E (φ 4) (φ 3)))
            (decide (E (φ 0) (φ 4)) && decide (E (φ 1) (φ 4)) && decide (E (φ 2) (φ 4)) && decide (E (φ 3) (φ 4)))
       else 0) +
      
      (if relCode3 E (φ 0) (φ 1) (φ 2) = 12 then
        (yInd3_2 : ℤ) * sinkWeight m d (decide (E (φ 3) (φ 0)) || decide (E (φ 3) (φ 1)) || decide (E (φ 3) (φ 2)))
          (decide (E (φ 0) (φ 3)) && decide (E (φ 1) (φ 3)) && decide (E (φ 2) (φ 3)))
       else if relCode3 E (φ 0) (φ 1) (φ 2) = 13 then
        (yInd3_5 : ℤ) * sinkWeight m d (decide (E (φ 3) (φ 0)) || decide (E (φ 3) (φ 1)) || decide (E (φ 3) (φ 2)))
          (decide (E (φ 0) (φ 3)) && decide (E (φ 1) (φ 3)) && decide (E (φ 2) (φ 3)))
       else 0) +
      
      (if relCode3 E (φ 0) (φ 1) (φ 2) = 12 then
        ((R8Tree.get2 (0 : Nat) YInd3G_2Tree (relCode4_3 E (φ 0) (φ 1) (φ 2) (φ 3)) : Nat) : ℤ) *
          sinkWeight m d (decide (E (φ 4) (φ 0)) || decide (E (φ 4) (φ 1)) || decide (E (φ 4) (φ 2)))
            (decide (E (φ 0) (φ 4)) && decide (E (φ 1) (φ 4)) && decide (E (φ 2) (φ 4)))
       else if relCode3 E (φ 0) (φ 1) (φ 2) = 13 then
        ((R8Tree.get2 (0 : Nat) YInd3G_5Tree (relCode4_3 E (φ 0) (φ 1) (φ 2) (φ 3)) : Nat) : ℤ) *
          sinkWeight m d (decide (E (φ 4) (φ 0)) || decide (E (φ 4) (φ 1)) || decide (E (φ 4) (φ 2)))
            (decide (E (φ 0) (φ 4)) && decide (E (φ 1) (φ 4)) && decide (E (φ 2) (φ 4)))
       else 0) +
      
      (∑ t : Fin 6, if relCode3 E (φ 0) (φ 1) (φ 2) = sig3Code t.val then
        ((getCond3Groups t.val).map (fun (tm, rm, hw) =>
          (hw.map (fun (hx, yi) =>
            if hx = relCode4_3 E (φ 0) (φ 1) (φ 2) (φ 3) then
              (yi : ℤ) * ((if bitNat rm (relCode4_3 E (φ 0) (φ 1) (φ 2) (φ 4)) = true then (m : ℤ) else 0) -
                (if bitNat tm (relCode4_3 E (φ 0) (φ 1) (φ 2) (φ 4)) = false then (d : ℤ) else 0))
            else 0)).sum)).sum
       else 0) +
      
      ((R8Tree.get4 (0 : Nat) YInd1Tree (relCode4 E (φ 0) (φ 1) (φ 2) (φ 3)) : Nat) : ℤ) *
        sinkWeight m d (decide (E (φ 4) (φ 0))) (decide (E (φ 0) (φ 4))) +
      
      (if E (φ 1) (φ 0) then
        ((R8Tree.get3 (0 : Nat) YInd2Tree (relCode4_2 E (φ 0) (φ 1) (φ 2) (φ 3)) : Nat) : ℤ) *
          sinkWeight m d (decide (E (φ 4) (φ 0)) || decide (E (φ 4) (φ 1)))
            (decide (E (φ 0) (φ 4)) && decide (E (φ 1) (φ 4)))
       else 0) +
      
      (let c := relCode4 E (φ 0) (φ 1) (φ 2) (φ 3)
       let (p1v, mu1) := R8Tree.get4 (0, 0) G2Lam4PMuTree c
       let w1 := R8Tree.get4 0 G2Lam4Tree c
       (p1v : ℤ) * (m : ℤ) +
       (if isF0 E ![φ 0] (φ 4) ∧ isF0 E ![φ 0] (φ 5) ∧ ¬ E (φ 4) (φ 5) ∧ ¬ E (φ 5) (φ 4) then (w1 : ℤ) * (m : ℤ) else 0) +
       (mu1 : ℤ) * ((if isS2 E ![φ 0] (φ 4) then (m : ℤ) else 0) - (d : ℤ))) +
      
      (if E (φ 1) (φ 0) then
        let cb := relCode4_2 E (φ 0) (φ 1) (φ 2) (φ 3)
        let (p2v, mu2) := R8Tree.get3 (0, 0) G2Beta4PMuTree cb
        let w2 := R8Tree.get3 0 G2Beta4Tree (R8Tree.get3 0 F4BetaIdxTree cb)
        (p2v : ℤ) * (m : ℤ) +
        (if isF0 E ![φ 0, φ 1] (φ 4) ∧ isF0 E ![φ 0, φ 1] (φ 5) ∧ ¬ E (φ 4) (φ 5) ∧ ¬ E (φ 5) (φ 4) then (w2 : ℤ) * (m : ℤ) else 0) +
        (mu2 : ℤ) * ((if isS2 E ![φ 0, φ 1] (φ 4) then (m : ℤ) else 0) - (d : ℤ))
       else 0) +
      
      (if relCode3 E (φ 0) (φ 1) (φ 2) = 12 then
        let cx := relCode4_3 E (φ 0) (φ 1) (φ 2) (φ 3)
        let (pi, mui) := R8Tree.get2 (0, 0) G2T3_2PMuTree cx
        let wi := R8Tree.get2 0 G2T3_2Tree (R8Tree.get2 0 T3FlagIdxTree_2 cx)
        (pi : ℤ) * (m : ℤ) +
        (if isF0 E ![φ 0, φ 1, φ 2] (φ 4) ∧ isF0 E ![φ 0, φ 1, φ 2] (φ 5) ∧ ¬ E (φ 4) (φ 5) ∧ ¬ E (φ 5) (φ 4) then (wi : ℤ) * (m : ℤ) else 0) +
        (mui : ℤ) * ((if isS2 E ![φ 0, φ 1, φ 2] (φ 4) then (m : ℤ) else 0) - (d : ℤ))
       else 0) +
      
      (if relCode3 E (φ 0) (φ 1) (φ 2) = 13 then
        let cx := relCode4_3 E (φ 0) (φ 1) (φ 2) (φ 3)
        let (pi, mui) := R8Tree.get2 (0, 0) G2T3_5PMuTree cx
        let wi := R8Tree.get2 0 G2T3_5Tree (R8Tree.get2 0 T3FlagIdxTree_5 cx)
        (pi : ℤ) * (m : ℤ) +
        (if isF0 E ![φ 0, φ 1, φ 2] (φ 4) ∧ isF0 E ![φ 0, φ 1, φ 2] (φ 5) ∧ ¬ E (φ 4) (φ 5) ∧ ¬ E (φ 5) (φ 4) then (wi : ℤ) * (m : ℤ) else 0) +
        (mui : ℤ) * ((if isS2 E ![φ 0, φ 1, φ 2] (φ 4) then (m : ℤ) else 0) - (d : ℤ))
       else 0) := by
    intro φ
    unfold rawF5AndG2Chi
    dsimp only
    rw [evalRaw5At_expand]
    have hc012 : (G6.ofRel (pullback E φ)).code3 0 1 2 = relCode3 E (φ 0) (φ 1) (φ 2) := ofRel_pullback_code3 E φ 0 1 2
    have hc034 : (G6.ofRel (pullback E φ)).code3 0 3 4 = relCode3 E (φ 0) (φ 3) (φ 4) := ofRel_pullback_code3 E φ 0 3 4
    have hc123 : (G6.ofRel (pullback E φ)).code3 1 2 3 = relCode3 E (φ 1) (φ 2) (φ 3) := ofRel_pullback_code3 E φ 1 2 3
    have hcx : (G6.ofRel (pullback E φ)).code4_3 0 1 2 3 = relCode4_3 E (φ 0) (φ 1) (φ 2) (φ 3) := ofRel_pullback_code4_3 E φ 0 1 2 3
    have hcy : (G6.ofRel (pullback E φ)).code4_3 0 1 2 4 = relCode4_3 E (φ 0) (φ 1) (φ 2) (φ 4) := ofRel_pullback_code4_3 E φ 0 1 2 4
    have hc4 : (G6.ofRel (pullback E φ)).code4 0 1 2 3 = relCode4 E (φ 0) (φ 1) (φ 2) (φ 3) := ofRel_pullback_code4 E φ 0 1 2 3
    have hcb : (G6.ofRel (pullback E φ)).code4_2 0 1 2 3 = relCode4_2 E (φ 0) (φ 1) (φ 2) (φ 3) := ofRel_pullback_code4_2 E φ 0 1 2 3
    rw [hc012, hc034, hc123, hcx, hcy, hc4, hcb]; unfold pullback
    
    have hf0_1 : ∀ y, isF0 E ![φ 0] y ↔ E (φ 0) y := fun y =>
      ⟨fun h => h 0, fun h r => by fin_cases r; exact h⟩
    have hs2_1 : ∀ y, isS2 E ![φ 0] y ↔ (¬ E y (φ 0) ∧ ¬ E (φ 0) y) := fun y => by
      unfold isS2; have h' := hf0_1 y; unfold isF0 at h'; rw [h']; exact ⟨fun ⟨h1, h2⟩ => ⟨h1 0, h2⟩, fun ⟨h1, h2⟩ => ⟨fun r => by fin_cases r; exact h1, h2⟩⟩
    have hf0_2 : ∀ y, isF0 E ![φ 0, φ 1] y ↔ (E (φ 0) y ∧ E (φ 1) y) := fun y =>
      ⟨fun h => ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ r => by fin_cases r <;> assumption⟩
    have hs2_2 : ∀ y, isS2 E ![φ 0, φ 1] y ↔ ((¬ E y (φ 0) ∧ ¬ E y (φ 1)) ∧ ¬ (E (φ 0) y ∧ E (φ 1) y)) := fun y => by
      unfold isS2; have h' := hf0_2 y; unfold isF0 at h'; rw [h']
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1 0, h1 1⟩, h2⟩, fun ⟨⟨h0, h1⟩, h2⟩ => ⟨fun r => by fin_cases r <;> assumption, h2⟩⟩
    have hf0_3 : ∀ y, isF0 E ![φ 0, φ 1, φ 2] y ↔ (E (φ 0) y ∧ E (φ 1) y ∧ E (φ 2) y) := fun y =>
      ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ r => by fin_cases r <;> assumption⟩
    have hs2_3 : ∀ y, isS2 E ![φ 0, φ 1, φ 2] y ↔
        ((¬ E y (φ 0) ∧ ¬ E y (φ 1) ∧ ¬ E y (φ 2)) ∧ ¬ (E (φ 0) y ∧ E (φ 1) y ∧ E (φ 2) y)) := fun y => by
      unfold isS2; have h' := hf0_3 y; unfold isF0 at h'; rw [h']
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1 0, h1 1, h1 2⟩, h2⟩, fun ⟨⟨h0, h1, h2⟩, h3'⟩ => ⟨fun r => by fin_cases r <;> assumption, h3'⟩⟩
    
    have hb_ind4 : ((decide (E (φ 1) (φ 0)) && decide (E (φ 2) (φ 0)) && decide (E (φ 3) (φ 0))) = true) ↔
        (E (φ 1) (φ 0) ∧ E (φ 2) (φ 0) ∧ E (φ 3) (φ 0)) := by simp [Bool.and_eq_true, and_assoc]
    have hb_lam_chi : ((decide (E (φ 0) (φ 4)) && decide (E (φ 0) (φ 5)) && !decide (E (φ 4) (φ 5)) && !decide (E (φ 5) (φ 4))) = true) ↔
        (isF0 E ![φ 0] (φ 4) ∧ isF0 E ![φ 0] (φ 5) ∧ ¬ E (φ 4) (φ 5) ∧ ¬ E (φ 5) (φ 4)) := by
      rw [hf0_1, hf0_1]; simp [Bool.and_eq_true, and_assoc]
    have hb_lam_s2 : ((!decide (E (φ 4) (φ 0)) && !decide (E (φ 0) (φ 4))) = true) ↔ isS2 E ![φ 0] (φ 4) := by
      rw [hs2_1]; simp [Bool.and_eq_true]
    have hb_beta_chi : ((decide (E (φ 1) (φ 0)) && decide (E (φ 0) (φ 4)) && decide (E (φ 0) (φ 5)) &&
        decide (E (φ 1) (φ 4)) && decide (E (φ 1) (φ 5)) && !decide (E (φ 4) (φ 5)) && !decide (E (φ 5) (φ 4))) = true) ↔
        (E (φ 1) (φ 0) ∧ isF0 E ![φ 0, φ 1] (φ 4) ∧ isF0 E ![φ 0, φ 1] (φ 5) ∧ ¬ E (φ 4) (φ 5) ∧ ¬ E (φ 5) (φ 4)) := by
      rw [hf0_2, hf0_2]; simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
      exact ⟨fun ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩ => ⟨a, ⟨b, d⟩, ⟨c, e⟩, f, g⟩,
             fun ⟨a, ⟨b, d⟩, ⟨c, e⟩, f, g⟩ => ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩⟩
    have hb_beta_s2 : ((!(decide (E (φ 4) (φ 0)) || decide (E (φ 4) (φ 1))) && !(decide (E (φ 0) (φ 4)) && decide (E (φ 1) (φ 4)))) = true) ↔
        isS2 E ![φ 0, φ 1] (φ 4) := by
      rw [hs2_2]
      by_cases a0 : E (φ 4) (φ 0) <;> by_cases a1 : E (φ 4) (φ 1) <;>
      by_cases b0 : E (φ 0) (φ 4) <;> by_cases b1 : E (φ 1) (φ 4) <;> simp [a0, a1, b0, b1]
    have hb_t3_s2 : ((!(decide (E (φ 4) (φ 0)) || decide (E (φ 4) (φ 1)) || decide (E (φ 4) (φ 2))) &&
        !(decide (E (φ 0) (φ 4)) && decide (E (φ 1) (φ 4)) && decide (E (φ 2) (φ 4)))) = true) ↔
        isS2 E ![φ 0, φ 1, φ 2] (φ 4) := by
      rw [hs2_3]
      by_cases a0 : E (φ 4) (φ 0) <;> by_cases a1 : E (φ 4) (φ 1) <;> by_cases a2 : E (φ 4) (φ 2) <;>
      by_cases b0 : E (φ 0) (φ 4) <;> by_cases b1 : E (φ 1) (φ 4) <;> by_cases b2 : E (φ 2) (φ 4) <;>
      simp [a0, a1, a2, b0, b1, b2]
    have hb_t3_chi : ((decide (E (φ 0) (φ 4)) && decide (E (φ 1) (φ 4)) && decide (E (φ 2) (φ 4)) &&
        decide (E (φ 0) (φ 5)) && decide (E (φ 1) (φ 5)) && decide (E (φ 2) (φ 5)) &&
        !decide (E (φ 4) (φ 5)) && !decide (E (φ 5) (φ 4))) = true) ↔
        (isF0 E ![φ 0, φ 1, φ 2] (φ 4) ∧ isF0 E ![φ 0, φ 1, φ 2] (φ 5) ∧ ¬ E (φ 4) (φ 5) ∧ ¬ E (φ 5) (φ 4)) := by
      rw [hf0_3, hf0_3]; simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
      exact ⟨fun ⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, h⟩ => ⟨⟨a, b, c⟩, ⟨d, e, f⟩, g, h⟩,
             fun ⟨⟨a, b, c⟩, ⟨d, e, f⟩, g, h⟩ => ⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, h⟩⟩
    
    generalize (PSD.Qfn_f5_lam (R8Tree.get2 0 F3LamIdxTree (relCode3 E (φ 0) (φ 1) (φ 2)))
      (R8Tree.get2 0 F3LamIdxTree (relCode3 E (φ 0) (φ 3) (φ 4)))).toInt = vQ
    generalize (R8Tree.get2 (0 : Nat) YInd4CodeTree (relCode3 E (φ 1) (φ 2) (φ 3)) : Nat) = vI4
    generalize (R8Tree.get2 (0 : Nat) YInd3G_2Tree (relCode4_3 E (φ 0) (φ 1) (φ 2) (φ 3)) : Nat) = vI32
    generalize (R8Tree.get2 (0 : Nat) YInd3G_5Tree (relCode4_3 E (φ 0) (φ 1) (φ 2) (φ 3)) : Nat) = vI35
    generalize R8Tree.get2 (0, 0) G2T3_2PMuTree (relCode4_3 E (φ 0) (φ 1) (φ 2) (φ 3)) = vPM32
    generalize R8Tree.get2 (0, 0) G2T3_5PMuTree (relCode4_3 E (φ 0) (φ 1) (φ 2) (φ 3)) = vPM35
    generalize R8Tree.get2 0 G2T3_2Tree (R8Tree.get2 0 T3FlagIdxTree_2 (relCode4_3 E (φ 0) (φ 1) (φ 2) (φ 3))) = vW32
    generalize R8Tree.get2 0 G2T3_5Tree (R8Tree.get2 0 T3FlagIdxTree_5 (relCode4_3 E (φ 0) (φ 1) (φ 2) (φ 3))) = vW35
    generalize (R8Tree.get4 (0 : Nat) YInd1Tree (relCode4 E (φ 0) (φ 1) (φ 2) (φ 3)) : Nat) = vI1
    generalize R8Tree.get4 (0, 0) G2Lam4PMuTree (relCode4 E (φ 0) (φ 1) (φ 2) (φ 3)) = vPM1
    generalize (R8Tree.get4 (0 : Nat) G2Lam4Tree (relCode4 E (φ 0) (φ 1) (φ 2) (φ 3)) : Nat) = vW1
    generalize (R8Tree.get3 (0 : Nat) YInd2Tree (relCode4_2 E (φ 0) (φ 1) (φ 2) (φ 3)) : Nat) = vI2
    generalize R8Tree.get3 (0, 0) G2Beta4PMuTree (relCode4_2 E (φ 0) (φ 1) (φ 2) (φ 3)) = vPM2
    generalize (R8Tree.get3 (0 : Nat) G2Beta4Tree (R8Tree.get3 0 F4BetaIdxTree (relCode4_2 E (φ 0) (φ 1) (φ 2) (φ 3))) : Nat) = vW2
    generalize (∑ t : Fin 6, if relCode3 E (φ 0) (φ 1) (φ 2) = sig3Code t.val then
        ((getCond3Groups t.val).map (fun (tm, rm, hw) =>
          (hw.map (fun (hx, yi) =>
            if hx = relCode4_3 E (φ 0) (φ 1) (φ 2) (φ 3) then
              (yi : ℤ) * ((if bitNat rm (relCode4_3 E (φ 0) (φ 1) (φ 2) (φ 4)) = true then (m : ℤ) else 0) -
                (if bitNat tm (relCode4_3 E (φ 0) (φ 1) (φ 2) (φ 4)) = false then (d : ℤ) else 0))
            else (0 : ℤ))).sum)).sum
       else (0 : ℤ)) = vCond3
    rcases vPM1 with ⟨p1v, mu1⟩
    rcases vPM2 with ⟨p2v, mu2⟩
    rcases vPM32 with ⟨p32, mu32⟩
    rcases vPM35 with ⟨p35, mu35⟩
    dsimp only
    have hif_eq : ∀ {P Q : Prop} [Decidable P] [Decidable Q] (a b : ℤ), (P ↔ Q) → (if P then a else b) = (if Q then a else b) := by
      intro P Q _ _ a b h; exact if_congr h rfl rfl
    rw [hif_eq _ _ hb_ind4, hif_eq _ _ hb_lam_chi, hif_eq _ _ hb_lam_s2, hif_eq _ _ hb_beta_chi,
      hif_eq _ _ hb_beta_s2, hif_eq _ _ hb_t3_s2]
    have h10_iff : (decide (E (φ 1) (φ 0)) = true) ↔ E (φ 1) (φ 0) := decide_eq_true_iff
    rw [hif_eq _ _ h10_iff, hif_eq _ _ h10_iff]
    by_cases h10 : E (φ 1) (φ 0) <;> by_cases h12 : relCode3 E (φ 0) (φ 1) (φ 2) = 12 <;>
    by_cases h13 : relCode3 E (φ 0) (φ 1) (φ 2) = 13 <;>
    try omega
    all_goals
      simp only [h10, h12, h13, show ¬ ((12 : Nat) = 13) by decide, show ¬ ((13 : Nat) = 12) by decide, show (13 == 12) = false by rfl, Bool.false_eq_true,
        ↓reduceIte, true_and, false_and, beq_self_eq_true, Bool.true_or, Bool.or_true, Bool.true_and]
      try (have hb12 : (relCode3 E (φ 0) (φ 1) (φ 2) == 12) = false := beq_false_of_ne h12; simp only [hb12, Bool.false_or, Bool.false_eq_true, ↓reduceIte])
      try (have hb13 : (relCode3 E (φ 0) (φ 1) (φ 2) == 13) = false := beq_false_of_ne h13; simp only [hb13, Bool.false_and, Bool.false_eq_true, ↓reduceIte])
      try (rw [hif_eq _ _ hb_t3_chi])
      simp only [mul_comm (m : ℤ) (vW1 : ℤ), mul_comm (m : ℤ) (vW2 : ℤ), mul_comm (m : ℤ) (vW32 : ℤ), mul_comm (m : ℤ) (vW35 : ℤ)]
      ring
  simp_rw [hrew, Finset.sum_add_distrib]
  clear hrew
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · 
    have hq :
        (∑ φ : Fin 6 → X,
          (m : ℤ) * (PSD.Qfn_f5_lam (R8Tree.get2 0 F3LamIdxTree (relCode3 E (φ 0) (φ 1) (φ 2)))
                                    (R8Tree.get2 0 F3LamIdxTree (relCode3 E (φ 0) (φ 3) (φ 4)))).toInt) =
        ∑ φ : Fin 6 → X,
          let θ : Fin 1 → X := fun i => φ (eIdx121.symm (Sum.inl (Sum.inl i)))
          let u1 : Fin 2 → X := fun i => φ (eIdx121.symm (Sum.inl (Sum.inr i)))
          let u2 : Fin 2 → X := fun i => φ (eIdx121.symm (Sum.inr (Sum.inl i)))
          (m : ℤ) * ∑ k : Fin 3,
            (PSD.Vfn_f5_lam (R8Tree.get2 0 F3LamIdxTree (relCode3 E (θ 0) (u1 0) (u1 1))) k.val).toInt *
            (PSD.Vfn_f5_lam (R8Tree.get2 0 F3LamIdxTree (relCode3 E (θ 0) (u2 0) (u2 1))) k.val).toInt := by
      refine Finset.sum_congr rfl fun φ _ => ?_
      dsimp only [eIdx121]; congr 1; exact PSD.Q_eq_VVT_f5_lam ⟨_, hltLam _⟩ ⟨_, hltLam _⟩
    rw [hq]
    exact sum_wsos_nonneg eIdx121 (fun _ => (m : ℤ)) (fun _ => Nat.cast_nonneg m)
      (fun θ u => ⟨R8Tree.get2 0 F3LamIdxTree (relCode3 E (θ 0) (u 0) (u 1)), hltLam _⟩)
      (fun i k => (PSD.Vfn_f5_lam i.val k.val).toInt)
  · 
    refine le_of_le_of_eq ?_ (Fintype.sum_equiv eSplit411 _ (fun p : ((Fin 4 → X) × X) × X =>
      if E (p.1.1 1) (p.1.1 0) ∧ E (p.1.1 2) (p.1.1 0) ∧ E (p.1.1 3) (p.1.1 0) then
        ((R8Tree.get2 (0 : Nat) YInd4CodeTree (relCode3 E (p.1.1 1) (p.1.1 2) (p.1.1 3)) : Nat) : ℤ) *
          sinkWeight m d (decide (E p.2 (p.1.1 0)) || decide (E p.2 (p.1.1 1)) || decide (E p.2 (p.1.1 2)) || decide (E p.2 (p.1.1 3)))
            (decide (E (p.1.1 0) p.2) && decide (E (p.1.1 1) p.2) && decide (E (p.1.1 2) p.2) && decide (E (p.1.1 3) p.2))
      else 0) (fun _ => rfl)).symm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_nonneg fun ⟨θ, _⟩ _ => ?_
    dsimp only
    by_cases hs : E (θ 1) (θ 0) ∧ E (θ 2) (θ 0) ∧ E (θ 3) (θ 0)
    · simp only [hs, and_self, ↓reduceIte]
      rw [← Finset.mul_sum]
      refine mul_nonneg (Nat.cast_nonneg _) ?_
      simp_rw [sinkWeight_eq_4]
      refine sink_sum_nonneg m d hm E hE h3 hreg hext ![θ 0, θ 1, θ 2, θ 3] ?_
      intro r hr; fin_cases r
      · exact absurd rfl hr
      · exact hs.1
      · exact hs.2.1
      · exact hs.2.2
    · simp [hs]
  · 
    refine le_of_le_of_eq ?_ (Fintype.sum_equiv eSplit321 _ (fun p : ((Fin 3 → X) × (X × X)) × X =>
      if relCode3 E (p.1.1 0) (p.1.1 1) (p.1.1 2) = 12 then
        (yInd3_2 : ℤ) * sinkWeight m d (decide (E p.2 (p.1.1 0)) || decide (E p.2 (p.1.1 1)) || decide (E p.2 (p.1.1 2)))
          (decide (E (p.1.1 0) p.2) && decide (E (p.1.1 1) p.2) && decide (E (p.1.1 2) p.2))
      else if relCode3 E (p.1.1 0) (p.1.1 1) (p.1.1 2) = 13 then
        (yInd3_5 : ℤ) * sinkWeight m d (decide (E p.2 (p.1.1 0)) || decide (E p.2 (p.1.1 1)) || decide (E p.2 (p.1.1 2)))
          (decide (E (p.1.1 0) p.2) && decide (E (p.1.1 1) p.2) && decide (E (p.1.1 2) p.2))
      else 0) (fun _ => rfl)).symm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_nonneg fun ⟨θ, _⟩ _ => ?_
    dsimp only
    by_cases h12 : relCode3 E (θ 0) (θ 1) (θ 2) = 12
    · simp only [h12, ↓reduceIte]; rw [← Finset.mul_sum]; refine mul_nonneg (Nat.cast_nonneg _) ?_
      simp_rw [sinkWeight_eq_3]
      have ⟨h02, h12'⟩ := sink_of_relCode3_12 E h12
      exact sink_sum_nonneg_at m d hm E hE h3 hreg hext ![θ 0, θ 1, θ 2] 2 (fun r hr => by fin_cases r <;> first | exact h02 | exact h12' | exact absurd rfl hr)
    · by_cases h13 : relCode3 E (θ 0) (θ 1) (θ 2) = 13
      · simp only [h13, show ¬ ((13 : Nat) = 12) by decide, ↓reduceIte]; rw [← Finset.mul_sum]; refine mul_nonneg (Nat.cast_nonneg _) ?_
        simp_rw [sinkWeight_eq_3]
        have ⟨h02, h12'⟩ := sink_of_relCode3_13 E h13
        exact sink_sum_nonneg_at m d hm E hE h3 hreg hext ![θ 0, θ 1, θ 2] 2 (fun r hr => by fin_cases r <;> first | exact h02 | exact h12' | exact absurd rfl hr)
      · simp [h12, h13]
  · 
    refine le_of_le_of_eq ?_ (Fintype.sum_equiv eSplit411 _ (fun p : ((Fin 4 → X) × X) × X =>
      if relCode3 E (p.1.1 0) (p.1.1 1) (p.1.1 2) = 12 then
        ((R8Tree.get2 (0 : Nat) YInd3G_2Tree (relCode4_3 E (p.1.1 0) (p.1.1 1) (p.1.1 2) (p.1.1 3)) : Nat) : ℤ) *
          sinkWeight m d (decide (E p.2 (p.1.1 0)) || decide (E p.2 (p.1.1 1)) || decide (E p.2 (p.1.1 2)))
            (decide (E (p.1.1 0) p.2) && decide (E (p.1.1 1) p.2) && decide (E (p.1.1 2) p.2))
      else if relCode3 E (p.1.1 0) (p.1.1 1) (p.1.1 2) = 13 then
        ((R8Tree.get2 (0 : Nat) YInd3G_5Tree (relCode4_3 E (p.1.1 0) (p.1.1 1) (p.1.1 2) (p.1.1 3)) : Nat) : ℤ) *
          sinkWeight m d (decide (E p.2 (p.1.1 0)) || decide (E p.2 (p.1.1 1)) || decide (E p.2 (p.1.1 2)))
            (decide (E (p.1.1 0) p.2) && decide (E (p.1.1 1) p.2) && decide (E (p.1.1 2) p.2))
      else 0) (fun _ => rfl)).symm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_nonneg fun ⟨θ, _⟩ _ => ?_
    dsimp only
    by_cases h12 : relCode3 E (θ 0) (θ 1) (θ 2) = 12
    · simp only [h12, ↓reduceIte]; rw [← Finset.mul_sum]; refine mul_nonneg (Nat.cast_nonneg _) ?_
      simp_rw [sinkWeight_eq_3]
      have ⟨h02, h12'⟩ := sink_of_relCode3_12 E h12
      exact sink_sum_nonneg_at m d hm E hE h3 hreg hext ![θ 0, θ 1, θ 2] 2 (fun r hr => by fin_cases r <;> first | exact h02 | exact h12' | exact absurd rfl hr)
    · by_cases h13 : relCode3 E (θ 0) (θ 1) (θ 2) = 13
      · simp only [h13, show ¬ ((13 : Nat) = 12) by decide, ↓reduceIte]; rw [← Finset.mul_sum]; refine mul_nonneg (Nat.cast_nonneg _) ?_
        simp_rw [sinkWeight_eq_3]
        have ⟨h02, h12'⟩ := sink_of_relCode3_13 E h13
        exact sink_sum_nonneg_at m d hm E hE h3 hreg hext ![θ 0, θ 1, θ 2] 2 (fun r hr => by fin_cases r <;> first | exact h02 | exact h12' | exact absurd rfl hr)
      · simp [h12, h13]
  · 
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun t _ => ?_
    have hcond_t : checkCond3All t.val = true := by
      fin_cases t
      · exact cond3_ok_0
      · exact cond3_ok_1
      · exact cond3_ok_2
      · exact cond3_ok_3
      · exact cond3_ok_4
      · exact cond3_ok_5
    refine le_of_le_of_eq ?_ (Fintype.sum_equiv eSplit312 _ (fun p : ((Fin 3 → X) × X) × (X × X) =>
      if relCode3 E (p.1.1 0) (p.1.1 1) (p.1.1 2) = sig3Code t.val then
        ((getCond3Groups t.val).map (fun (tm, rm, hw) =>
          (hw.map (fun (hx, yi) =>
            if hx = relCode4_3 E (p.1.1 0) (p.1.1 1) (p.1.1 2) p.2.1 then
              (yi : ℤ) * ((if bitNat rm (relCode4_3 E (p.1.1 0) (p.1.1 1) (p.1.1 2) p.2.2) = true then (m : ℤ) else 0) -
                (if bitNat tm (relCode4_3 E (p.1.1 0) (p.1.1 1) (p.1.1 2) p.2.2) = false then (d : ℤ) else 0))
            else (0 : ℤ))).sum)).sum
      else (0 : ℤ)) (fun _ => rfl)).symm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_nonneg fun ⟨θ, _⟩ _ => ?_
    dsimp only
    by_cases hsig : relCode3 E (θ 0) (θ 1) (θ 2) = sig3Code t.val
    · simp only [hsig, ↓reduceIte]
      rw [Fintype.sum_prod_type]
      
      have hlist_nonneg : ∀ (L : List (Nat × Nat × List (Nat × Nat))),
          (∀ grp ∈ L, checkCond3Group t.val grp.1 grp.2.1 grp.2.2 = true) →
          (0 : ℤ) ≤ ∑ x : X, ∑ y : X, (L.map (fun (tm, rm, hw) =>
            (hw.map (fun (hx, yi) =>
              if hx = relCode4_3 E (θ 0) (θ 1) (θ 2) x then
                (yi : ℤ) * ((if bitNat rm (relCode4_3 E (θ 0) (θ 1) (θ 2) y) = true then (m : ℤ) else 0) -
                  (if bitNat tm (relCode4_3 E (θ 0) (θ 1) (θ 2) y) = false then (d : ℤ) else 0))
              else (0 : ℤ))).sum)).sum := by
        intro L hL
        induction L with
        | nil => simp
        | cons grp rest ih =>
          rcases grp with ⟨tm, rm, hw⟩
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
          refine add_nonneg ?_ (ih (fun g hg => hL g (List.Mem.tail _ hg)))
          have hgrp := checkCond3Group_sound (hL (tm, rm, hw) (List.Mem.head _))
          have hhw_nn : ∀ (W : List (Nat × Nat)), (∀ p ∈ W, bitNat tm p.1 = true) →
              (0 : ℤ) ≤ ∑ x : X, ∑ y : X, (W.map (fun (hx, yi) =>
                if hx = relCode4_3 E (θ 0) (θ 1) (θ 2) x then
                  (yi : ℤ) * ((if bitNat rm (relCode4_3 E (θ 0) (θ 1) (θ 2) y) = true then (m : ℤ) else 0) -
                    (if bitNat tm (relCode4_3 E (θ 0) (θ 1) (θ 2) y) = false then (d : ℤ) else 0))
                else (0 : ℤ))).sum := by
            intro W hW
            induction W with
            | nil => simp
            | cons q ws ihw =>
              rcases q with ⟨hx, yi⟩
              simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
              refine add_nonneg ?_ (ihw (fun p hp => hW p (List.Mem.tail _ hp)))
              have hfac :
                  (∑ x : X, ∑ y : X,
                    if hx = relCode4_3 E (θ 0) (θ 1) (θ 2) x then
                      (yi : ℤ) * ((if bitNat rm (relCode4_3 E (θ 0) (θ 1) (θ 2) y) = true then (m : ℤ) else 0) -
                        (if bitNat tm (relCode4_3 E (θ 0) (θ 1) (θ 2) y) = false then (d : ℤ) else 0))
                    else 0) =
                  (yi : ℤ) * ((∑ x : X, if relCode4_3 E (θ 0) (θ 1) (θ 2) x = hx then (1 : ℤ) else 0) *
                    ∑ y : X, ((if bitNat rm (relCode4_3 E (θ 0) (θ 1) (θ 2) y) = true then (m : ℤ) else 0) -
                      (if ¬ (bitNat tm (relCode4_3 E (θ 0) (θ 1) (θ 2) y) = true) then (d : ℤ) else 0))) := by
                rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun y _ => ?_
                by_cases hxeq : relCode4_3 E (θ 0) (θ 1) (θ 2) x = hx
                · simp only [hxeq, ↓reduceIte, one_mul, Bool.not_eq_true]
                · have hsym : hx ≠ relCode4_3 E (θ 0) (θ 1) (θ 2) x := fun h => hxeq h.symm
                  simp [hxeq, hsym]
              rw [hfac]
              refine mul_nonneg (Nat.cast_nonneg yi) ?_
              refine cond3_sum_nonneg m d hm E hreg hext
                (fun z => bitNat tm (relCode4_3 E (θ 0) (θ 1) (θ 2) z) = true)
                (fun z => bitNat rm (relCode4_3 E (θ 0) (θ 1) (θ 2) z) = true)
                (fun z => relCode4_3 E (θ 0) (θ 1) (θ 2) z = hx)
                (fun z hz => by rw [hz]; exact hW (hx, yi) (List.Mem.head _))
                (fun x y hxT hxy => ?_)
              have hcx_lt : relCode4_3 E (θ 0) (θ 1) (θ 2) x < 27 := by
                unfold relCode4_3
                have := pairTrit_lt_three (decide (E (θ 0) x)) (decide (E x (θ 0)))
                have := pairTrit_lt_three (decide (E (θ 1) x)) (decide (E x (θ 1)))
                have := pairTrit_lt_three (decide (E (θ 2) x)) (decide (E x (θ 2)))
                unfold relTrit; omega
              have hcy_lt : relCode4_3 E (θ 0) (θ 1) (θ 2) y < 27 := by
                unfold relCode4_3
                have := pairTrit_lt_three (decide (E (θ 0) y)) (decide (E y (θ 0)))
                have := pairTrit_lt_three (decide (E (θ 1) y)) (decide (E y (θ 1)))
                have := pairTrit_lt_three (decide (E (θ 2) y)) (decide (E y (θ 2)))
                unfold relTrit; omega
              exact hgrp.2 _ _ hcx_lt hcy_lt hxT
                (isC3FreeSmall_of_c3free E hE h3 t.val t.isLt (θ 0) (θ 1) (θ 2) x hsig)
                (isC3FreeSmall_of_c3free E hE h3 t.val t.isLt (θ 0) (θ 1) (θ 2) y hsig)
                (disjointMask3_of_edge E h3 (θ 0) (θ 1) (θ 2) x y hxy)
          exact hhw_nn hw hgrp.1
      exact hlist_nonneg (getCond3Groups t.val) (fun grp hgrp => List.all_eq_true.mp hcond_t grp hgrp)
    · simp [hsig]
  · 
    refine le_of_le_of_eq ?_ (Fintype.sum_equiv eSplit411 _ (fun p : ((Fin 4 → X) × X) × X =>
      ((R8Tree.get4 (0 : Nat) YInd1Tree (relCode4 E (p.1.1 0) (p.1.1 1) (p.1.1 2) (p.1.1 3)) : Nat) : ℤ) *
        sinkWeight m d (decide (E p.2 (p.1.1 0))) (decide (E (p.1.1 0) p.2))) (fun _ => rfl)).symm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_nonneg fun ⟨θ, _⟩ _ => ?_
    dsimp only
    rw [← Finset.mul_sum]; refine mul_nonneg (Nat.cast_nonneg _) ?_
    simp_rw [sinkWeight_eq_1]
    exact sink_sum_nonneg m d hm E hE h3 hreg hext ![θ 0] (fun r hr => by fin_cases r; exact absurd rfl hr)
  · 
    refine le_of_le_of_eq ?_ (Fintype.sum_equiv eSplit411 _ (fun p : ((Fin 4 → X) × X) × X =>
      if E (p.1.1 1) (p.1.1 0) then
        ((R8Tree.get3 (0 : Nat) YInd2Tree (relCode4_2 E (p.1.1 0) (p.1.1 1) (p.1.1 2) (p.1.1 3)) : Nat) : ℤ) *
          sinkWeight m d (decide (E p.2 (p.1.1 0)) || decide (E p.2 (p.1.1 1)))
            (decide (E (p.1.1 0) p.2) && decide (E (p.1.1 1) p.2))
      else 0) (fun _ => rfl)).symm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_nonneg fun ⟨θ, _⟩ _ => ?_
    dsimp only
    by_cases h10 : E (θ 1) (θ 0)
    · simp only [h10, ↓reduceIte]; rw [← Finset.mul_sum]; refine mul_nonneg (Nat.cast_nonneg _) ?_
      simp_rw [sinkWeight_eq_2]
      exact sink_sum_nonneg m d hm E hE h3 hreg hext ![θ 0, θ 1] (fun r hr => by fin_cases r <;> first | exact h10 | exact absurd rfl hr)
    · simp [h10]
  · 
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine le_of_le_of_eq ?_ (Fintype.sum_equiv eSplit42 _ (fun p : (Fin 4 → X) × (X × X) =>
      let c := relCode4 E (p.1 0) (p.1 1) (p.1 2) (p.1 3)
      let (p1v, mu1) := R8Tree.get4 (0, 0) G2Lam4PMuTree c
      let w1 := R8Tree.get4 0 G2Lam4Tree c
      (p1v : ℤ) * (m : ℤ) +
      (if isF0 E ![p.1 0] p.2.1 ∧ isF0 E ![p.1 0] p.2.2 ∧ ¬ E p.2.1 p.2.2 ∧ ¬ E p.2.2 p.2.1 then (w1 : ℤ) * (m : ℤ) else 0) +
      (mu1 : ℤ) * ((if isS2 E ![p.1 0] p.2.1 then (m : ℤ) else 0) - (d : ℤ))) (fun _ => rfl)).symm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_nonneg fun θ _ => ?_
    dsimp only
    rw [Fintype.sum_prod_type]
    have hc_lt : relCode4 E (θ 0) (θ 1) (θ 2) (θ 3) < 729 := by
      unfold relCode4 relTrit
      have := pairTrit_lt_three (decide (E (θ 0) (θ 1))) (decide (E (θ 1) (θ 0)))
      have := pairTrit_lt_three (decide (E (θ 0) (θ 2))) (decide (E (θ 2) (θ 0)))
      have := pairTrit_lt_three (decide (E (θ 0) (θ 3))) (decide (E (θ 3) (θ 0)))
      have := pairTrit_lt_three (decide (E (θ 1) (θ 2))) (decide (E (θ 2) (θ 1)))
      have := pairTrit_lt_three (decide (E (θ 1) (θ 3))) (decide (E (θ 3) (θ 1)))
      have := pairTrit_lt_three (decide (E (θ 2) (θ 3))) (decide (E (θ 3) (θ 2)))
      omega
    have ham := checkTreeAMGM_sound g2_lam4_amgm_ok _ hc_lt
    exact css_cone_sum_nonneg m d hm E hE h3 hreg ![θ 0] (fun r hr => by fin_cases r; exact absurd rfl hr) _ _ _ ham
  · 
    refine le_of_le_of_eq ?_ (Fintype.sum_equiv eSplit42 _ (fun p : (Fin 4 → X) × (X × X) =>
      if E (p.1 1) (p.1 0) then
        let cb := relCode4_2 E (p.1 0) (p.1 1) (p.1 2) (p.1 3)
        let (p2v, mu2) := R8Tree.get3 (0, 0) G2Beta4PMuTree cb
        let w2 := R8Tree.get3 0 G2Beta4Tree (R8Tree.get3 0 F4BetaIdxTree cb)
        (p2v : ℤ) * (m : ℤ) +
        (if isF0 E ![p.1 0, p.1 1] p.2.1 ∧ isF0 E ![p.1 0, p.1 1] p.2.2 ∧ ¬ E p.2.1 p.2.2 ∧ ¬ E p.2.2 p.2.1 then (w2 : ℤ) * (m : ℤ) else 0) +
        (mu2 : ℤ) * ((if isS2 E ![p.1 0, p.1 1] p.2.1 then (m : ℤ) else 0) - (d : ℤ))
      else 0) (fun _ => rfl)).symm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_nonneg fun θ _ => ?_
    dsimp only
    rw [Fintype.sum_prod_type]
    by_cases h10 : E (θ 1) (θ 0)
    · simp only [h10, ↓reduceIte]
      have hcb_lt : relCode4_2 E (θ 0) (θ 1) (θ 2) (θ 3) < 243 := by
        unfold relCode4_2 relTrit
        have := pairTrit_lt_three (decide (E (θ 0) (θ 2))) (decide (E (θ 2) (θ 0)))
        have := pairTrit_lt_three (decide (E (θ 0) (θ 3))) (decide (E (θ 3) (θ 0)))
        have := pairTrit_lt_three (decide (E (θ 1) (θ 2))) (decide (E (θ 2) (θ 1)))
        have := pairTrit_lt_three (decide (E (θ 1) (θ 3))) (decide (E (θ 3) (θ 1)))
        have := pairTrit_lt_three (decide (E (θ 2) (θ 3))) (decide (E (θ 3) (θ 2)))
        omega
      have ham := checkTreeAMGM_sound g2_beta4_amgm_ok _ hcb_lt
      exact css_cone_sum_nonneg m d hm E hE h3 hreg ![θ 0, θ 1] (fun r hr => by fin_cases r <;> first | exact h10 | exact absurd rfl hr) _ _ _ ham
    · simp [h10]
  · 
    refine le_of_le_of_eq ?_ (Fintype.sum_equiv eSplit42 _ (fun p : (Fin 4 → X) × (X × X) =>
      if relCode3 E (p.1 0) (p.1 1) (p.1 2) = 12 then
        let cx := relCode4_3 E (p.1 0) (p.1 1) (p.1 2) (p.1 3)
        let (pi, mui) := R8Tree.get2 (0, 0) G2T3_2PMuTree cx
        let wi := R8Tree.get2 0 G2T3_2Tree (R8Tree.get2 0 T3FlagIdxTree_2 cx)
        (pi : ℤ) * (m : ℤ) +
        (if isF0 E ![p.1 0, p.1 1, p.1 2] p.2.1 ∧ isF0 E ![p.1 0, p.1 1, p.1 2] p.2.2 ∧ ¬ E p.2.1 p.2.2 ∧ ¬ E p.2.2 p.2.1 then (wi : ℤ) * (m : ℤ) else 0) +
        (mui : ℤ) * ((if isS2 E ![p.1 0, p.1 1, p.1 2] p.2.1 then (m : ℤ) else 0) - (d : ℤ))
      else 0) (fun _ => rfl)).symm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_nonneg fun θ _ => ?_
    dsimp only
    rw [Fintype.sum_prod_type]
    by_cases h12 : relCode3 E (θ 0) (θ 1) (θ 2) = 12
    · simp only [h12, ↓reduceIte]
      have hcx_lt : relCode4_3 E (θ 0) (θ 1) (θ 2) (θ 3) < 27 := by
        unfold relCode4_3 relTrit
        have := pairTrit_lt_three (decide (E (θ 0) (θ 3))) (decide (E (θ 3) (θ 0)))
        have := pairTrit_lt_three (decide (E (θ 1) (θ 3))) (decide (E (θ 3) (θ 1)))
        have := pairTrit_lt_three (decide (E (θ 2) (θ 3))) (decide (E (θ 3) (θ 2)))
        omega
      have ham := checkTreeAMGM_sound g2_t3_2_amgm_ok _ hcx_lt
      have ⟨h02, h12'⟩ := sink_of_relCode3_12 E h12
      exact css_cone_sum_nonneg_at m d hm E hE h3 hreg ![θ 0, θ 1, θ 2] 2 (fun r hr => by fin_cases r <;> first | exact h02 | exact h12' | exact absurd rfl hr) _ _ _ ham
    · simp [h12]
  · 
    refine le_of_le_of_eq ?_ (Fintype.sum_equiv eSplit42 _ (fun p : (Fin 4 → X) × (X × X) =>
      if relCode3 E (p.1 0) (p.1 1) (p.1 2) = 13 then
        let cx := relCode4_3 E (p.1 0) (p.1 1) (p.1 2) (p.1 3)
        let (pi, mui) := R8Tree.get2 (0, 0) G2T3_5PMuTree cx
        let wi := R8Tree.get2 0 G2T3_5Tree (R8Tree.get2 0 T3FlagIdxTree_5 cx)
        (pi : ℤ) * (m : ℤ) +
        (if isF0 E ![p.1 0, p.1 1, p.1 2] p.2.1 ∧ isF0 E ![p.1 0, p.1 1, p.1 2] p.2.2 ∧ ¬ E p.2.1 p.2.2 ∧ ¬ E p.2.2 p.2.1 then (wi : ℤ) * (m : ℤ) else 0) +
        (mui : ℤ) * ((if isS2 E ![p.1 0, p.1 1, p.1 2] p.2.1 then (m : ℤ) else 0) - (d : ℤ))
      else 0) (fun _ => rfl)).symm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_nonneg fun θ _ => ?_
    dsimp only
    rw [Fintype.sum_prod_type]
    by_cases h13 : relCode3 E (θ 0) (θ 1) (θ 2) = 13
    · simp only [h13, ↓reduceIte]
      have hcx_lt : relCode4_3 E (θ 0) (θ 1) (θ 2) (θ 3) < 27 := by
        unfold relCode4_3 relTrit
        have := pairTrit_lt_three (decide (E (θ 0) (θ 3))) (decide (E (θ 3) (θ 0)))
        have := pairTrit_lt_three (decide (E (θ 1) (θ 3))) (decide (E (θ 3) (θ 1)))
        have := pairTrit_lt_three (decide (E (θ 2) (θ 3))) (decide (E (θ 3) (θ 2)))
        omega
      have ham := checkTreeAMGM_sound g2_t3_5_amgm_ok _ hcx_lt
      have ⟨h02, h12'⟩ := sink_of_relCode3_13 E h13
      exact css_cone_sum_nonneg_at m d hm E hE h3 hreg ![θ 0, θ 1, θ 2] 2 (fun r hr => by fin_cases r <;> first | exact h02 | exact h12' | exact absurd rfl hr) _ _ _ ham
    · simp [h13]


 
theorem sum_certRaw_nonneg [DecidableEq X] (m d : ℕ) (hm : Fintype.card X = m)
    (E : X → X → Prop) [DecidableRel E]
    (hE : ∀ u v, E u v → ¬ E v u)
    (h3 : ∀ u v w, E u v → E v w → ¬ E w u)
    (hreg : ∀ x : X, (Finset.univ.filter (fun y => E x y)).card = d)
    (hext : ∀ Y : Finset X, Y.Nonempty → ∃ x ∈ Y, m * (Y.filter (fun y => E x y)).card ≤ d * Y.card) :
    0 ≤ ∑ φ : Fin 6 → X, certRaw m d (pullback E φ) := by
  unfold certRaw
  simp only [Finset.sum_add_distrib]
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_) ?_
  · exact sum_rawF5AndG2Chi_nonneg m d hm E hE h3 hreg hext
  · exact sum_rawF5Edge6_nonneg m d hm E hE h3 hreg hext
  · exact sum_rawE33_nonneg m E
  · exact sum_rawBetaNe44_nonneg m E
  · exact sum_rawWSOS_nonneg m d hm E hE h3 hreg hext
  · exact sum_rawT4_nonneg m d hm E hE h3 hreg hext

end Piece1Nonneg

end HknPort.CH96a
