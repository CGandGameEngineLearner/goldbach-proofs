import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.CertBridgeNonnegWSOS_T4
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

section T4Nonneg

variable {X : Type*} [Fintype X]

private theorem sum_t4_sos_one (m : ℕ) (E : X → X → Prop) [DecidableRel E]
    (t M r : ℕ) (hM : 0 < M)
    (idxTree : R8Tree Nat) (hlt : R8Tree.allOk (fun v => Nat.blt v M) idxTree = true)
    (Q : Nat → Nat → SVal) (V : Nat → Nat → SVal)
    (hQ : ∀ i j : Fin M, (Q i.val j.val).toInt = ∑ k : Fin r, (V i.val k.val).toInt * (V j.val k.val).toInt) :
    0 ≤ ∑ φ : Fin 6 → X,
      if matchSig4 (relCode4 E (φ 0) (φ 1) (φ 2) (φ 3)) = some t then
        (m : ℤ) * (Q (R8Tree.get3 0 idxTree (relCode5_4 E (φ 0) (φ 1) (φ 2) (φ 3) (φ 4)))
                     (R8Tree.get3 0 idxTree (relCode5_4 E (φ 0) (φ 1) (φ 2) (φ 3) (φ 5)))).toInt
      else 0 := by
  have h0M : Nat.blt 0 M = true := Nat.blt_eq.mpr hM
  have hlt' : ∀ c, R8Tree.get3 0 idxTree c < M := fun c =>
    Nat.blt_eq.mp (R8Tree.get3_ok (p := fun v => Nat.blt v M) h0M hlt c)
  have hrew :
      (∑ φ : Fin 6 → X,
        if matchSig4 (relCode4 E (φ 0) (φ 1) (φ 2) (φ 3)) = some t then
          (m : ℤ) * (Q (R8Tree.get3 0 idxTree (relCode5_4 E (φ 0) (φ 1) (φ 2) (φ 3) (φ 4)))
                       (R8Tree.get3 0 idxTree (relCode5_4 E (φ 0) (φ 1) (φ 2) (φ 3) (φ 5)))).toInt
        else 0) =
      ∑ φ : Fin 6 → X,
        let θ : Fin 4 → X := fun i => φ (eIdx41.symm (Sum.inl (Sum.inl i)))
        let u1 : Fin 1 → X := fun i => φ (eIdx41.symm (Sum.inl (Sum.inr i)))
        let u2 : Fin 1 → X := fun i => φ (eIdx41.symm (Sum.inr (Sum.inl i)))
        (if matchSig4 (relCode4 E (θ 0) (θ 1) (θ 2) (θ 3)) = some t then (m : ℤ) else 0) *
          ∑ k : Fin r,
            (V (R8Tree.get3 0 idxTree (relCode5_4 E (θ 0) (θ 1) (θ 2) (θ 3) (u1 0))) k.val).toInt *
            (V (R8Tree.get3 0 idxTree (relCode5_4 E (θ 0) (θ 1) (θ 2) (θ 3) (u2 0))) k.val).toInt := by
    refine Finset.sum_congr rfl fun φ _ => ?_
    change (if matchSig4 (relCode4 E (φ 0) (φ 1) (φ 2) (φ 3)) = some t then _ else 0) =
      (if matchSig4 (relCode4 E (φ 0) (φ 1) (φ 2) (φ 3)) = some t then (m : ℤ) else 0) * _
    by_cases hc : matchSig4 (relCode4 E (φ 0) (φ 1) (φ 2) (φ 3)) = some t
    · simp only [hc, ↓reduceIte]
      congr 1; exact hQ ⟨_, hlt' _⟩ ⟨_, hlt' _⟩
    · simp [hc]
  rw [hrew]
  exact sum_wsos_nonneg eIdx41
    (fun θ => if matchSig4 (relCode4 E (θ 0) (θ 1) (θ 2) (θ 3)) = some t then (m : ℤ) else 0)
    (fun θ => by split_ifs <;> positivity)
    (fun θ u => ⟨R8Tree.get3 0 idxTree (relCode5_4 E (θ 0) (θ 1) (θ 2) (θ 3) (u 0)), hlt' _⟩)
    (fun i k => (V i.val k.val).toInt)

 
def eSplit42 : (Fin 6 → X) ≃ (Fin 4 → X) × (X × X) where
  toFun φ := (fun i => φ i.castSucc.castSucc, (φ 4, φ 5))
  invFun p i := match i with
    | ⟨0, _⟩ => p.1 0 | ⟨1, _⟩ => p.1 1 | ⟨2, _⟩ => p.1 2 | ⟨3, _⟩ => p.1 3
    | ⟨4, _⟩ => p.2.1 | ⟨5, _⟩ => p.2.2
  left_inv φ := by funext i; fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨θ, a, b⟩
    apply Prod.ext
    · funext i; fin_cases i <;> rfl
    · rfl

private theorem sum_t4_sink_extra_one [DecidableEq X]
    (m d : ℕ) (hm : Fintype.card X = m)
    (E : X → X → Prop) [DecidableRel E]
    (hE : ∀ u v, E u v → ¬ E v u)
    (h3 : ∀ u v w, E u v → E v w → ¬ E w u)
    (hreg : ∀ x : X, (Finset.univ.filter (fun y => E x y)).card = d)
    (hext : ∀ Y : Finset X, Y.Nonempty → ∃ x ∈ Y, m * (Y.filter (fun y => E x y)).card ≤ d * Y.card)
    (t : ℕ) (s0 : Fin 4)
    (hsink : ∀ θ : Fin 4 → X, matchSig4 (relCode4 E (θ 0) (θ 1) (θ 2) (θ 3)) = some t →
      ∀ r : Fin 4, r ≠ s0 → E (θ r) (θ s0))
    (idxTree : R8Tree Nat) (yTree : R8Tree Nat) (g3 : Nat × Nat × Nat)
    (hamgm : g3.2.2 * g3.2.2 ≤ 4 * g3.1 * g3.2.1) :
    0 ≤ ∑ φ : Fin 6 → X,
      if matchSig4 (relCode4 E (φ 0) (φ 1) (φ 2) (φ 3)) = some t then
        rawSinkT4Extra m d (pullback E φ)
          (R8Tree.get3 0 idxTree (relCode5_4 E (φ 0) (φ 1) (φ 2) (φ 3) (φ 4)))
          yTree g3
      else 0 := by
  let F (θ : Fin 4 → X) (a b : X) : ℤ :=
    let i4 := R8Tree.get3 0 idxTree (relCode5_4 E (θ 0) (θ 1) (θ 2) (θ 3) a)
    let yv := R8Tree.get3 0 yTree i4
    let linTerm : ℤ := (yv : ℤ) * ((if isS2 E θ b then (m : ℤ) else 0) - (if ¬ isF0 E θ b then (d : ℤ) else 0))
    let coneTerm : ℤ :=
      (g3.1 : ℤ) * (m : ℤ) +
      (if isF0 E θ a ∧ isF0 E θ b ∧ ¬ E a b ∧ ¬ E b a then (g3.2.1 : ℤ) * (m : ℤ) else 0) +
      (g3.2.2 : ℤ) * ((if isS2 E θ a then (m : ℤ) else 0) - (d : ℤ))
    linTerm + coneTerm
  have hrew :
      (∑ φ : Fin 6 → X,
        if matchSig4 (relCode4 E (φ 0) (φ 1) (φ 2) (φ 3)) = some t then
          rawSinkT4Extra m d (pullback E φ)
            (R8Tree.get3 0 idxTree (relCode5_4 E (φ 0) (φ 1) (φ 2) (φ 3) (φ 4)))
            yTree g3
        else 0) =
      ∑ p : (Fin 4 → X) × (X × X),
        if matchSig4 (relCode4 E (p.1 0) (p.1 1) (p.1 2) (p.1 3)) = some t then
          F p.1 p.2.1 p.2.2
        else 0 := by
    refine Fintype.sum_equiv eSplit42 _ _ fun φ => ?_
    change (if matchSig4 (relCode4 E (φ 0) (φ 1) (φ 2) (φ 3)) = some t then _ else 0) =
      (if matchSig4 (relCode4 E (φ 0) (φ 1) (φ 2) (φ 3)) = some t then F (fun i => φ i.castSucc.castSucc) (φ 4) (φ 5) else 0)
    by_cases hc : matchSig4 (relCode4 E (φ 0) (φ 1) (φ 2) (φ 3)) = some t
    · simp only [hc, ↓reduceIte, rawSinkT4Extra, F]
      unfold pullback
      let θ : Fin 4 → X := fun i => φ i.castSucc.castSucc
      have hθ : ![φ 0, φ 1, φ 2, φ 3] = θ := by funext i; fin_cases i <;> rfl
      have hsw := sinkWeight_eq_4 m d E (φ 0) (φ 1) (φ 2) (φ 3) (φ 5)
      rw [hθ] at hsw
      have hf0 : ∀ y, isF0 E θ y ↔ (E (φ 0) y ∧ E (φ 1) y ∧ E (φ 2) y ∧ E (φ 3) y) := fun y =>
        ⟨fun h => ⟨h 0, h 1, h 2, h 3⟩, fun ⟨a0, a1, a2, a3⟩ r => by fin_cases r <;> assumption⟩
      have hs2 : ∀ y, isS2 E θ y ↔ ((¬ E y (φ 0) ∧ ¬ E y (φ 1) ∧ ¬ E y (φ 2) ∧ ¬ E y (φ 3)) ∧
          ¬ (E (φ 0) y ∧ E (φ 1) y ∧ E (φ 2) y ∧ E (φ 3) y)) := fun y => by
        unfold isS2
        have hf0' := hf0 y; unfold isF0 at hf0'
        rw [hf0']
        exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1 0, h1 1, h1 2, h1 3⟩, h2⟩, fun ⟨⟨a0, a1, a2, a3⟩, h2⟩ => ⟨fun r => by fin_cases r <;> assumption, h2⟩⟩
      have hS2_iff : ((!(decide (E (φ 4) (φ 0)) || decide (E (φ 4) (φ 1)) || decide (E (φ 4) (φ 2)) || decide (E (φ 4) (φ 3))) &&
          !(decide (E (φ 0) (φ 4)) && decide (E (φ 1) (φ 4)) && decide (E (φ 2) (φ 4)) && decide (E (φ 3) (φ 4)))) = true) ↔
          isS2 E θ (φ 4) := by
        rw [hs2]; simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
      have hChi_iff : (((decide (E (φ 0) (φ 4)) && decide (E (φ 1) (φ 4)) && decide (E (φ 2) (φ 4)) && decide (E (φ 3) (φ 4))) &&
          (decide (E (φ 0) (φ 5)) && decide (E (φ 1) (φ 5)) && decide (E (φ 2) (φ 5)) && decide (E (φ 3) (φ 5))) &&
          !decide (E (φ 4) (φ 5)) && !decide (E (φ 5) (φ 4))) = true) ↔
          (isF0 E θ (φ 4) ∧ isF0 E θ (φ 5) ∧ ¬ E (φ 4) (φ 5) ∧ ¬ E (φ 5) (φ 4)) := by
        rw [hf0, hf0]; simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]; tauto
      have hif_eq : ∀ {P Q : Prop} [Decidable P] [Decidable Q] (a b : ℤ), (P ↔ Q) → (if P then a else b) = (if Q then a else b) := by
        intro P Q _ _ a b h; exact if_congr h rfl rfl
      rw [hsw, hif_eq _ _ hS2_iff, hif_eq _ _ hChi_iff]; rfl
    · simp [hc]
  rw [hrew, Fintype.sum_prod_type]
  refine Finset.sum_nonneg fun θ _ => ?_
  rw [Fintype.sum_prod_type]
  by_cases hc : matchSig4 (relCode4 E (θ 0) (θ 1) (θ 2) (θ 3)) = some t
  · simp only [hc, ↓reduceIte, F]
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_add_distrib, Finset.sum_add_distrib]
    refine add_nonneg ?_ ?_
    · refine Finset.sum_nonneg fun a _ => ?_
      rw [← Finset.mul_sum]
      exact mul_nonneg (Nat.cast_nonneg _) (sink_sum_nonneg_at m d hm E hE h3 hreg hext θ s0 (hsink θ hc))
    · exact css_cone_sum_nonneg_at m d hm E hE h3 hreg θ s0 (hsink θ hc) g3.1 g3.2.1 g3.2.2 hamgm
  · simp [hc]

private def checkMatchSig4Props (n : Nat) : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | c + 1 =>
      let ok := match matchSig4 c with
        | none => true
        | some t =>
          Nat.blt t 32 &&
          (t != 6 || c == 333) && (t != 12 || c == 360) && (t != 22 || c == 363) &&
          (t != 24 || c == 687) && (t != 27 || c == 696) && (t != 31 || c == 364)
      ok && go c
  go n

set_option maxRecDepth 4096 in
private theorem checkMatchSig4Props_ok : checkMatchSig4Props 729 = true := rfl

private theorem matchSig4_props {c t : Nat} (hc : c < 729) (h : matchSig4 c = some t) :
    t < 32 ∧ (t = 6 → c = 333) ∧ (t = 12 → c = 360) ∧ (t = 22 → c = 363) ∧
    (t = 24 → c = 687) ∧ (t = 27 → c = 696) ∧ (t = 31 → c = 364) := by
  have hgo : ∀ n, checkMatchSig4Props.go n = true → ∀ c', c' < n →
      match matchSig4 c' with
      | none => True
      | some t' => t' < 32 ∧ (t' = 6 → c' = 333) ∧ (t' = 12 → c' = 360) ∧ (t' = 22 → c' = 363) ∧
          (t' = 24 → c' = 687) ∧ (t' = 27 → c' = 696) ∧ (t' = 31 → c' = 364) := by
    intro n
    induction n with
    | zero => intro _ c' hc'; omega
    | succ k ih =>
      intro hk c' hc'
      simp only [checkMatchSig4Props.go, Bool.and_eq_true] at hk
      by_cases heq : c' = k
      · subst heq
        have h1 := hk.1
        cases hm : matchSig4 c' with
        | none => trivial
        | some t' =>
          simp only [hm, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h1
          refine ⟨Nat.blt_eq.mp h1.1.1.1.1.1.1,
            fun ht => h1.1.1.1.1.1.2.resolve_left (not_not.mpr ht),
            fun ht => h1.1.1.1.1.2.resolve_left (not_not.mpr ht),
            fun ht => h1.1.1.1.2.resolve_left (not_not.mpr ht),
            fun ht => h1.1.1.2.resolve_left (not_not.mpr ht),
            fun ht => h1.1.2.resolve_left (not_not.mpr ht),
            fun ht => h1.2.resolve_left (not_not.mpr ht)⟩
      · exact ih hk.2 c' (by omega)
  have res := hgo 729 checkMatchSig4Props_ok c hc
  rw [h] at res
  exact res

omit [Fintype X] in
private theorem relCode4_lt (E : X → X → Prop) [DecidableRel E] (a b c d : X) :
    relCode4 E a b c d < 729 := by
  unfold relCode4 relTrit
  have := pairTrit_lt_three (decide (E a b)) (decide (E b a))
  have := pairTrit_lt_three (decide (E a c)) (decide (E c a))
  have := pairTrit_lt_three (decide (E a d)) (decide (E d a))
  have := pairTrit_lt_three (decide (E b c)) (decide (E c b))
  have := pairTrit_lt_three (decide (E b d)) (decide (E d b))
  have := pairTrit_lt_three (decide (E c d)) (decide (E d c))
  omega

theorem getT4FlagIdx_eq_0 (c : Nat) : getT4FlagIdx 0 c = R8Tree.get3 0 T4FlagIdxTree_0 c := by unfold getT4FlagIdx; simp
theorem getQt4_eq_0 (i j : Nat) : getQt4 0 i j = PSD.Qfn_t4_0 i j := by unfold getQt4; simp
theorem getT4FlagIdx_eq_1 (c : Nat) : getT4FlagIdx 1 c = R8Tree.get3 0 T4FlagIdxTree_1 c := by unfold getT4FlagIdx; simp
theorem getQt4_eq_1 (i j : Nat) : getQt4 1 i j = PSD.Qfn_t4_1 i j := by unfold getQt4; simp
theorem getT4FlagIdx_eq_2 (c : Nat) : getT4FlagIdx 2 c = R8Tree.get3 0 T4FlagIdxTree_2 c := by unfold getT4FlagIdx; simp
theorem getQt4_eq_2 (i j : Nat) : getQt4 2 i j = PSD.Qfn_t4_2 i j := by unfold getQt4; simp
theorem getT4FlagIdx_eq_3 (c : Nat) : getT4FlagIdx 3 c = R8Tree.get3 0 T4FlagIdxTree_3 c := by unfold getT4FlagIdx; simp
theorem getQt4_eq_3 (i j : Nat) : getQt4 3 i j = PSD.Qfn_t4_3 i j := by unfold getQt4; simp
theorem getT4FlagIdx_eq_4 (c : Nat) : getT4FlagIdx 4 c = R8Tree.get3 0 T4FlagIdxTree_4 c := by unfold getT4FlagIdx; simp
theorem getQt4_eq_4 (i j : Nat) : getQt4 4 i j = PSD.Qfn_t4_4 i j := by unfold getQt4; simp
theorem getT4FlagIdx_eq_5 (c : Nat) : getT4FlagIdx 5 c = R8Tree.get3 0 T4FlagIdxTree_5 c := by unfold getT4FlagIdx; simp
theorem getQt4_eq_5 (i j : Nat) : getQt4 5 i j = PSD.Qfn_t4_5 i j := by unfold getQt4; simp
theorem getT4FlagIdx_eq_6 (c : Nat) : getT4FlagIdx 6 c = R8Tree.get3 0 T4FlagIdxTree_6 c := by unfold getT4FlagIdx; simp
theorem getQt4_eq_6 (i j : Nat) : getQt4 6 i j = PSD.Qfn_t4_6 i j := by unfold getQt4; simp
theorem getT4FlagIdx_eq_7 (c : Nat) : getT4FlagIdx 7 c = R8Tree.get3 0 T4FlagIdxTree_7 c := by unfold getT4FlagIdx; simp
theorem getQt4_eq_7 (i j : Nat) : getQt4 7 i j = PSD.Qfn_t4_7 i j := by unfold getQt4; simp
theorem getT4FlagIdx_eq_8 (c : Nat) : getT4FlagIdx 8 c = R8Tree.get3 0 T4FlagIdxTree_8 c := by unfold getT4FlagIdx; simp
theorem getQt4_eq_8 (i j : Nat) : getQt4 8 i j = PSD.Qfn_t4_8 i j := by unfold getQt4; simp
theorem getT4FlagIdx_eq_9 (c : Nat) : getT4FlagIdx 9 c = R8Tree.get3 0 T4FlagIdxTree_9 c := by unfold getT4FlagIdx; simp
theorem getQt4_eq_9 (i j : Nat) : getQt4 9 i j = PSD.Qfn_t4_9 i j := by unfold getQt4; simp
theorem getT4FlagIdx_eq_10 (c : Nat) : getT4FlagIdx 10 c = R8Tree.get3 0 T4FlagIdxTree_10 c := by unfold getT4FlagIdx; simp
theorem getQt4_eq_10 (i j : Nat) : getQt4 10 i j = PSD.Qfn_t4_10 i j := by unfold getQt4; simp
theorem getT4FlagIdx_eq_11 (c : Nat) : getT4FlagIdx 11 c = R8Tree.get3 0 T4FlagIdxTree_11 c := by unfold getT4FlagIdx; simp
theorem getQt4_eq_11 (i j : Nat) : getQt4 11 i j = PSD.Qfn_t4_11 i j := by unfold getQt4; simp
theorem getT4FlagIdx_eq_12 (c : Nat) : getT4FlagIdx 12 c = R8Tree.get3 0 T4FlagIdxTree_12 c := by unfold getT4FlagIdx; simp
theorem getQt4_eq_12 (i j : Nat) : getQt4 12 i j = PSD.Qfn_t4_12 i j := by unfold getQt4; simp
theorem getT4FlagIdx_eq_13 (c : Nat) : getT4FlagIdx 13 c = R8Tree.get3 0 T4FlagIdxTree_13 c := by unfold getT4FlagIdx; simp
theorem getQt4_eq_13 (i j : Nat) : getQt4 13 i j = PSD.Qfn_t4_13 i j := by unfold getQt4; simp
theorem getT4FlagIdx_eq_14 (c : Nat) : getT4FlagIdx 14 c = R8Tree.get3 0 T4FlagIdxTree_14 c := by unfold getT4FlagIdx; simp
theorem getQt4_eq_14 (i j : Nat) : getQt4 14 i j = PSD.Qfn_t4_14 i j := by unfold getQt4; simp
theorem getT4FlagIdx_eq_15 (c : Nat) : getT4FlagIdx 15 c = R8Tree.get3 0 T4FlagIdxTree_15 c := by unfold getT4FlagIdx; simp
theorem getQt4_eq_15 (i j : Nat) : getQt4 15 i j = PSD.Qfn_t4_15 i j := by unfold getQt4; simp
theorem getT4FlagIdx_eq_16 (c : Nat) : getT4FlagIdx 16 c = R8Tree.get3 0 T4FlagIdxTree_16 c := by unfold getT4FlagIdx; simp
theorem getQt4_eq_16 (i j : Nat) : getQt4 16 i j = PSD.Qfn_t4_16 i j := by unfold getQt4; simp
theorem getT4FlagIdx_eq_17 (c : Nat) : getT4FlagIdx 17 c = R8Tree.get3 0 T4FlagIdxTree_17 c := by unfold getT4FlagIdx; simp
theorem getQt4_eq_17 (i j : Nat) : getQt4 17 i j = PSD.Qfn_t4_17 i j := by unfold getQt4; simp
theorem getT4FlagIdx_eq_18 (c : Nat) : getT4FlagIdx 18 c = R8Tree.get3 0 T4FlagIdxTree_18 c := by unfold getT4FlagIdx; simp
theorem getQt4_eq_18 (i j : Nat) : getQt4 18 i j = PSD.Qfn_t4_18 i j := by unfold getQt4; simp
theorem getT4FlagIdx_eq_19 (c : Nat) : getT4FlagIdx 19 c = R8Tree.get3 0 T4FlagIdxTree_19 c := by unfold getT4FlagIdx; simp
theorem getQt4_eq_19 (i j : Nat) : getQt4 19 i j = PSD.Qfn_t4_19 i j := by unfold getQt4; simp
theorem getT4FlagIdx_eq_20 (c : Nat) : getT4FlagIdx 20 c = R8Tree.get3 0 T4FlagIdxTree_20 c := by unfold getT4FlagIdx; simp
theorem getQt4_eq_20 (i j : Nat) : getQt4 20 i j = PSD.Qfn_t4_20 i j := by unfold getQt4; simp
theorem getT4FlagIdx_eq_21 (c : Nat) : getT4FlagIdx 21 c = R8Tree.get3 0 T4FlagIdxTree_21 c := by unfold getT4FlagIdx; simp
theorem getQt4_eq_21 (i j : Nat) : getQt4 21 i j = PSD.Qfn_t4_21 i j := by unfold getQt4; simp
theorem getT4FlagIdx_eq_22 (c : Nat) : getT4FlagIdx 22 c = R8Tree.get3 0 T4FlagIdxTree_22 c := by unfold getT4FlagIdx; simp
theorem getQt4_eq_22 (i j : Nat) : getQt4 22 i j = PSD.Qfn_t4_22 i j := by unfold getQt4; simp
theorem getT4FlagIdx_eq_23 (c : Nat) : getT4FlagIdx 23 c = R8Tree.get3 0 T4FlagIdxTree_23 c := by unfold getT4FlagIdx; simp
theorem getQt4_eq_23 (i j : Nat) : getQt4 23 i j = PSD.Qfn_t4_23 i j := by unfold getQt4; simp
theorem getT4FlagIdx_eq_24 (c : Nat) : getT4FlagIdx 24 c = R8Tree.get3 0 T4FlagIdxTree_24 c := by unfold getT4FlagIdx; simp
theorem getQt4_eq_24 (i j : Nat) : getQt4 24 i j = PSD.Qfn_t4_24 i j := by unfold getQt4; simp
theorem getT4FlagIdx_eq_25 (c : Nat) : getT4FlagIdx 25 c = R8Tree.get3 0 T4FlagIdxTree_25 c := by unfold getT4FlagIdx; simp
theorem getQt4_eq_25 (i j : Nat) : getQt4 25 i j = PSD.Qfn_t4_25 i j := by unfold getQt4; simp
theorem getT4FlagIdx_eq_26 (c : Nat) : getT4FlagIdx 26 c = R8Tree.get3 0 T4FlagIdxTree_26 c := by unfold getT4FlagIdx; simp
theorem getQt4_eq_26 (i j : Nat) : getQt4 26 i j = PSD.Qfn_t4_26 i j := by unfold getQt4; simp
theorem getT4FlagIdx_eq_27 (c : Nat) : getT4FlagIdx 27 c = R8Tree.get3 0 T4FlagIdxTree_27 c := by unfold getT4FlagIdx; simp
theorem getQt4_eq_27 (i j : Nat) : getQt4 27 i j = PSD.Qfn_t4_27 i j := by unfold getQt4; simp
theorem getT4FlagIdx_eq_28 (c : Nat) : getT4FlagIdx 28 c = R8Tree.get3 0 T4FlagIdxTree_28 c := by unfold getT4FlagIdx; simp
theorem getQt4_eq_28 (i j : Nat) : getQt4 28 i j = PSD.Qfn_t4_28 i j := by unfold getQt4; simp
theorem getT4FlagIdx_eq_29 (c : Nat) : getT4FlagIdx 29 c = R8Tree.get3 0 T4FlagIdxTree_29 c := by unfold getT4FlagIdx; simp
theorem getQt4_eq_29 (i j : Nat) : getQt4 29 i j = PSD.Qfn_t4_29 i j := by unfold getQt4; simp
theorem getT4FlagIdx_eq_30 (c : Nat) : getT4FlagIdx 30 c = R8Tree.get3 0 T4FlagIdxTree_30 c := by unfold getT4FlagIdx; simp
theorem getQt4_eq_30 (i j : Nat) : getQt4 30 i j = PSD.Qfn_t4_30 i j := by unfold getQt4; simp
theorem getT4FlagIdx_eq_31 (c : Nat) : getT4FlagIdx 31 c = R8Tree.get3 0 T4FlagIdxTree_31 c := by unfold getT4FlagIdx; simp
theorem getQt4_eq_31 (i j : Nat) : getQt4 31 i j = PSD.Qfn_t4_31 i j := by unfold getQt4; simp

 
theorem sum_rawT4_nonneg [DecidableEq X] (m d : ℕ) (hm : Fintype.card X = m)
    (E : X → X → Prop) [DecidableRel E]
    (hE : ∀ u v, E u v → ¬ E v u)
    (h3 : ∀ u v w, E u v → E v w → ¬ E w u)
    (hreg : ∀ x : X, (Finset.univ.filter (fun y => E x y)).card = d)
    (hext : ∀ Y : Finset X, Y.Nonempty → ∃ x ∈ Y, m * (Y.filter (fun y => E x y)).card ≤ d * Y.card) :
    0 ≤ ∑ φ : Fin 6 → X, rawT4 m d (pullback E φ) := by
  have hsplit :
      (∑ φ : Fin 6 → X, rawT4 m d (pullback E φ)) =
      (∑ t : Fin 32, ∑ φ : Fin 6 → X,
        if matchSig4 (relCode4 E (φ 0) (φ 1) (φ 2) (φ 3)) = some t.val then
          (m : ℤ) * (getQt4 t.val (getT4FlagIdx t.val (relCode5_4 E (φ 0) (φ 1) (φ 2) (φ 3) (φ 4)))
                                  (getT4FlagIdx t.val (relCode5_4 E (φ 0) (φ 1) (φ 2) (φ 3) (φ 5)))).toInt
        else 0) +
      (∑ φ : Fin 6 → X, if matchSig4 (relCode4 E (φ 0) (φ 1) (φ 2) (φ 3)) = some 6 then
        rawSinkT4Extra m d (pullback E φ) (R8Tree.get3 0 T4FlagIdxTree_6 (relCode5_4 E (φ 0) (φ 1) (φ 2) (φ 3) (φ 4))) T4SinkY6Tree_6 g3Cone_6 else 0) +
      (∑ φ : Fin 6 → X, if matchSig4 (relCode4 E (φ 0) (φ 1) (φ 2) (φ 3)) = some 12 then
        rawSinkT4Extra m d (pullback E φ) (R8Tree.get3 0 T4FlagIdxTree_12 (relCode5_4 E (φ 0) (φ 1) (φ 2) (φ 3) (φ 4))) T4SinkY6Tree_12 g3Cone_12 else 0) +
      (∑ φ : Fin 6 → X, if matchSig4 (relCode4 E (φ 0) (φ 1) (φ 2) (φ 3)) = some 22 then
        rawSinkT4Extra m d (pullback E φ) (R8Tree.get3 0 T4FlagIdxTree_22 (relCode5_4 E (φ 0) (φ 1) (φ 2) (φ 3) (φ 4))) T4SinkY6Tree_22 g3Cone_22 else 0) +
      (∑ φ : Fin 6 → X, if matchSig4 (relCode4 E (φ 0) (φ 1) (φ 2) (φ 3)) = some 24 then
        rawSinkT4Extra m d (pullback E φ) (R8Tree.get3 0 T4FlagIdxTree_24 (relCode5_4 E (φ 0) (φ 1) (φ 2) (φ 3) (φ 4))) T4SinkY6Tree_24 g3Cone_24 else 0) +
      (∑ φ : Fin 6 → X, if matchSig4 (relCode4 E (φ 0) (φ 1) (φ 2) (φ 3)) = some 27 then
        rawSinkT4Extra m d (pullback E φ) (R8Tree.get3 0 T4FlagIdxTree_27 (relCode5_4 E (φ 0) (φ 1) (φ 2) (φ 3) (φ 4))) T4SinkY6Tree_27 g3Cone_27 else 0) +
      (∑ φ : Fin 6 → X, if matchSig4 (relCode4 E (φ 0) (φ 1) (φ 2) (φ 3)) = some 31 then
        rawSinkT4Extra m d (pullback E φ) (R8Tree.get3 0 T4FlagIdxTree_31 (relCode5_4 E (φ 0) (φ 1) (φ 2) (φ 3) (φ 4))) T4SinkY6Tree_31 g3Cone_31 else 0) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun φ _ => ?_
    unfold rawT4
    have hc4 : (G6.ofRel (pullback E φ)).code4 0 1 2 3 = relCode4 E (φ 0) (φ 1) (φ 2) (φ 3) := ofRel_pullback_code4 E φ 0 1 2 3
    have hc5a : (G6.ofRel (pullback E φ)).code5_4 0 1 2 3 4 = relCode5_4 E (φ 0) (φ 1) (φ 2) (φ 3) (φ 4) := ofRel_pullback_code5_4 E φ 0 1 2 3 4
    have hc5b : (G6.ofRel (pullback E φ)).code5_4 0 1 2 3 5 = relCode5_4 E (φ 0) (φ 1) (φ 2) (φ 3) (φ 5) := ofRel_pullback_code5_4 E φ 0 1 2 3 5
    dsimp only
    rw [hc4, hc5a, hc5b]
    cases hm4 : matchSig4 (relCode4 E (φ 0) (φ 1) (φ 2) (φ 3)) with
    | none => simp
    | some t =>
      have ht := (matchSig4_props (relCode4_lt E _ _ _ _) hm4).1
      have hsum32 : (∑ t' : Fin 32,
          if some t = some t'.val then
            (m : ℤ) * (getQt4 t'.val (getT4FlagIdx t'.val (relCode5_4 E (φ 0) (φ 1) (φ 2) (φ 3) (φ 4)))
                                     (getT4FlagIdx t'.val (relCode5_4 E (φ 0) (φ 1) (φ 2) (φ 3) (φ 5)))).toInt
          else 0) =
          (m : ℤ) * (getQt4 t (getT4FlagIdx t (relCode5_4 E (φ 0) (φ 1) (φ 2) (φ 3) (φ 4)))
                              (getT4FlagIdx t (relCode5_4 E (φ 0) (φ 1) (φ 2) (φ 3) (φ 5)))).toInt := by
        rw [Finset.sum_eq_single ⟨t, ht⟩]
        · simp
        · intro b _ hne
          have hbv : t ≠ b.val := fun heq => hne (Fin.ext heq.symm)
          simp [hbv]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum32]
      by_cases h6 : t = 6
      · subst h6; simp only [getT4FlagIdx_eq_6]; simp
      · by_cases h12 : t = 12
        · subst h12; simp only [getT4FlagIdx_eq_12]; simp
        · by_cases h22 : t = 22
          · subst h22; simp only [getT4FlagIdx_eq_22]; simp
          · by_cases h24 : t = 24
            · subst h24; simp only [getT4FlagIdx_eq_24]; simp
            · by_cases h27 : t = 27
              · subst h27; simp only [getT4FlagIdx_eq_27]; simp
              · by_cases h31 : t = 31
                · subst h31; simp only [getT4FlagIdx_eq_31]; simp
                · simp [h6, h12, h22, h24, h27, h31]
  rw [hsplit]
  have hamgm_all := g3_cones_amgm_ok
  simp only [Bool.and_eq_true] at hamgm_all
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · refine Finset.sum_nonneg fun t _ => ?_

    if ht0 : t.val = 0 then rw [ht0]; simp only [getQt4_eq_0, getT4FlagIdx_eq_0]; exact sum_t4_sos_one m E 0 81 4 (by decide) T4FlagIdxTree_0 t4FlagIdx_0_lt PSD.Qfn_t4_0 PSD.Vfn_t4_0 PSD.Q_eq_VVT_t4_0 else
    if ht1 : t.val = 1 then rw [ht1]; simp only [getQt4_eq_1, getT4FlagIdx_eq_1]; exact sum_t4_sos_one m E 1 72 5 (by decide) T4FlagIdxTree_1 t4FlagIdx_1_lt PSD.Qfn_t4_1 PSD.Vfn_t4_1 PSD.Q_eq_VVT_t4_1 else
    if ht2 : t.val = 2 then rw [ht2]; simp only [getQt4_eq_2, getT4FlagIdx_eq_2]; exact sum_t4_sos_one m E 2 66 5 (by decide) T4FlagIdxTree_2 t4FlagIdx_2_lt PSD.Qfn_t4_2 PSD.Vfn_t4_2 PSD.Q_eq_VVT_t4_2 else
    if ht3 : t.val = 3 then rw [ht3]; simp only [getQt4_eq_3, getT4FlagIdx_eq_3]; exact sum_t4_sos_one m E 3 63 4 (by decide) T4FlagIdxTree_3 t4FlagIdx_3_lt PSD.Qfn_t4_3 PSD.Vfn_t4_3 PSD.Q_eq_VVT_t4_3 else
    if ht4 : t.val = 4 then rw [ht4]; simp only [getQt4_eq_4, getT4FlagIdx_eq_4]; exact sum_t4_sos_one m E 4 66 4 (by decide) T4FlagIdxTree_4 t4FlagIdx_4_lt PSD.Qfn_t4_4 PSD.Vfn_t4_4 PSD.Q_eq_VVT_t4_4 else
    if ht5 : t.val = 5 then rw [ht5]; simp only [getQt4_eq_5, getT4FlagIdx_eq_5]; exact sum_t4_sos_one m E 5 60 3 (by decide) T4FlagIdxTree_5 t4FlagIdx_5_lt PSD.Qfn_t4_5 PSD.Vfn_t4_5 PSD.Q_eq_VVT_t4_5 else
    if ht6 : t.val = 6 then rw [ht6]; simp only [getQt4_eq_6, getT4FlagIdx_eq_6]; exact sum_t4_sos_one m E 6 62 2 (by decide) T4FlagIdxTree_6 t4FlagIdx_6_lt PSD.Qfn_t4_6 PSD.Vfn_t4_6 PSD.Q_eq_VVT_t4_6 else
    if ht7 : t.val = 7 then rw [ht7]; simp only [getQt4_eq_7, getT4FlagIdx_eq_7]; exact sum_t4_sos_one m E 7 57 4 (by decide) T4FlagIdxTree_7 t4FlagIdx_7_lt PSD.Qfn_t4_7 PSD.Vfn_t4_7 PSD.Q_eq_VVT_t4_7 else
    if ht8 : t.val = 8 then rw [ht8]; simp only [getQt4_eq_8, getT4FlagIdx_eq_8]; exact sum_t4_sos_one m E 8 57 3 (by decide) T4FlagIdxTree_8 t4FlagIdx_8_lt PSD.Qfn_t4_8 PSD.Vfn_t4_8 PSD.Q_eq_VVT_t4_8 else
    if ht9 : t.val = 9 then rw [ht9]; simp only [getQt4_eq_9, getT4FlagIdx_eq_9]; exact sum_t4_sos_one m E 9 64 4 (by decide) T4FlagIdxTree_9 t4FlagIdx_9_lt PSD.Qfn_t4_9 PSD.Vfn_t4_9 PSD.Q_eq_VVT_t4_9 else
    if ht10 : t.val = 10 then rw [ht10]; simp only [getQt4_eq_10, getT4FlagIdx_eq_10]; exact sum_t4_sos_one m E 10 58 3 (by decide) T4FlagIdxTree_10 t4FlagIdx_10_lt PSD.Qfn_t4_10 PSD.Vfn_t4_10 PSD.Q_eq_VVT_t4_10 else
    if ht11 : t.val = 11 then rw [ht11]; simp only [getQt4_eq_11, getT4FlagIdx_eq_11]; exact sum_t4_sos_one m E 11 60 2 (by decide) T4FlagIdxTree_11 t4FlagIdx_11_lt PSD.Qfn_t4_11 PSD.Vfn_t4_11 PSD.Q_eq_VVT_t4_11 else
    if ht12 : t.val = 12 then rw [ht12]; simp only [getQt4_eq_12, getT4FlagIdx_eq_12]; exact sum_t4_sos_one m E 12 56 3 (by decide) T4FlagIdxTree_12 t4FlagIdx_12_lt PSD.Qfn_t4_12 PSD.Vfn_t4_12 PSD.Q_eq_VVT_t4_12 else
    if ht13 : t.val = 13 then rw [ht13]; simp only [getQt4_eq_13, getT4FlagIdx_eq_13]; exact sum_t4_sos_one m E 13 54 4 (by decide) T4FlagIdxTree_13 t4FlagIdx_13_lt PSD.Qfn_t4_13 PSD.Vfn_t4_13 PSD.Q_eq_VVT_t4_13 else
    if ht14 : t.val = 14 then rw [ht14]; simp only [getQt4_eq_14, getT4FlagIdx_eq_14]; exact sum_t4_sos_one m E 14 55 3 (by decide) T4FlagIdxTree_14 t4FlagIdx_14_lt PSD.Qfn_t4_14 PSD.Vfn_t4_14 PSD.Q_eq_VVT_t4_14 else
    if ht15 : t.val = 15 then rw [ht15]; simp only [getQt4_eq_15, getT4FlagIdx_eq_15]; exact sum_t4_sos_one m E 15 52 48 (by decide) T4FlagIdxTree_15 t4FlagIdx_15_lt PSD.Qfn_t4_15 PSD.Vfn_t4_15 PSD.Q_eq_VVT_t4_15 else
    if ht16 : t.val = 16 then rw [ht16]; simp only [getQt4_eq_16, getT4FlagIdx_eq_16]; exact sum_t4_sos_one m E 16 62 1 (by decide) T4FlagIdxTree_16 t4FlagIdx_16_lt PSD.Qfn_t4_16 PSD.Vfn_t4_16 PSD.Q_eq_VVT_t4_16 else
    if ht17 : t.val = 17 then rw [ht17]; simp only [getQt4_eq_17, getT4FlagIdx_eq_17]; exact sum_t4_sos_one m E 17 58 3 (by decide) T4FlagIdxTree_17 t4FlagIdx_17_lt PSD.Qfn_t4_17 PSD.Vfn_t4_17 PSD.Q_eq_VVT_t4_17 else
    if ht18 : t.val = 18 then rw [ht18]; simp only [getQt4_eq_18, getT4FlagIdx_eq_18]; exact sum_t4_sos_one m E 18 52 1 (by decide) T4FlagIdxTree_18 t4FlagIdx_18_lt PSD.Qfn_t4_18 PSD.Vfn_t4_18 PSD.Q_eq_VVT_t4_18 else
    if ht19 : t.val = 19 then rw [ht19]; simp only [getQt4_eq_19, getT4FlagIdx_eq_19]; exact sum_t4_sos_one m E 19 54 5 (by decide) T4FlagIdxTree_19 t4FlagIdx_19_lt PSD.Qfn_t4_19 PSD.Vfn_t4_19 PSD.Q_eq_VVT_t4_19 else
    if ht20 : t.val = 20 then rw [ht20]; simp only [getQt4_eq_20, getT4FlagIdx_eq_20]; exact sum_t4_sos_one m E 20 56 3 (by decide) T4FlagIdxTree_20 t4FlagIdx_20_lt PSD.Qfn_t4_20 PSD.Vfn_t4_20 PSD.Q_eq_VVT_t4_20 else
    if ht21 : t.val = 21 then rw [ht21]; simp only [getQt4_eq_21, getT4FlagIdx_eq_21]; exact sum_t4_sos_one m E 21 56 3 (by decide) T4FlagIdxTree_21 t4FlagIdx_21_lt PSD.Qfn_t4_21 PSD.Vfn_t4_21 PSD.Q_eq_VVT_t4_21 else
    if ht22 : t.val = 22 then rw [ht22]; simp only [getQt4_eq_22, getT4FlagIdx_eq_22]; exact sum_t4_sos_one m E 22 52 4 (by decide) T4FlagIdxTree_22 t4FlagIdx_22_lt PSD.Qfn_t4_22 PSD.Vfn_t4_22 PSD.Q_eq_VVT_t4_22 else
    if ht23 : t.val = 23 then rw [ht23]; simp only [getQt4_eq_23, getT4FlagIdx_eq_23]; exact sum_t4_sos_one m E 23 52 52 (by decide) T4FlagIdxTree_23 t4FlagIdx_23_lt PSD.Qfn_t4_23 PSD.Vfn_t4_23 PSD.Q_eq_VVT_t4_23 else
    if ht24 : t.val = 24 then rw [ht24]; simp only [getQt4_eq_24, getT4FlagIdx_eq_24]; exact sum_t4_sos_one m E 24 50 3 (by decide) T4FlagIdxTree_24 t4FlagIdx_24_lt PSD.Qfn_t4_24 PSD.Vfn_t4_24 PSD.Q_eq_VVT_t4_24 else
    if ht25 : t.val = 25 then rw [ht25]; simp only [getQt4_eq_25, getT4FlagIdx_eq_25]; exact sum_t4_sos_one m E 25 53 1 (by decide) T4FlagIdxTree_25 t4FlagIdx_25_lt PSD.Qfn_t4_25 PSD.Vfn_t4_25 PSD.Q_eq_VVT_t4_25 else
    if ht26 : t.val = 26 then rw [ht26]; simp only [getQt4_eq_26, getT4FlagIdx_eq_26]; exact sum_t4_sos_one m E 26 49 1 (by decide) T4FlagIdxTree_26 t4FlagIdx_26_lt PSD.Qfn_t4_26 PSD.Vfn_t4_26 PSD.Q_eq_VVT_t4_26 else
    if ht27 : t.val = 27 then rw [ht27]; simp only [getQt4_eq_27, getT4FlagIdx_eq_27]; exact sum_t4_sos_one m E 27 52 4 (by decide) T4FlagIdxTree_27 t4FlagIdx_27_lt PSD.Qfn_t4_27 PSD.Vfn_t4_27 PSD.Q_eq_VVT_t4_27 else
    if ht28 : t.val = 28 then rw [ht28]; simp only [getQt4_eq_28, getT4FlagIdx_eq_28]; exact sum_t4_sos_one m E 28 47 43 (by decide) T4FlagIdxTree_28 t4FlagIdx_28_lt PSD.Qfn_t4_28 PSD.Vfn_t4_28 PSD.Q_eq_VVT_t4_28 else
    if ht29 : t.val = 29 then rw [ht29]; simp only [getQt4_eq_29, getT4FlagIdx_eq_29]; exact sum_t4_sos_one m E 29 50 3 (by decide) T4FlagIdxTree_29 t4FlagIdx_29_lt PSD.Qfn_t4_29 PSD.Vfn_t4_29 PSD.Q_eq_VVT_t4_29 else
    if ht30 : t.val = 30 then rw [ht30]; simp only [getQt4_eq_30, getT4FlagIdx_eq_30]; exact sum_t4_sos_one m E 30 52 3 (by decide) T4FlagIdxTree_30 t4FlagIdx_30_lt PSD.Qfn_t4_30 PSD.Vfn_t4_30 PSD.Q_eq_VVT_t4_30 else
    have ht31 : t.val = 31 := by omega
    rw [ht31]; simp only [getQt4_eq_31, getT4FlagIdx_eq_31]; exact sum_t4_sos_one m E 31 48 2 (by decide) T4FlagIdxTree_31 t4FlagIdx_31_lt PSD.Qfn_t4_31 PSD.Vfn_t4_31 PSD.Q_eq_VVT_t4_31
  · exact sum_t4_sink_extra_one m d hm E hE h3 hreg hext 6 3
      (fun θ hc r hr => by
        have h := sink3_of_relCode4 E (Or.inl ((matchSig4_props (relCode4_lt E _ _ _ _) hc).2.1 rfl))
        fin_cases r <;> simp_all)
      T4FlagIdxTree_6 T4SinkY6Tree_6 g3Cone_6 (Nat.le_of_ble_eq_true hamgm_all.1.1.1.1.1)
  · exact sum_t4_sink_extra_one m d hm E hE h3 hreg hext 12 3
      (fun θ hc r hr => by
        have h := sink3_of_relCode4 E (Or.inr (Or.inl ((matchSig4_props (relCode4_lt E _ _ _ _) hc).2.2.1 rfl)))
        fin_cases r <;> simp_all)
      T4FlagIdxTree_12 T4SinkY6Tree_12 g3Cone_12 (Nat.le_of_ble_eq_true hamgm_all.1.1.1.1.2)
  · exact sum_t4_sink_extra_one m d hm E hE h3 hreg hext 22 3
      (fun θ hc r hr => by
        have h := sink3_of_relCode4 E (Or.inr (Or.inr (Or.inl ((matchSig4_props (relCode4_lt E _ _ _ _) hc).2.2.2.1 rfl))))
        fin_cases r <;> simp_all)
      T4FlagIdxTree_22 T4SinkY6Tree_22 g3Cone_22 (Nat.le_of_ble_eq_true hamgm_all.1.1.1.2)
  · exact sum_t4_sink_extra_one m d hm E hE h3 hreg hext 24 2
      (fun θ hc r hr => by
        have h := sink2_of_relCode4 E (Or.inl ((matchSig4_props (relCode4_lt E _ _ _ _) hc).2.2.2.2.1 rfl))
        fin_cases r <;> simp_all)
      T4FlagIdxTree_24 T4SinkY6Tree_24 g3Cone_24 (Nat.le_of_ble_eq_true hamgm_all.1.1.2)
  · exact sum_t4_sink_extra_one m d hm E hE h3 hreg hext 27 2
      (fun θ hc r hr => by
        have h := sink2_of_relCode4 E (Or.inr ((matchSig4_props (relCode4_lt E _ _ _ _) hc).2.2.2.2.2.1 rfl))
        fin_cases r <;> simp_all)
      T4FlagIdxTree_27 T4SinkY6Tree_27 g3Cone_27 (Nat.le_of_ble_eq_true hamgm_all.1.2)
  · exact sum_t4_sink_extra_one m d hm E hE h3 hreg hext 31 3
      (fun θ hc r hr => by
        have h := sink3_of_relCode4 E (Or.inr (Or.inr (Or.inr ((matchSig4_props (relCode4_lt E _ _ _ _) hc).2.2.2.2.2.2 rfl))))
        fin_cases r <;> simp_all)
      T4FlagIdxTree_31 T4SinkY6Tree_31 g3Cone_31 (Nat.le_of_ble_eq_true hamgm_all.2)

end T4Nonneg

end HknPort.CH96a
