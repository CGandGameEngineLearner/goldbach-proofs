import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.CertBridgeNonnegT4
import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.CertData.F5Check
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

section F5CheckAgg

 
theorem checkF5TablesRange_sound {lo n : Nat} (h : checkF5TablesRange lo n = true) :
    ∀ h5, lo ≤ h5 → h5 < lo + n → checkF5TablesOne h5 = true := by
  induction n generalizing lo with
  | zero => intro h5 h1 h2; omega
  | succ k ih =>
    unfold checkF5TablesRange at h
    simp only [checkF5TablesRange.go, Bool.and_eq_true] at h
    intro h5 h1 h2
    by_cases heq : h5 = lo
    · subst heq; exact h.1
    · exact ih h.2 h5 (by omega) (by omega)

 
theorem f5_tables_ok_all (h5 : Fin 317) : checkF5TablesOne h5.val = true := by
  if h0 : h5.val < 20 then exact checkF5TablesRange_sound f5_tables_ok_0 h5.val (by omega) h0 else
  if h1 : h5.val < 39 then exact checkF5TablesRange_sound f5_tables_ok_20 h5.val (by omega) h1 else
  if h2 : h5.val < 59 then exact checkF5TablesRange_sound f5_tables_ok_39 h5.val (by omega) h2 else
  if h3 : h5.val < 79 then exact checkF5TablesRange_sound f5_tables_ok_59 h5.val (by omega) h3 else
  if h4 : h5.val < 99 then exact checkF5TablesRange_sound f5_tables_ok_79 h5.val (by omega) h4 else
  if h5' : h5.val < 118 then exact checkF5TablesRange_sound f5_tables_ok_99 h5.val (by omega) h5' else
  if h6 : h5.val < 138 then exact checkF5TablesRange_sound f5_tables_ok_118 h5.val (by omega) h6 else
  if h7 : h5.val < 158 then exact checkF5TablesRange_sound f5_tables_ok_138 h5.val (by omega) h7 else
  if h8 : h5.val < 178 then exact checkF5TablesRange_sound f5_tables_ok_158 h5.val (by omega) h8 else
  if h9 : h5.val < 198 then exact checkF5TablesRange_sound f5_tables_ok_178 h5.val (by omega) h9 else
  if h10 : h5.val < 218 then exact checkF5TablesRange_sound f5_tables_ok_198 h5.val (by omega) h10 else
  if h11 : h5.val < 237 then exact checkF5TablesRange_sound f5_tables_ok_218 h5.val (by omega) h11 else
  if h12 : h5.val < 257 then exact checkF5TablesRange_sound f5_tables_ok_237 h5.val (by omega) h12 else
  if h13 : h5.val < 277 then exact checkF5TablesRange_sound f5_tables_ok_257 h5.val (by omega) h13 else
  if h14 : h5.val < 297 then exact checkF5TablesRange_sound f5_tables_ok_277 h5.val (by omega) h14 else
  exact checkF5TablesRange_sound f5_tables_ok_297 h5.val (by omega) h5.isLt

private theorem lookupF5Beta_mem_of_ne_zero {l : List (Nat × Nat × Nat)} {r0 r1 : Nat}
    (h : lookupF5Beta l r0 r1 ≠ 0) : ∃ yv, (r0, r1, yv) ∈ l := by
  induction l with
  | nil => simp [lookupF5Beta] at h
  | cons x xs ih =>
    rcases x with ⟨a, b, yv⟩
    unfold lookupF5Beta at h
    by_cases hab : (a == r0 && b == r1) = true
    · simp only [hab, ↓reduceIte] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at hab
      rcases hab with ⟨rfl, rfl⟩
      exact ⟨yv, List.Mem.head _⟩
    · simp only [hab, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨y', hy'⟩ := ih h
      exact ⟨y', List.Mem.tail _ hy'⟩

private theorem lookupF5T3_mem_of_ne_zero {l : List (Nat × Nat × Nat × Nat × Nat × Bool)} {r0 r1 r2 : Nat}
    (h : (lookupF5T3 l r0 r1 r2).2.1 ≠ 0) : ∃ t yv ic, (t, r0, r1, r2, yv, ic) ∈ l := by
  induction l with
  | nil => simp [lookupF5T3] at h
  | cons x xs ih =>
    rcases x with ⟨t, a, b, c, yv, ic⟩
    unfold lookupF5T3 at h
    by_cases hab : (a == r0 && b == r1 && c == r2) = true
    · simp only [hab, ↓reduceIte] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at hab
      rcases hab with ⟨⟨rfl, rfl⟩, rfl⟩
      exact ⟨t, yv, ic, List.Mem.head _⟩
    · simp only [hab, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨t', y', ic', hy'⟩ := ih h
      exact ⟨t', y', ic', List.Mem.tail _ hy'⟩

 
theorem wBeta5_edge_of_ne_zero (G : Fin 5 → Fin 5 → Bool) (h : wBeta5 G ≠ 0) : G 1 0 = true := by
  unfold wBeta5 f5Rep at h
  by_cases hex : ∃ h5 : Fin 317, ∃ τ : Equiv.Perm (Fin 5),
      ∀ u v : Fin 5, G u v = (getF5G h5.val).toRel (τ u).castSucc (τ v).castSucc
  · simp only [hex, ↓reduceDIte] at h
    let h5 := Classical.choose hex
    let τ := Classical.choose (Classical.choose_spec hex)
    have hspec : ∀ u v : Fin 5, G u v = (getF5G h5.val).toRel (τ u).castSucc (τ v).castSucc :=
      Classical.choose_spec (Classical.choose_spec hex)
    obtain ⟨yv, hmem⟩ := lookupF5Beta_mem_of_ne_zero h
    have hok := f5_tables_ok_all h5
    unfold checkF5TablesOne at hok
    simp only [Bool.and_eq_true] at hok
    have hbeta := List.all_eq_true.mp hok.1.1.1.1.2.1 _ hmem
    simp only [Bool.and_eq_true] at hbeta
    rw [hspec 1 0]
    exact hbeta.2
  · simp [hex] at h

 
theorem wT3_5_sink_of_ne_zero (G : Fin 5 → Fin 5 → Bool) (h : wT3_5 G ≠ 0) :
    G 0 2 = true ∧ G 1 2 = true := by
  unfold wT3_5 f5Rep at h
  by_cases hex : ∃ h5 : Fin 317, ∃ τ : Equiv.Perm (Fin 5),
      ∀ u v : Fin 5, G u v = (getF5G h5.val).toRel (τ u).castSucc (τ v).castSucc
  · simp only [hex, ↓reduceDIte] at h
    let h5 := Classical.choose hex
    let τ := Classical.choose (Classical.choose_spec hex)
    have hspec : ∀ u v : Fin 5, G u v = (getF5G h5.val).toRel (τ u).castSucc (τ v).castSucc :=
      Classical.choose_spec (Classical.choose_spec hex)
    obtain ⟨t, yv, ic, hmem⟩ := lookupF5T3_mem_of_ne_zero h
    have hok := f5_tables_ok_all h5
    unfold checkF5TablesOne at hok
    simp only [Bool.and_eq_true] at hok
    have ht3 := List.all_eq_true.mp hok.1.1.1.2.1 _ hmem
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ht3
    have hcode := ht3.1.2
    have ht25 := ht3.1.1.2
    rw [hspec 0 2, hspec 1 2]
    rcases ht25 with rfl | rfl
    · exact code3_12_edges (getF5G h5.val) (τ 0).val (τ 1).val (τ 2).val hcode
    · exact code3_13_edges (getF5G h5.val) (τ 0).val (τ 1).val (τ 2).val hcode
  · simp [hex] at h

end F5CheckAgg

section Piece2Nonneg

variable {X : Type*} [Fintype X]

 
def eSplit51 : (Fin 6 → X) ≃ (Fin 5 → X) × X where
  toFun φ := (fun i => φ i.castSucc, φ 5)
  invFun p := Fin.snoc p.1 p.2
  left_inv φ := by
    funext i
    cases i using Fin.lastCases with
    | last => simp [Fin.snoc]
    | cast j => simp [Fin.snoc]
  right_inv p := by
    rcases p with ⟨f, y⟩
    apply Prod.ext
    · funext i; simp [Fin.snoc]
    · simp [Fin.snoc]

omit [Fintype X] in
theorem sinkWeight_eq_1 (m d : ℕ) (E : X → X → Prop) [DecidableRel E] (u y : X) :
    sinkWeight m d (decide (E y u)) (decide (E u y)) =
      (if isS2 E ![u] y then (m : ℤ) else 0) - (if ¬ isF0 E ![u] y then (d : ℤ) else 0) := by
  unfold sinkWeight isS2 isF0
  have h1 : (∀ r : Fin 1, E (![u] r) y) ↔ E u y :=
    ⟨fun h => h 0, fun h r => by fin_cases r; exact h⟩
  have h2 : (∀ r : Fin 1, ¬ E y (![u] r)) ↔ ¬ E y u :=
    ⟨fun h => h 0, fun h r => by fin_cases r; exact h⟩
  simp only [h1, h2]
  by_cases hyu : E y u <;> by_cases huy : E u y <;> simp [hyu, huy]

 
theorem sum_rawF5Edge6_nonneg (m d : ℕ) (hm : Fintype.card X = m)
    (E : X → X → Prop) [DecidableRel E]
    (hE : ∀ u v, E u v → ¬ E v u)
    (h3 : ∀ u v w, E u v → E v w → ¬ E w u)
    (hreg : ∀ x : X, (Finset.univ.filter (fun y => E x y)).card = d)
    (hext : ∀ Y : Finset X, Y.Nonempty → ∃ x ∈ Y, m * (Y.filter (fun y => E x y)).card ≤ d * Y.card) :
    0 ≤ ∑ φ : Fin 6 → X, rawF5Edge6 m d (pullback E φ) := by
  have hraw : ∀ φ : Fin 6 → X, rawF5Edge6 m d (pullback E φ) =
      (wLam5 (fun u v : Fin 5 => pullback E φ u.castSucc v.castSucc)).1.toInt *
        ((if pullback E φ 0 5 = true then (m : ℤ) else 0) - (d : ℤ)) +
      ((wLam5 (fun u v : Fin 5 => pullback E φ u.castSucc v.castSucc)).2 : ℤ) *
        sinkWeight m d (pullback E φ 5 0) (pullback E φ 0 5) +
      ((wBeta5 (fun u v : Fin 5 => pullback E φ u.castSucc v.castSucc)) : ℤ) *
        sinkWeight m d (pullback E φ 5 0 || pullback E φ 5 1) (pullback E φ 0 5 && pullback E φ 1 5) +
      ((wT3_5 (fun u v : Fin 5 => pullback E φ u.castSucc v.castSucc)) : ℤ) *
        sinkWeight m d (pullback E φ 5 0 || pullback E φ 5 1 || pullback E φ 5 2)
          (pullback E φ 0 5 && pullback E φ 1 5 && pullback E φ 2 5) +
      (if (pullback E φ 1 0 && pullback E φ 2 0 && pullback E φ 3 0 && pullback E φ 4 0) = true then
        (((R8Tree.get4 (0 : Nat) YP5CodeTree ((G6.ofRel (pullback E φ)).code4 1 2 3 4) : Nat) : ℤ) *
          sinkWeight m d
            (pullback E φ 5 0 || pullback E φ 5 1 || pullback E φ 5 2 || pullback E φ 5 3 || pullback E φ 5 4)
            (pullback E φ 0 5 && pullback E φ 1 5 && pullback E φ 2 5 && pullback E φ 3 5 && pullback E φ 4 5))
      else 0) := fun φ => by unfold rawF5Edge6; rcases h : wLam5 (fun u v : Fin 5 => pullback E φ u.castSucc v.castSucc) with ⟨bv, yLam⟩; dsimp only; rw [h]
  simp_rw [hraw]
  simp only [Finset.sum_add_distrib]
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_
  · 
    have hz := sum_outReg_eq_zero m d hm E hreg
      (fun f : Fin 5 → X => (wLam5 (pullback E f)).1.toInt)
    have hcongr :
        (∑ φ : Fin 6 → X, (wLam5 (fun u v : Fin 5 => pullback E φ u.castSucc v.castSucc)).1.toInt *
          ((if pullback E φ 0 5 = true then (m : ℤ) else 0) - (d : ℤ))) =
        (∑ φ : Fin 6 → X, (wLam5 (pullback E (fun i : Fin 5 => φ i.castSucc))).1.toInt *
          ((if E (φ 0) (φ 5) then (m : ℤ) else 0) - (d : ℤ))) := by
      refine Finset.sum_congr rfl fun φ _ => ?_
      simp only [pullback, decide_eq_true_eq]; rfl
    rw [hcongr, hz]
  · 
    have hrew : (∑ φ : Fin 6 → X, ((wLam5 (fun u v : Fin 5 => pullback E φ u.castSucc v.castSucc)).2 : ℤ) *
        sinkWeight m d (pullback E φ 5 0) (pullback E φ 0 5)) =
        ∑ p : (Fin 5 → X) × X, ((wLam5 (pullback E p.1)).2 : ℤ) *
          sinkWeight m d (decide (E p.2 (p.1 0))) (decide (E (p.1 0) p.2)) :=
      Fintype.sum_equiv eSplit51 _ _ (fun _ => rfl)
    rw [hrew, Fintype.sum_prod_type]
    refine Finset.sum_nonneg fun f _ => ?_
    dsimp only
    rw [← Finset.mul_sum]
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    simp_rw [sinkWeight_eq_1]
    exact sink_sum_nonneg m d hm E hE h3 hreg hext ![f 0] (fun r hr => by fin_cases r; exact absurd rfl hr)
  · 
    have hrew : (∑ φ : Fin 6 → X, ((wBeta5 (fun u v : Fin 5 => pullback E φ u.castSucc v.castSucc)) : ℤ) *
        sinkWeight m d (pullback E φ 5 0 || pullback E φ 5 1) (pullback E φ 0 5 && pullback E φ 1 5)) =
        ∑ p : (Fin 5 → X) × X, ((wBeta5 (pullback E p.1)) : ℤ) *
          sinkWeight m d (decide (E p.2 (p.1 0)) || decide (E p.2 (p.1 1)))
            (decide (E (p.1 0) p.2) && decide (E (p.1 1) p.2)) :=
      Fintype.sum_equiv eSplit51 _ _ (fun _ => rfl)
    rw [hrew, Fintype.sum_prod_type]
    refine Finset.sum_nonneg fun f _ => ?_
    dsimp only
    by_cases h0 : wBeta5 (pullback E f) = 0
    · simp [h0]
    · have h10 : E (f 1) (f 0) := by
        have hb := wBeta5_edge_of_ne_zero (pullback E f) h0
        simpa [pullback] using hb
      rw [← Finset.mul_sum]
      refine mul_nonneg (Nat.cast_nonneg _) ?_
      simp_rw [sinkWeight_eq_2]
      refine sink_sum_nonneg m d hm E hE h3 hreg hext ![f 0, f 1] ?_
      intro r hr; fin_cases r
      · exact absurd rfl hr
      · exact h10
  · 
    have hrew : (∑ φ : Fin 6 → X, ((wT3_5 (fun u v : Fin 5 => pullback E φ u.castSucc v.castSucc)) : ℤ) *
        sinkWeight m d (pullback E φ 5 0 || pullback E φ 5 1 || pullback E φ 5 2)
          (pullback E φ 0 5 && pullback E φ 1 5 && pullback E φ 2 5)) =
        ∑ p : (Fin 5 → X) × X, ((wT3_5 (pullback E p.1)) : ℤ) *
          sinkWeight m d (decide (E p.2 (p.1 0)) || decide (E p.2 (p.1 1)) || decide (E p.2 (p.1 2)))
            (decide (E (p.1 0) p.2) && decide (E (p.1 1) p.2) && decide (E (p.1 2) p.2)) :=
      Fintype.sum_equiv eSplit51 _ _ (fun _ => rfl)
    rw [hrew, Fintype.sum_prod_type]
    refine Finset.sum_nonneg fun f _ => ?_
    dsimp only
    by_cases h0 : wT3_5 (pullback E f) = 0
    · simp [h0]
    · have ⟨h02, h12⟩ := wT3_5_sink_of_ne_zero (pullback E f) h0
      simp only [pullback, decide_eq_true_eq] at h02 h12
      rw [← Finset.mul_sum]
      refine mul_nonneg (Nat.cast_nonneg _) ?_
      simp_rw [sinkWeight_eq_3]
      refine sink_sum_nonneg_at m d hm E hE h3 hreg hext ![f 0, f 1, f 2] 2 ?_
      intro r hr; fin_cases r
      · exact h02
      · exact h12
      · exact absurd rfl hr
  · 
    have hrew :
        (∑ φ : Fin 6 → X,
          if (pullback E φ 1 0 && pullback E φ 2 0 && pullback E φ 3 0 && pullback E φ 4 0) = true then
            (((R8Tree.get4 (0 : Nat) YP5CodeTree ((G6.ofRel (pullback E φ)).code4 1 2 3 4) : Nat) : ℤ) *
              sinkWeight m d
                (pullback E φ 5 0 || pullback E φ 5 1 || pullback E φ 5 2 || pullback E φ 5 3 || pullback E φ 5 4)
                (pullback E φ 0 5 && pullback E φ 1 5 && pullback E φ 2 5 && pullback E φ 3 5 && pullback E φ 4 5))
          else 0) =
        ∑ p : (Fin 5 → X) × X,
          if E (p.1 1) (p.1 0) ∧ E (p.1 2) (p.1 0) ∧ E (p.1 3) (p.1 0) ∧ E (p.1 4) (p.1 0) then
            (((R8Tree.get4 (0 : Nat) YP5CodeTree (relCode4 E (p.1 1) (p.1 2) (p.1 3) (p.1 4)) : Nat) : ℤ) *
              sinkWeight m d
                (decide (E p.2 (p.1 0)) || decide (E p.2 (p.1 1)) || decide (E p.2 (p.1 2)) || decide (E p.2 (p.1 3)) || decide (E p.2 (p.1 4)))
                (decide (E (p.1 0) p.2) && decide (E (p.1 1) p.2) && decide (E (p.1 2) p.2) && decide (E (p.1 3) p.2) && decide (E (p.1 4) p.2)))
          else 0 := by
      refine Fintype.sum_equiv eSplit51 _ _ fun φ => ?_
      have hc4 : (G6.ofRel (pullback E φ)).code4 1 2 3 4 = relCode4 E (φ 1) (φ 2) (φ 3) (φ 4) := ofRel_pullback_code4 E φ 1 2 3 4
      have hiff : ((pullback E φ 1 0 && pullback E φ 2 0 && pullback E φ 3 0 && pullback E φ 4 0) = true) ↔
          (E (φ 1) (φ 0) ∧ E (φ 2) (φ 0) ∧ E (φ 3) (φ 0) ∧ E (φ 4) (φ 0)) := by
        simp only [pullback, Bool.and_eq_true, decide_eq_true_eq]; tauto
      dsimp only [eSplit51]; refine if_congr hiff ?_ rfl; rw [hc4]; rfl
    rw [hrew, Fintype.sum_prod_type]
    refine Finset.sum_nonneg fun f _ => ?_
    dsimp only
    by_cases hs : E (f 1) (f 0) ∧ E (f 2) (f 0) ∧ E (f 3) (f 0) ∧ E (f 4) (f 0)
    · simp only [ite_eq_left hs]
      rw [← Finset.mul_sum]
      refine mul_nonneg (Nat.cast_nonneg _) ?_
      simp_rw [sinkWeight_eq_5]
      refine sink_sum_nonneg m d hm E hE h3 hreg hext ![f 0, f 1, f 2, f 3, f 4] ?_
      intro r hr; fin_cases r
      · exact absurd rfl hr
      · exact hs.1
      · exact hs.2.1
      · exact hs.2.2.1
      · exact hs.2.2.2
    · simp only [ite_eq_right hs, Finset.sum_const_zero, le_refl]

end Piece2Nonneg

end HknPort.CH96a
