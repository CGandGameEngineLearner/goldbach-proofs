import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.CertBridgeNonneg1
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

section EdgeExtraction

variable {X : Type*}

theorem edge_of_relTrit_eq_1 (E : X → X → Prop) [DecidableRel E] {a b : X}
    (h : relTrit E a b = 1) : E a b := by
  unfold relTrit pairTrit at h
  by_cases hab : E a b
  · exact hab
  · by_cases hba : E b a <;> simp [hab, hba] at h

theorem edge_of_relTrit_eq_2 (E : X → X → Prop) [DecidableRel E] {a b : X}
    (h : relTrit E a b = 2) : E b a := by
  unfold relTrit pairTrit at h
  by_cases hab : E a b <;> by_cases hba : E b a <;> simp [hab, hba] at h
  exact hba

theorem relCode3_trits (E : X → X → Prop) [DecidableRel E] (a b c : X) :
    relTrit E a b = relCode3 E a b c % 3 ∧
    relTrit E a c = (relCode3 E a b c / 3) % 3 ∧
    relTrit E b c = (relCode3 E a b c / 9) % 3 := by
  unfold relCode3
  have h1 : relTrit E a b < 3 := pairTrit_lt_three _ _
  have h2 : relTrit E a c < 3 := pairTrit_lt_three _ _
  have h3 : relTrit E b c < 3 := pairTrit_lt_three _ _
  omega

theorem relCode4_trits (E : X → X → Prop) [DecidableRel E] (a b c d : X) :
    relTrit E a b = relCode4 E a b c d % 3 ∧
    relTrit E a c = (relCode4 E a b c d / 3) % 3 ∧
    relTrit E a d = (relCode4 E a b c d / 9) % 3 ∧
    relTrit E b c = (relCode4 E a b c d / 27) % 3 ∧
    relTrit E b d = (relCode4 E a b c d / 81) % 3 ∧
    relTrit E c d = (relCode4 E a b c d / 243) % 3 := by
  unfold relCode4
  have h1 : relTrit E a b < 3 := pairTrit_lt_three _ _
  have h2 : relTrit E a c < 3 := pairTrit_lt_three _ _
  have h3 : relTrit E a d < 3 := pairTrit_lt_three _ _
  have h4 : relTrit E b c < 3 := pairTrit_lt_three _ _
  have h5 : relTrit E b d < 3 := pairTrit_lt_three _ _
  have h6 : relTrit E c d < 3 := pairTrit_lt_three _ _
  omega

theorem sink_of_relCode3_12 (E : X → X → Prop) [DecidableRel E] {a b c : X}
    (h : relCode3 E a b c = 12) : E a c ∧ E b c := by
  have ⟨_, h2, h3⟩ := relCode3_trits E a b c
  rw [h] at h2 h3
  exact ⟨edge_of_relTrit_eq_1 E h2, edge_of_relTrit_eq_1 E h3⟩

theorem sink_of_relCode3_13 (E : X → X → Prop) [DecidableRel E] {a b c : X}
    (h : relCode3 E a b c = 13) : E a c ∧ E b c := by
  have ⟨_, h2, h3⟩ := relCode3_trits E a b c
  rw [h] at h2 h3
  exact ⟨edge_of_relTrit_eq_1 E h2, edge_of_relTrit_eq_1 E h3⟩

theorem edges_of_relCode3_21 (E : X → X → Prop) [DecidableRel E] {a b c : X}
    (h : relCode3 E a b c = 21) : E a c ∧ E c b := by
  have ⟨_, h2, h3⟩ := relCode3_trits E a b c
  rw [h] at h2 h3
  exact ⟨edge_of_relTrit_eq_1 E h2, edge_of_relTrit_eq_2 E h3⟩

theorem edges_of_relCode3_24 (E : X → X → Prop) [DecidableRel E] {a b c : X}
    (h : relCode3 E a b c = 24) : E c a ∧ E c b := by
  have ⟨_, h2, h3⟩ := relCode3_trits E a b c
  rw [h] at h2 h3
  exact ⟨edge_of_relTrit_eq_2 E h2, edge_of_relTrit_eq_2 E h3⟩

theorem sink3_of_relCode4 (E : X → X → Prop) [DecidableRel E] {a b c d : X}
    (h : relCode4 E a b c d = 333 ∨ relCode4 E a b c d = 360 ∨
         relCode4 E a b c d = 363 ∨ relCode4 E a b c d = 364) :
    E a d ∧ E b d ∧ E c d := by
  have ⟨_, _, h3, _, h5, h6⟩ := relCode4_trits E a b c d
  rcases h with h | h | h | h <;> rw [h] at h3 h5 h6 <;>
    exact ⟨edge_of_relTrit_eq_1 E h3, edge_of_relTrit_eq_1 E h5, edge_of_relTrit_eq_1 E h6⟩

theorem sink2_of_relCode4 (E : X → X → Prop) [DecidableRel E] {a b c d : X}
    (h : relCode4 E a b c d = 687 ∨ relCode4 E a b c d = 696) :
    E a c ∧ E b c ∧ E d c := by
  have ⟨_, h2, _, h4, _, h6⟩ := relCode4_trits E a b c d
  rcases h with h | h <;> rw [h] at h2 h4 h6 <;>
    exact ⟨edge_of_relTrit_eq_1 E h2, edge_of_relTrit_eq_1 E h4, edge_of_relTrit_eq_2 E h6⟩

end EdgeExtraction

section WSOSNonneg

variable {X : Type*} [Fintype X]

private theorem sum_wsos_one
    (E : X → X → Prop) [DecidableRel E]
    (sigC M r : ℕ)
    (idxFn : Nat → Nat) (hidx : ∀ c, idxFn c < M)
    (Q : Nat → Nat → SVal) (V : Nat → Nat → SVal)
    (hQ : ∀ i j : Fin M, (Q i.val j.val).toInt = ∑ k : Fin r, (V i.val k.val).toInt * (V j.val k.val).toInt)
    (wFn : (Fin 3 → X) → X → ℤ)
    (hW : ∀ θ : Fin 3 → X, relCode3 E (θ 0) (θ 1) (θ 2) = sigC → 0 ≤ ∑ w : X, wFn θ w) :
    0 ≤ ∑ φ : Fin 6 → X,
      if relCode3 E (φ 0) (φ 1) (φ 2) = sigC then
        (Q (idxFn (relCode4_3 E (φ 0) (φ 1) (φ 2) (φ 3)))
           (idxFn (relCode4_3 E (φ 0) (φ 1) (φ 2) (φ 4)))).toInt *
          wFn (fun i : Fin 3 => φ ⟨i.val, by omega⟩) (φ 5)
      else 0 := by
  have hrew :
      (∑ φ : Fin 6 → X,
        if relCode3 E (φ 0) (φ 1) (φ 2) = sigC then
          (Q (idxFn (relCode4_3 E (φ 0) (φ 1) (φ 2) (φ 3)))
             (idxFn (relCode4_3 E (φ 0) (φ 1) (φ 2) (φ 4)))).toInt *
            wFn (fun i : Fin 3 => φ ⟨i.val, by omega⟩) (φ 5)
        else 0) =
      ∑ φ : Fin 6 → X,
        let θ : Fin 3 → X := fun i => φ (eIdx31.symm (Sum.inl (Sum.inl i)))
        let u1 : Fin 1 → X := fun i => φ (eIdx31.symm (Sum.inl (Sum.inr i)))
        let u2 : Fin 1 → X := fun i => φ (eIdx31.symm (Sum.inr (Sum.inl i)))
        let w : X := φ (eIdx31.symm (Sum.inr (Sum.inr 0)))
        (if relCode3 E (θ 0) (θ 1) (θ 2) = sigC then wFn θ w else 0) *
          ∑ k : Fin r,
            (V (idxFn (relCode4_3 E (θ 0) (θ 1) (θ 2) (u1 0))) k.val).toInt *
            (V (idxFn (relCode4_3 E (θ 0) (θ 1) (θ 2) (u2 0))) k.val).toInt := by
    refine Finset.sum_congr rfl fun φ _ => ?_
    have hθ : (fun i : Fin 3 => φ (eIdx31.symm (Sum.inl (Sum.inl i)))) = (fun i : Fin 3 => φ ⟨i.val, by omega⟩) := by
      funext i; fin_cases i <;> rfl
    change (if relCode3 E (φ 0) (φ 1) (φ 2) = sigC then _ else 0) =
      (if relCode3 E (φ 0) (φ 1) (φ 2) = sigC then wFn (fun i : Fin 3 => φ (eIdx31.symm (Sum.inl (Sum.inl i)))) (φ 5) else 0) * _
    by_cases hc : relCode3 E (φ 0) (φ 1) (φ 2) = sigC
    · simp only [hc, ↓reduceIte, hθ]
      rw [mul_comm]
      congr 1
      exact hQ ⟨_, hidx _⟩ ⟨_, hidx _⟩
    · simp [hc]
  rw [hrew]
  refine sum_wsos_weighted_nonneg eIdx31
    (fun θ w => if relCode3 E (θ 0) (θ 1) (θ 2) = sigC then wFn θ w else 0)
    (fun θ => ?_)
    (fun θ u => ⟨idxFn (relCode4_3 E (θ 0) (θ 1) (θ 2) (u 0)), hidx _⟩)
    (fun i k => (V i.val k.val).toInt)
  by_cases hc : relCode3 E (θ 0) (θ 1) (θ 2) = sigC
  · simp only [hc, ↓reduceIte]; exact hW θ hc
  · simp [hc]

 
theorem sum_rawWSOS_nonneg (m d : ℕ) (hm : Fintype.card X = m)
    (E : X → X → Prop) [DecidableRel E]
    (hE : ∀ u v, E u v → ¬ E v u)
    (h3 : ∀ u v w, E u v → E v w → ¬ E w u)
    (hreg : ∀ x : X, (Finset.univ.filter (fun y => E x y)).card = d)
    (hext : ∀ Y : Finset X, Y.Nonempty → ∃ x ∈ Y, m * (Y.filter (fun y => E x y)).card ≤ d * Y.card) :
    0 ≤ ∑ φ : Fin 6 → X, rawWSOS m d (pullback E φ) := by
  have hlt2 : ∀ c, R8Tree.get2 0 T3FlagIdxTree_2 c < 22 := fun c =>
    Nat.le_of_ble_eq_true (R8Tree.get2_ok (by decide) t3FlagIdx_2_lt c)
  have hlt3 : ∀ c, R8Tree.get2 0 T3FlagIdxTree_3 c < 21 := fun c =>
    Nat.le_of_ble_eq_true (R8Tree.get2_ok (by decide) t3FlagIdx_3_lt c)
  have hlt4 : ∀ c, R8Tree.get2 0 T3FlagIdxTree_4 c < 22 := fun c =>
    Nat.le_of_ble_eq_true (R8Tree.get2_ok (by decide) t3FlagIdx_4_lt c)
  have hlt5 : ∀ c, R8Tree.get2 0 T3FlagIdxTree_5 c < 20 := fun c =>
    Nat.le_of_ble_eq_true (R8Tree.get2_ok (by decide) t3FlagIdx_5_lt c)
  let sw3 (θ : Fin 3 → X) (w : X) : ℤ :=
    sinkWeight m d (decide (E w (θ 0)) || decide (E w (θ 1)) || decide (E w (θ 2)))
      (decide (E (θ 0) w) && decide (E (θ 1) w) && decide (E (θ 2) w))
  let sw02 (θ : Fin 3 → X) (w : X) : ℤ :=
    sinkWeight m d (decide (E w (θ 0)) || decide (E w (θ 2))) (decide (E (θ 0) w) && decide (E (θ 2) w))
  let sw21 (θ : Fin 3 → X) (w : X) : ℤ :=
    sinkWeight m d (decide (E w (θ 2)) || decide (E w (θ 1))) (decide (E (θ 2) w) && decide (E (θ 1) w))
  let sw20 (θ : Fin 3 → X) (w : X) : ℤ :=
    sinkWeight m d (decide (E w (θ 2)) || decide (E w (θ 0))) (decide (E (θ 2) w) && decide (E (θ 0) w))
  have hsw3_nn : ∀ θ : Fin 3 → X, E (θ 0) (θ 2) → E (θ 1) (θ 2) → 0 ≤ ∑ w : X, sw3 θ w := by
    intro θ h02 h12
    simp_rw [sw3, sinkWeight_eq_3]
    refine sink_sum_nonneg_at m d hm E hE h3 hreg hext ![θ 0, θ 1, θ 2] 2 ?_
    intro r hr; fin_cases r <;> simp_all
  have hsw2_nn : ∀ (u v : X), (E u v ∨ E v u) →
      0 ≤ ∑ w : X, sinkWeight m d (decide (E w u) || decide (E w v)) (decide (E u w) && decide (E v w)) := by
    intro u v huv
    simp_rw [sinkWeight_eq_2]
    rcases huv with h1 | h2
    · refine sink_sum_nonneg_at m d hm E hE h3 hreg hext ![u, v] 1 ?_
      intro r hr; fin_cases r <;> simp_all
    · refine sink_sum_nonneg_at m d hm E hE h3 hreg hext ![u, v] 0 ?_
      intro r hr; fin_cases r <;> simp_all
  
  have hsplit :
      (∑ φ : Fin 6 → X, rawWSOS m d (pullback E φ)) =
      (∑ φ : Fin 6 → X, if relCode3 E (φ 0) (φ 1) (φ 2) = 12 then
        (PSD.Qfn_wsos_t3_2_fsig (R8Tree.get2 0 T3FlagIdxTree_2 (relCode4_3 E (φ 0) (φ 1) (φ 2) (φ 3)))
          (R8Tree.get2 0 T3FlagIdxTree_2 (relCode4_3 E (φ 0) (φ 1) (φ 2) (φ 4)))).toInt * sw3 (fun i : Fin 3 => φ ⟨i.val, by omega⟩) (φ 5) else 0) +
      (∑ φ : Fin 6 → X, if relCode3 E (φ 0) (φ 1) (φ 2) = 12 then
        (PSD.Qfn_wsos_t3_2_fbeta_0to2 (R8Tree.get2 0 T3FlagIdxTree_2 (relCode4_3 E (φ 0) (φ 1) (φ 2) (φ 3)))
          (R8Tree.get2 0 T3FlagIdxTree_2 (relCode4_3 E (φ 0) (φ 1) (φ 2) (φ 4)))).toInt * sw02 (fun i : Fin 3 => φ ⟨i.val, by omega⟩) (φ 5) else 0) +
      (∑ φ : Fin 6 → X, if relCode3 E (φ 0) (φ 1) (φ 2) = 21 then
        (PSD.Qfn_wsos_t3_3_fbeta_0to2 (R8Tree.get2 0 T3FlagIdxTree_3 (relCode4_3 E (φ 0) (φ 1) (φ 2) (φ 3)))
          (R8Tree.get2 0 T3FlagIdxTree_3 (relCode4_3 E (φ 0) (φ 1) (φ 2) (φ 4)))).toInt * sw02 (fun i : Fin 3 => φ ⟨i.val, by omega⟩) (φ 5) else 0) +
      (∑ φ : Fin 6 → X, if relCode3 E (φ 0) (φ 1) (φ 2) = 21 then
        (PSD.Qfn_wsos_t3_3_fbeta_2to1 (R8Tree.get2 0 T3FlagIdxTree_3 (relCode4_3 E (φ 0) (φ 1) (φ 2) (φ 3)))
          (R8Tree.get2 0 T3FlagIdxTree_3 (relCode4_3 E (φ 0) (φ 1) (φ 2) (φ 4)))).toInt * sw21 (fun i : Fin 3 => φ ⟨i.val, by omega⟩) (φ 5) else 0) +
      (∑ φ : Fin 6 → X, if relCode3 E (φ 0) (φ 1) (φ 2) = 24 then
        (PSD.Qfn_wsos_t3_4_fbeta_2to0 (R8Tree.get2 0 T3FlagIdxTree_4 (relCode4_3 E (φ 0) (φ 1) (φ 2) (φ 3)))
          (R8Tree.get2 0 T3FlagIdxTree_4 (relCode4_3 E (φ 0) (φ 1) (φ 2) (φ 4)))).toInt * sw20 (fun i : Fin 3 => φ ⟨i.val, by omega⟩) (φ 5) else 0) +
      (∑ φ : Fin 6 → X, if relCode3 E (φ 0) (φ 1) (φ 2) = 13 then
        (PSD.Qfn_wsos_t3_5_fsig (R8Tree.get2 0 T3FlagIdxTree_5 (relCode4_3 E (φ 0) (φ 1) (φ 2) (φ 3)))
          (R8Tree.get2 0 T3FlagIdxTree_5 (relCode4_3 E (φ 0) (φ 1) (φ 2) (φ 4)))).toInt * sw3 (fun i : Fin 3 => φ ⟨i.val, by omega⟩) (φ 5) else 0) +
      (∑ φ : Fin 6 → X, if relCode3 E (φ 0) (φ 1) (φ 2) = 13 then
        (PSD.Qfn_wsos_t3_5_fbeta_0to2 (R8Tree.get2 0 T3FlagIdxTree_5 (relCode4_3 E (φ 0) (φ 1) (φ 2) (φ 3)))
          (R8Tree.get2 0 T3FlagIdxTree_5 (relCode4_3 E (φ 0) (φ 1) (φ 2) (φ 4)))).toInt * sw02 (fun i : Fin 3 => φ ⟨i.val, by omega⟩) (φ 5) else 0) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun φ _ => ?_
    unfold rawWSOS
    have hc0 : (G6.ofRel (pullback E φ)).code3 0 1 2 = relCode3 E (φ 0) (φ 1) (φ 2) := ofRel_pullback_code3 E φ 0 1 2
    have hc3 : (G6.ofRel (pullback E φ)).code4_3 0 1 2 3 = relCode4_3 E (φ 0) (φ 1) (φ 2) (φ 3) := ofRel_pullback_code4_3 E φ 0 1 2 3
    have hc4 : (G6.ofRel (pullback E φ)).code4_3 0 1 2 4 = relCode4_3 E (φ 0) (φ 1) (φ 2) (φ 4) := ofRel_pullback_code4_3 E φ 0 1 2 4
    dsimp only [sw3, sw02, sw21, sw20]; rw [hc0, hc3, hc4]; unfold pullback
    by_cases h12 : relCode3 E (φ 0) (φ 1) (φ 2) = 12
    · simp [h12]
    · by_cases h21 : relCode3 E (φ 0) (φ 1) (φ 2) = 21
      · simp [h21]
      · by_cases h24 : relCode3 E (φ 0) (φ 1) (φ 2) = 24
        · simp [h24]
        · by_cases h13 : relCode3 E (φ 0) (φ 1) (φ 2) = 13
          · simp [h13]
          · simp [h12, h21, h24, h13]
  rw [hsplit]
  repeat' refine add_nonneg ?_ ?_
  · exact sum_wsos_one E 12 22 5 (R8Tree.get2 0 T3FlagIdxTree_2) hlt2
      PSD.Qfn_wsos_t3_2_fsig PSD.Vfn_wsos_t3_2_fsig PSD.Q_eq_VVT_wsos_t3_2_fsig sw3
      (fun θ hc => let ⟨h02, h12⟩ := sink_of_relCode3_12 E hc; hsw3_nn θ h02 h12)
  · exact sum_wsos_one E 12 22 4 (R8Tree.get2 0 T3FlagIdxTree_2) hlt2
      PSD.Qfn_wsos_t3_2_fbeta_0to2 PSD.Vfn_wsos_t3_2_fbeta_0to2 PSD.Q_eq_VVT_wsos_t3_2_fbeta_0to2 sw02
      (fun θ hc => hsw2_nn (θ 0) (θ 2) (Or.inl (sink_of_relCode3_12 E hc).1))
  · exact sum_wsos_one E 21 21 8 (R8Tree.get2 0 T3FlagIdxTree_3) hlt3
      PSD.Qfn_wsos_t3_3_fbeta_0to2 PSD.Vfn_wsos_t3_3_fbeta_0to2 PSD.Q_eq_VVT_wsos_t3_3_fbeta_0to2 sw02
      (fun θ hc => hsw2_nn (θ 0) (θ 2) (Or.inl (edges_of_relCode3_21 E hc).1))
  · exact sum_wsos_one E 21 21 17 (R8Tree.get2 0 T3FlagIdxTree_3) hlt3
      PSD.Qfn_wsos_t3_3_fbeta_2to1 PSD.Vfn_wsos_t3_3_fbeta_2to1 PSD.Q_eq_VVT_wsos_t3_3_fbeta_2to1 sw21
      (fun θ hc => hsw2_nn (θ 2) (θ 1) (Or.inl (edges_of_relCode3_21 E hc).2))
  · exact sum_wsos_one E 24 22 4 (R8Tree.get2 0 T3FlagIdxTree_4) hlt4
      PSD.Qfn_wsos_t3_4_fbeta_2to0 PSD.Vfn_wsos_t3_4_fbeta_2to0 PSD.Q_eq_VVT_wsos_t3_4_fbeta_2to0 sw20
      (fun θ hc => hsw2_nn (θ 2) (θ 0) (Or.inl (edges_of_relCode3_24 E hc).1))
  · exact sum_wsos_one E 13 20 2 (R8Tree.get2 0 T3FlagIdxTree_5) hlt5
      PSD.Qfn_wsos_t3_5_fsig PSD.Vfn_wsos_t3_5_fsig PSD.Q_eq_VVT_wsos_t3_5_fsig sw3
      (fun θ hc => let ⟨h02, h12⟩ := sink_of_relCode3_13 E hc; hsw3_nn θ h02 h12)
  · exact sum_wsos_one E 13 20 4 (R8Tree.get2 0 T3FlagIdxTree_5) hlt5
      PSD.Qfn_wsos_t3_5_fbeta_0to2 PSD.Vfn_wsos_t3_5_fbeta_0to2 PSD.Q_eq_VVT_wsos_t3_5_fbeta_0to2 sw02
      (fun θ hc => hsw2_nn (θ 0) (θ 2) (Or.inl (sink_of_relCode3_13 E hc).1))

end WSOSNonneg

end HknPort.CH96a
