import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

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

private lemma C96_set_bddAbove :
    BddAbove {r : ℝ | ∃ (n : ℕ) (E : Fin n → Fin n → Prop), 0 < n ∧
      (∀ u v, E u v → ¬ E v u) ∧ (¬ ∃ u v w, E u v ∧ E v w ∧ E w u) ∧
      r = (minOutDegree E : ℝ) / (n : ℝ)} := by
  refine ⟨1, ?_⟩
  rintro r ⟨n, E, hn, _, _, rfl⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [div_le_one hn_pos]
  have hv0 : Fin n := ⟨0, hn⟩
  have hle : minOutDegree E ≤ {w : Fin n | E hv0 w}.ncard :=
    ciInf_le (OrderBot.bddBelow _) hv0
  have hcard : {w : Fin n | E hv0 w}.ncard ≤ n := by
    calc {w : Fin n | E hv0 w}.ncard
        ≤ (Set.univ : Set (Fin n)).ncard := Set.ncard_le_ncard (Set.subset_univ _)
      _ = n := by simp [Set.ncard_univ, Nat.card_eq_fintype_card]
  exact_mod_cast hle.trans hcard

theorem C96_le_of_finite {c : ℝ}
    (h : ∀ (n : ℕ), 0 < n → ∀ (E : Fin n → Fin n → Prop),
      (∀ u v, E u v → ¬ E v u) →
      (∀ v, c * (n : ℝ) ≤ ({w : Fin n | E v w}.ncard : ℝ)) →
      ∃ u v w, E u v ∧ E v w ∧ E w u) :
    C96 ≤ c := by
  have hne : {r : ℝ | ∃ (n : ℕ) (E : Fin n → Fin n → Prop), 0 < n ∧
      (∀ u v, E u v → ¬ E v u) ∧ (¬ ∃ u v w, E u v ∧ E v w ∧ E w u) ∧
      r = (minOutDegree E : ℝ) / (n : ℝ)}.Nonempty := by
    refine ⟨0, 1, fun _ _ => False, one_pos, by simp, by simp, ?_⟩
    simp [minOutDegree]
  refine csSup_le hne ?_
  rintro r ⟨n, E, hn, hE, h3, rfl⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [div_le_iff₀ hn_pos]
  by_contra hlt
  push Not at hlt
  refine h3 (h n hn E hE fun v => ?_)
  have hle : (minOutDegree E : ℝ) ≤ ({w : Fin n | E v w}.ncard : ℝ) := by
    exact_mod_cast ciInf_le (OrderBot.bddBelow _) v
  linarith


 
private theorem circulant_le_C96 (r : ℕ) : (r : ℝ) / ((3 * r + 1 : ℕ) : ℝ) ≤ C96 := by
  let n : ℕ := 3 * r + 1
  have hn : 0 < n := by omega
  let E : Fin n → Fin n → Prop := fun u v =>
    let d := (v.val + n - u.val) % n
    1 ≤ d ∧ d ≤ r
  have hE : ∀ u v, E u v → ¬ E v u := by
    intro u v huv hvu
    dsimp only [E] at huv hvu
    have h1 : (v.val + n - u.val) % n + (u.val + n - v.val) % n = n := by
      have hu := u.isLt; have hv := v.isLt
      by_cases hle : u.val ≤ v.val
      · have a1 : (v.val + n - u.val) % n = v.val - u.val := by
          have : v.val + n - u.val = (v.val - u.val) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have a2 : (u.val + n - v.val) % n = u.val + n - v.val := by
          have hne : u.val ≠ v.val := by intro heq; rw [a1, heq] at huv; omega
          exact Nat.mod_eq_of_lt (by omega)
        omega
      · have a1 : (v.val + n - u.val) % n = v.val + n - u.val :=
          Nat.mod_eq_of_lt (by omega)
        have a2 : (u.val + n - v.val) % n = u.val - v.val := by
          have : u.val + n - v.val = (u.val - v.val) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
    omega
  have h3 : ¬ ∃ u v w, E u v ∧ E v w ∧ E w u := by
    rintro ⟨u, v, w, huv, hvw, hwu⟩
    dsimp only [E] at huv hvw hwu
    set d1 := (v.val + n - u.val) % n
    set d2 := (w.val + n - v.val) % n
    set d3 := (u.val + n - w.val) % n
    have hsum_mod : (d1 + d2 + d3) % n = 0 := by
      have h1 : (v.val + n - u.val) + (w.val + n - v.val) + (u.val + n - w.val) = 3 * n := by
        have := u.isLt; have := v.isLt; have := w.isLt; omega
      have h2 : (d1 + d2 + d3) % n =
          ((v.val + n - u.val) + (w.val + n - v.val) + (u.val + n - w.val)) % n := by
        simp only [d1, d2, d3, Nat.add_mod, Nat.mod_mod]
      rw [h2, h1, Nat.mul_mod_left]
    have hlt : d1 + d2 + d3 < n := by omega
    have hpos : 0 < d1 + d2 + d3 := by omega
    rw [Nat.mod_eq_of_lt hlt] at hsum_mod
    omega
  have hdeg : ∀ v : Fin n, {w : Fin n | E v w}.ncard = r := by
    intro v
    have hfin : ({w : Fin n | E v w} : Set (Fin n)).ncard =
        (Finset.univ.filter (fun w : Fin n =>
          1 ≤ (w.val + n - v.val) % n ∧ (w.val + n - v.val) % n ≤ r)).card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext w
      simp [E]
    rw [hfin]
    have hbij : (Finset.univ.filter (fun w : Fin n =>
          1 ≤ (w.val + n - v.val) % n ∧ (w.val + n - v.val) % n ≤ r)).card =
        (Finset.univ : Finset (Fin r)).card := by
      refine Finset.card_bij (fun w hw => ⟨(w.val + n - v.val) % n - 1, ?_⟩) ?_ ?_ ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        omega
      · intro w hw; exact Finset.mem_univ _
      · intro w1 hw1 w2 hw2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
        have hval : (w1.val + n - v.val) % n = (w2.val + n - v.val) % n := by
          have := congrArg Fin.val heq; dsimp only at this; omega
        ext
        have hv := v.isLt; have h1 := w1.isLt; have h2 := w2.isLt
        have hm1 : ((w1.val + n - v.val) % n + v.val) % n = w1.val := by
          rw [Nat.mod_add_mod]
          have : w1.val + n - v.val + v.val = w1.val + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt h1]
        have hm2 : ((w2.val + n - v.val) % n + v.val) % n = w2.val := by
          rw [Nat.mod_add_mod]
          have : w2.val + n - v.val + v.val = w2.val + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
        rw [← hm1, ← hm2, hval]
      · intro j _
        let wval := (v.val + j.val + 1) % n
        have hwlt : wval < n := Nat.mod_lt _ hn
        refine ⟨⟨wval, hwlt⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hmod : (wval + n - v.val) % n = j.val + 1 := by
            have hj := j.isLt; have hv := v.isLt
            by_cases hlt : v.val + j.val + 1 < n
            · have hw : wval = v.val + j.val + 1 := Nat.mod_eq_of_lt hlt
              rw [hw]
              have : v.val + j.val + 1 + n - v.val = (j.val + 1) + n := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            · have hw : wval = v.val + j.val + 1 - n := by
                have hlt2 : v.val + j.val + 1 - n < n := by omega
                have heq : v.val + j.val + 1 = (v.val + j.val + 1 - n) + n := by omega
                dsimp only [wval]
                conv_lhs => rw [heq]
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
              rw [hw]
              have : v.val + j.val + 1 - n + n - v.val = j.val + 1 := by omega
              rw [this, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]; omega
        · ext
          dsimp only
          have hmod : (wval + n - v.val) % n = j.val + 1 := by
            have hj := j.isLt; have hv := v.isLt
            by_cases hlt : v.val + j.val + 1 < n
            · have hw : wval = v.val + j.val + 1 := Nat.mod_eq_of_lt hlt
              rw [hw]
              have : v.val + j.val + 1 + n - v.val = (j.val + 1) + n := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            · have hw : wval = v.val + j.val + 1 - n := by
                have hlt2 : v.val + j.val + 1 - n < n := by omega
                have heq : v.val + j.val + 1 = (v.val + j.val + 1 - n) + n := by omega
                dsimp only [wval]
                conv_lhs => rw [heq]
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
              rw [hw]
              have : v.val + j.val + 1 - n + n - v.val = j.val + 1 := by omega
              rw [this, Nat.mod_eq_of_lt (by omega)]
          omega
    rw [hbij, Finset.card_fin]
  have hmin : minOutDegree E = r := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    simp only [minOutDegree, hdeg, ciInf_const]
  refine le_csSup C96_set_bddAbove ?_
  exact ⟨n, E, hn, hE, h3, by rw [hmin]⟩

 
theorem one_third_le_C96_proof : (1 : ℝ) / 3 ≤ C96 := by
  by_contra hlt
  push Not at hlt
  have hgap : (0 : ℝ) < 1 / 3 - C96 := by linarith
  obtain ⟨r, hr⟩ := exists_nat_gt (1 / (9 * (1 / 3 - C96)))
  have hcirc := circulant_le_C96 r
  have hpos : (0 : ℝ) < (3 * r + 1 : ℕ) := by positivity
  have h1 : (r : ℝ) ≤ C96 * ((3 * r + 1 : ℕ) : ℝ) := (div_le_iff₀ hpos).mp hcirc
  have hcast : ((3 * r + 1 : ℕ) : ℝ) = 3 * (r : ℝ) + 1 := by push_cast; ring
  rw [hcast] at h1
  have h2 : 1 / 3 < (r : ℝ) * (3 * (1 / 3 - C96)) := by
    have h9 : (0 : ℝ) < 9 * (1 / 3 - C96) := by linarith
    have hmul := (div_lt_iff₀ h9).mp hr
    linarith
  nlinarith

end HknPort.CH96a
