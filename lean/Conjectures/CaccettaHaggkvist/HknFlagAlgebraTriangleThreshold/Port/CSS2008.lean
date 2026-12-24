import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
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

section CSS2008

variable {V : Type*} [DecidableEq V]

private lemma card_filter_prod_eq_sum_card {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (P : α → β → Prop) [∀ a b, Decidable (P a b)] :
    ((A ×ˢ B).filter (fun p => P p.1 p.2)).card =
      ∑ a ∈ A, (B.filter (fun b => P a b)).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]



 
theorem css_feedback_arc_set
    (E : V → V → Prop) [DecidableRel E]
    (hE : ∀ u v, E u v → ¬ E v u)
    (h3 : ∀ u v w, E u v → E v w → ¬ E w u)
    (S : Finset V) :
    ∃ ρ : V → ℕ,
      2 * ((S ×ˢ S).filter (fun p => E p.1 p.2 ∧ ρ p.2 ≤ ρ p.1)).card ≤
        ((S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ ¬ E p.1 p.2 ∧ ¬ E p.2 p.1)).card := by
  classical
  have hirr : ∀ u, ¬ E u u := fun u h => hE u u h h
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    by_cases hS : S = ∅
    · subst hS
      exact ⟨fun _ => 0, by simp⟩
    · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
      let f : V → ℕ := fun v =>
        ((S ×ˢ S).filter (fun p => E v p.1 ∧ E p.1 p.2 ∧ ¬ E v p.2 ∧ ¬ E p.2 v)).card
      let g : V → ℕ := fun v =>
        ((S ×ˢ S).filter (fun p => E p.1 v ∧ E v p.2 ∧ ¬ E p.1 p.2 ∧ ¬ E p.2 p.1)).card
      have hsum_eq : ∑ v ∈ S, f v = ∑ v ∈ S, g v := by
        have hf : ∑ v ∈ S, f v =
            ((S ×ˢ (S ×ˢ S)).filter (fun t =>
              E t.1 t.2.1 ∧ E t.2.1 t.2.2 ∧ ¬ E t.1 t.2.2 ∧ ¬ E t.2.2 t.1)).card := by
          symm
          exact card_filter_prod_eq_sum_card S (S ×ˢ S)
            (fun v p => E v p.1 ∧ E p.1 p.2 ∧ ¬ E v p.2 ∧ ¬ E p.2 v)
        have hg : ∑ v ∈ S, g v =
            ((S ×ˢ (S ×ˢ S)).filter (fun t =>
              E t.2.1 t.1 ∧ E t.1 t.2.2 ∧ ¬ E t.2.1 t.2.2 ∧ ¬ E t.2.2 t.2.1)).card := by
          symm
          exact card_filter_prod_eq_sum_card S (S ×ˢ S)
            (fun v p => E p.1 v ∧ E v p.2 ∧ ¬ E p.1 p.2 ∧ ¬ E p.2 p.1)
        rw [hf, hg]
        refine Finset.card_bij (fun t _ => (t.2.1, (t.1, t.2.2))) ?_ ?_ ?_
        · intro ⟨x, y, z⟩ ht
          simp only [Finset.mem_filter, Finset.mem_product] at ht ⊢
          exact ⟨⟨ht.1.2.1, ht.1.1, ht.1.2.2⟩, ht.2⟩
        · intro ⟨x1, y1, z1⟩ _ ⟨x2, y2, z2⟩ _ h
          simp only [Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          rfl
        · intro ⟨y, x, z⟩ ht
          simp only [Finset.mem_filter, Finset.mem_product] at ht
          refine ⟨(x, (y, z)), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨ht.1.2.1, ht.1.1, ht.1.2.2⟩, ht.2⟩
      have hexv : ∃ v ∈ S, f v ≤ g v := by
        by_contra hall
        push Not at hall
        have hlt : ∑ v ∈ S, g v < ∑ v ∈ S, f v :=
          Finset.sum_lt_sum_of_nonempty hSne hall
        omega
      rcases hexv with ⟨v, hvS, hfg⟩
      let A : Finset V := S.filter (fun u => E v u)
      let R : Finset V := S.filter (fun u => u ≠ v ∧ ¬ E v u)
      have hv_not_A : v ∉ A := by simp [A, hirr v]
      have hv_not_R : v ∉ R := by simp [R]
      have hAR_disj : Disjoint A R := by
        rw [Finset.disjoint_left]
        intro u huA huR
        simp only [A, R, Finset.mem_filter] at huA huR
        exact huR.2.2 huA.2
      have hA_sub : A ⊆ S := Finset.filter_subset _ _
      have hR_sub : R ⊆ S := Finset.filter_subset _ _
      have hA_lt : A.card < k := by
        rw [← hcard]
        exact Finset.card_lt_card ⟨hA_sub, fun h => hv_not_A (h hvS)⟩
      have hR_lt : R.card < k := by
        rw [← hcard]
        exact Finset.card_lt_card ⟨hR_sub, fun h => hv_not_R (h hvS)⟩
      obtain ⟨ρA, hρA⟩ := ih A.card hA_lt A rfl
      obtain ⟨ρR, hρR⟩ := ih R.card hR_lt R rfl
      let M : ℕ := R.sup ρR + 1
      let ρ : V → ℕ := fun u =>
        if u ∈ R then ρR u else if u = v then M else ρA u + M + 1
      refine ⟨ρ, ?_⟩
      have hpart : ∀ u ∈ S, u ∈ R ∨ u = v ∨ u ∈ A := by
        intro u hu
        by_cases huv : u = v
        · exact Or.inr (Or.inl huv)
        · by_cases he : E v u
          · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hu, he⟩))
          · exact Or.inl (Finset.mem_filter.mpr ⟨hu, huv, he⟩)
      have hρR_lt_M : ∀ u ∈ R, ρR u < M := fun u hu =>
        Nat.lt_succ_of_le (Finset.le_sup (f := ρR) hu)
      have hρ_on_R : ∀ u ∈ R, ρ u = ρR u := fun u hu => by simp [ρ, hu]
      have hρ_on_v : ρ v = M := by simp [ρ, hv_not_R]
      have hρ_on_A : ∀ u ∈ A, ρ u = ρA u + M + 1 := by
        intro u hu
        have hnotR : u ∉ R := Finset.disjoint_left.mp hAR_disj hu
        have hnev : u ≠ v := fun h => hv_not_A (h ▸ hu)
        simp [ρ, hnotR, hnev]
      let backS := (S ×ˢ S).filter (fun p => E p.1 p.2 ∧ ρ p.2 ≤ ρ p.1)
      let backA := (A ×ˢ A).filter (fun p => E p.1 p.2 ∧ ρA p.2 ≤ ρA p.1)
      let backR := (R ×ˢ R).filter (fun p => E p.1 p.2 ∧ ρR p.2 ≤ ρR p.1)
      let crossAR := (S ×ˢ S).filter (fun p => E v p.1 ∧ E p.1 p.2 ∧ ¬ E v p.2 ∧ ¬ E p.2 v)
      have hback_sub : backS ⊆ backA ∪ backR ∪ crossAR := by
        intro ⟨x, y⟩ hxy
        simp only [backS, Finset.mem_filter, Finset.mem_product] at hxy
        rcases hxy with ⟨⟨hxS, hyS⟩, hExy, hρle⟩
        rcases hpart x hxS with hxR | rfl | hxA
        · rw [hρ_on_R x hxR] at hρle
          rcases hpart y hyS with hyR | hyv | hyA
          · rw [hρ_on_R y hyR] at hρle
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxR, hyR⟩, hExy, hρle⟩))
          · rw [hyv, hρ_on_v] at hρle
            have := hρR_lt_M x hxR; omega
          · rw [hρ_on_A y hyA] at hρle
            have := hρR_lt_M x hxR; omega
        · have hyA : y ∈ A := Finset.mem_filter.mpr ⟨hyS, hExy⟩
          rw [hρ_on_v, hρ_on_A y hyA] at hρle
          omega
        · rcases hpart y hyS with hyR | hyv | hyA
          · have hEvx : E v x := (Finset.mem_filter.mp hxA).2
            have hnotEvy : ¬ E v y := (Finset.mem_filter.mp hyR).2.2
            have hnotEyv : ¬ E y v := h3 v x y hEvx hExy
            exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxS, hyS⟩,
                hEvx, hExy, hnotEvy, hnotEyv⟩)
          · rw [hyv] at hExy
            exact absurd hExy (hE v x (Finset.mem_filter.mp hxA).2)
          · rw [hρ_on_A x hxA, hρ_on_A y hyA] at hρle
            exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxA, hyA⟩, hExy, by dsimp only; omega⟩))
      have hback_le : backS.card ≤ backA.card + backR.card + f v := by
        calc backS.card ≤ (backA ∪ backR ∪ crossAR).card := Finset.card_le_card hback_sub
          _ ≤ (backA ∪ backR).card + crossAR.card := Finset.card_union_le _ _
          _ ≤ backA.card + backR.card + crossAR.card := by
            have := Finset.card_union_le backA backR; omega
          _ = backA.card + backR.card + f v := rfl
      let nonadjS := (S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ ¬ E p.1 p.2 ∧ ¬ E p.2 p.1)
      let nonadjA := (A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ ¬ E p.1 p.2 ∧ ¬ E p.2 p.1)
      let nonadjR := (R ×ˢ R).filter (fun p => p.1 ≠ p.2 ∧ ¬ E p.1 p.2 ∧ ¬ E p.2 p.1)
      let G1 := (S ×ˢ S).filter (fun p => E p.1 v ∧ E v p.2 ∧ ¬ E p.1 p.2 ∧ ¬ E p.2 p.1)
      let G2 := (S ×ˢ S).filter (fun p => E v p.1 ∧ E p.2 v ∧ ¬ E p.1 p.2 ∧ ¬ E p.2 p.1)
      have hG1_sub_RA : ∀ p ∈ G1, p.1 ∈ R ∧ p.2 ∈ A := by
        intro ⟨x, z⟩ hp
        simp only [G1, Finset.mem_filter, Finset.mem_product] at hp
        rcases hp with ⟨⟨hxS, hzS⟩, hExv, hEvz, _, _⟩
        have hnev : x ≠ v := fun h => hirr v (h ▸ hExv)
        have hnotEvx : ¬ E v x := fun h => hE v x h hExv
        exact ⟨Finset.mem_filter.mpr ⟨hxS, hnev, hnotEvx⟩, Finset.mem_filter.mpr ⟨hzS, hEvz⟩⟩
      have hG2_sub_AR : ∀ p ∈ G2, p.1 ∈ A ∧ p.2 ∈ R := by
        intro ⟨z, x⟩ hp
        simp only [G2, Finset.mem_filter, Finset.mem_product] at hp
        rcases hp with ⟨⟨hzS, hxS⟩, hEvz, hExv, _, _⟩
        have hnev : x ≠ v := fun h => hirr v (h ▸ hExv)
        have hnotEvx : ¬ E v x := fun h => hE v x h hExv
        exact ⟨Finset.mem_filter.mpr ⟨hzS, hEvz⟩, Finset.mem_filter.mpr ⟨hxS, hnev, hnotEvx⟩⟩
      have hG2_card : G2.card = g v := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro ⟨z, x⟩ hp
          simp only [G2, Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.2.1, hp.2.1, hp.2.2.2.2, hp.2.2.2.1⟩
        · intro ⟨z1, x1⟩ _ ⟨z2, x2⟩ _ h
          simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
        · intro ⟨x, z⟩ hp
          simp only [Finset.mem_filter, Finset.mem_product] at hp
          refine ⟨(z, x), ?_, rfl⟩
          simp only [G2, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.2.1, hp.2.1, hp.2.2.2.2, hp.2.2.2.1⟩
      have hsub_nonadj : nonadjA ∪ nonadjR ∪ G1 ∪ G2 ⊆ nonadjS := by
        intro ⟨x, y⟩ hxy
        simp only [Finset.mem_union] at hxy
        rcases hxy with ((hA | hR) | h1) | h2
        · simp only [nonadjA, nonadjS, Finset.mem_filter, Finset.mem_product] at hA ⊢
          exact ⟨⟨hA_sub hA.1.1, hA_sub hA.1.2⟩, hA.2⟩
        · simp only [nonadjR, nonadjS, Finset.mem_filter, Finset.mem_product] at hR ⊢
          exact ⟨⟨hR_sub hR.1.1, hR_sub hR.1.2⟩, hR.2⟩
        · have hRA := hG1_sub_RA (x, y) h1
          have hne : x ≠ y := fun h => Finset.disjoint_left.mp hAR_disj hRA.2 (h ▸ hRA.1)
          simp only [G1, nonadjS, Finset.mem_filter, Finset.mem_product] at h1 ⊢
          exact ⟨h1.1, hne, h1.2.2.2⟩
        · have hAR := hG2_sub_AR (x, y) h2
          have hne : x ≠ y := fun h => Finset.disjoint_left.mp hAR_disj hAR.1 (h ▸ hAR.2)
          simp only [G2, nonadjS, Finset.mem_filter, Finset.mem_product] at h2 ⊢
          exact ⟨h2.1, hne, h2.2.2.2⟩
      have hd_AR : Disjoint nonadjA nonadjR := by
        rw [Finset.disjoint_left]; intro p h1 h2
        exact Finset.disjoint_left.mp hAR_disj (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
          (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
      have hd_ARG1 : Disjoint (nonadjA ∪ nonadjR) G1 := by
        rw [Finset.disjoint_left]; intro p h1 h2
        have hRA := hG1_sub_RA p h2
        rcases Finset.mem_union.mp h1 with hA | hR
        · exact Finset.disjoint_left.mp hAR_disj (Finset.mem_product.mp (Finset.mem_filter.mp hA).1).1 hRA.1
        · exact Finset.disjoint_left.mp hAR_disj hRA.2 (Finset.mem_product.mp (Finset.mem_filter.mp hR).1).2
      have hd_ARG1G2 : Disjoint (nonadjA ∪ nonadjR ∪ G1) G2 := by
        rw [Finset.disjoint_left]; intro p h1 h2
        have hAR := hG2_sub_AR p h2
        rcases Finset.mem_union.mp h1 with h12 | hG1'
        · rcases Finset.mem_union.mp h12 with hA | hR
          · exact Finset.disjoint_left.mp hAR_disj (Finset.mem_product.mp (Finset.mem_filter.mp hA).1).2 hAR.2
          · exact Finset.disjoint_left.mp hAR_disj hAR.1 (Finset.mem_product.mp (Finset.mem_filter.mp hR).1).1
        · exact Finset.disjoint_left.mp hAR_disj hAR.1 (hG1_sub_RA p hG1').1
      have hnonadj_ge : nonadjA.card + nonadjR.card + 2 * g v ≤ nonadjS.card := by
        have h1 := Finset.card_le_card hsub_nonadj
        rw [Finset.card_union_of_disjoint hd_ARG1G2, Finset.card_union_of_disjoint hd_ARG1,
          Finset.card_union_of_disjoint hd_AR, hG2_card] at h1
        have hG1_card : G1.card = g v := rfl
        omega
      change 2 * backS.card ≤ nonadjS.card
      change 2 * backA.card ≤ nonadjA.card at hρA
      change 2 * backR.card ≤ nonadjR.card at hρR
      omega


 
theorem minOutDeg_sq_le_two_gamma
    (E : V → V → Prop) [DecidableRel E]
    (hE : ∀ u v, E u v → ¬ E v u)
    (h3 : ∀ u v w, E u v → E v w → ¬ E w u)
    (S : Finset V) (hSne : S.Nonempty) (d : ℕ)
    (hdeg : ∀ u ∈ S, d ≤ (S.filter (fun w => E u w)).card) :
    d * (d + 1) ≤ ((S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ ¬ E p.1 p.2 ∧ ¬ E p.2 p.1)).card := by
  classical
  obtain ⟨ρ, hρ⟩ := css_feedback_arc_set E hE h3 S
  suffices hback : ∀ (T : Finset V) (m : ℕ), m ≤ T.card →
      (∀ u ∈ T, m ≤ (T.filter (fun w => E u w)).card) →
      m * (m + 1) ≤ 2 * ((T ×ˢ T).filter (fun p => E p.1 p.2 ∧ ρ p.2 ≤ ρ p.1)).card by
    have hd_le : d ≤ S.card := by
      rcases hSne with ⟨u0, hu0⟩
      exact (hdeg u0 hu0).trans (Finset.card_le_card (Finset.filter_subset _ _))
    have := hback S d hd_le hdeg
    omega
  intro T m hmT hdegT
  clear hE h3 hρ hSne S d hdeg
  induction m generalizing T with
  | zero => simp
  | succ d ih =>
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, huT, huMax⟩ : ∃ u ∈ T, ∀ x ∈ T, ρ x ≤ ρ u := by
      obtain ⟨u, hu, heq⟩ := Finset.exists_mem_eq_sup T hTne ρ
      exact ⟨u, hu, fun x hx => heq ▸ Finset.le_sup (f := ρ) hx⟩
    let T' := T.erase u
    have hdeg' : ∀ x ∈ T', d ≤ (T'.filter (fun w => E x w)).card := by
      intro x hx
      have hxT : x ∈ T := Finset.mem_of_mem_erase hx
      have h1 : d + 1 ≤ (T.filter (fun w => E x w)).card := hdegT x hxT
      have hsub : T.filter (fun w => E x w) ⊆ insert u (T'.filter (fun w => E x w)) := by
        intro w hw
        simp only [Finset.mem_filter] at hw
        by_cases hwu : w = u
        · exact hwu ▸ Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwu, hw.1⟩, hw.2⟩)
      have h2 := Finset.card_le_card hsub
      have h3 := Finset.card_insert_le u (T'.filter (fun w => E x w))
      omega
    have hT'_card : d ≤ T'.card := by
      rw [Finset.card_erase_of_mem huT]; omega
    have hih := ih T' hT'_card hdeg'
    let backT := (T ×ˢ T).filter (fun p => E p.1 p.2 ∧ ρ p.2 ≤ ρ p.1)
    let backT' := (T' ×ˢ T').filter (fun p => E p.1 p.2 ∧ ρ p.2 ≤ ρ p.1)
    let outU := (T.filter (fun w => E u w)).image (fun w => (u, w))
    have hsub : backT' ∪ outU ⊆ backT := by
      intro ⟨x, y⟩ hxy
      rcases Finset.mem_union.mp hxy with h1 | h2
      · simp only [backT', backT, Finset.mem_filter, Finset.mem_product] at h1 ⊢
        exact ⟨⟨Finset.mem_of_mem_erase h1.1.1, Finset.mem_of_mem_erase h1.1.2⟩, h1.2⟩
      · simp only [outU, Finset.mem_image, Finset.mem_filter] at h2
        rcases h2 with ⟨w, ⟨hwT, hEuw⟩, heq⟩
        cases heq
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huT, hwT⟩, hEuw, huMax y hwT⟩
    have hdisj : Disjoint backT' outU := by
      rw [Finset.disjoint_left]
      intro ⟨x, y⟩ h1 h2
      simp only [backT', Finset.mem_filter, Finset.mem_product] at h1
      simp only [outU, Finset.mem_image] at h2
      rcases h2 with ⟨w, _, heq⟩
      have hxu : x = u := (congrArg Prod.fst heq).symm
      exact (Finset.mem_erase.mp h1.1.1).1 hxu
    have hout_card : d + 1 ≤ outU.card := by
      rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h)]
      exact hdegT u huT
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hcard
    have hmul : (d + 1) * (d + 1 + 1) = d * (d + 1) + 2 * (d + 1) := by ring
    change (d + 1) * (d + 1 + 1) ≤ 2 * backT.card
    change d * (d + 1) ≤ 2 * backT'.card at hih
    omega


 
theorem minOutDeg_sq_le_with_replacement
    (E : V → V → Prop) [DecidableRel E]
    (hE : ∀ u v, E u v → ¬ E v u)
    (h3 : ∀ u v w, E u v → E v w → ¬ E w u)
    (S : Finset V) (hSne : S.Nonempty) (d : ℕ)
    (hdeg : ∀ u ∈ S, d ≤ (S.filter (fun w => E u w)).card) :
    d * d ≤ ((S ×ˢ S).filter (fun p => ¬ E p.1 p.2 ∧ ¬ E p.2 p.1)).card := by
  have h1 := minOutDeg_sq_le_two_gamma E hE h3 S hSne d hdeg
  have hsub : (S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ ¬ E p.1 p.2 ∧ ¬ E p.2 p.1) ⊆
      (S ×ˢ S).filter (fun p => ¬ E p.1 p.2 ∧ ¬ E p.2 p.1) := by
    intro p hp
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.2⟩
  have h2 := Finset.card_le_card hsub
  have h3' : d * d ≤ d * (d + 1) := Nat.mul_le_mul_left d (Nat.le_succ d)
  omega

end CSS2008
end HknPort.CH96a
