import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic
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

open scoped BigOperators

theorem exists_extremal_out_regular
    (n : ℕ) (hn : 0 < n) (p q : ℕ) (hq : 0 < q)
    (E : Fin n → Fin n → Prop) [DecidableRel E]
    (hE : ∀ u v, E u v → ¬ E v u)
    (h3 : ∀ u v w, E u v → E v w → ¬ E w u)
    (hdeg : ∀ v : Fin n, p * n ≤ q * (Finset.univ.filter (fun w => E v w)).card) :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (m d : ℕ)
      (E' : X → X → Prop) (_ : DecidableRel E'),
      0 < m ∧ Fintype.card X = m ∧ p * m ≤ q * d ∧
      (∀ u v, E' u v → ¬ E' v u) ∧
      (∀ u v w, E' u v → E' v w → ¬ E' w u) ∧
      (∀ x : X, (Finset.univ.filter (fun y => E' x y)).card = d) ∧
      (∀ Y : Finset X, Y.Nonempty → ∃ x ∈ Y, m * (Y.filter (fun y => E' x y)).card ≤ d * Y.card) := by
  classical
  let delta : Finset (Fin n) → ℕ := fun S =>
    if h : S.Nonempty then
      S.inf' h (fun u => (S.filter (fun w => E u w)).card)
    else 0
  let score : Finset (Fin n) → ℝ := fun S => (delta S : ℝ) / (S.card : ℝ)
  let nonEmptySubs : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Fin n)).powerset.filter Finset.Nonempty
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have huniv_mem : (Finset.univ : Finset (Fin n)) ∈ nonEmptySubs :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), huniv_ne⟩
  have hsubs_ne : nonEmptySubs.Nonempty := ⟨Finset.univ, huniv_mem⟩
  obtain ⟨Xstar, hXmem, hXmax⟩ := Finset.exists_max_image nonEmptySubs score hsubs_ne
  have hXne : Xstar.Nonempty := (Finset.mem_filter.mp hXmem).2
  let m : ℕ := Xstar.card
  let d : ℕ := delta Xstar
  have hm_pos : 0 < m := Finset.card_pos.mpr hXne
  have hd_le_out : ∀ x ∈ Xstar, d ≤ (Xstar.filter (fun w => E x w)).card := by
    intro x hx
    dsimp only [d, delta]
    rw [dite_eq_left hXne]
    exact Finset.inf'_le _ hx
  have hratio : p * m ≤ q * d := by
    have hscore_univ : score Finset.univ ≤ score Xstar := hXmax Finset.univ huniv_mem
    have hdu : p * n ≤ q * delta Finset.univ := by
      dsimp only [delta]
      rw [dite_eq_left huniv_ne]
      obtain ⟨u0, _, hu0⟩ :=
        Finset.exists_mem_eq_inf' huniv_ne (fun u => (Finset.univ.filter (fun w => E u w)).card)
      rw [hu0]
      exact hdeg u0
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have h1 : (p : ℝ) / (q : ℝ) ≤ score Finset.univ := by
      dsimp only [score]
      rw [Finset.card_univ, Fintype.card_fin, div_le_div_iff₀ hq_pos hn_pos]
      have hduR : ((p * n : ℕ) : ℝ) ≤ ((q * delta Finset.univ : ℕ) : ℝ) := by exact_mod_cast hdu
      push_cast at hduR
      linarith
    have h2 : (p : ℝ) / (q : ℝ) ≤ (d : ℝ) / (m : ℝ) := h1.trans hscore_univ
    rw [div_le_div_iff₀ hq_pos hm_rpos] at h2
    have h2N : ((p * m : ℕ) : ℝ) ≤ ((q * d : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h2N
  have htrim : ∀ x : {v : Fin n // v ∈ Xstar},
      ∃ T : Finset (Fin n), T ⊆ Xstar.filter (fun w => E x.1 w) ∧ T.card = d := fun x =>
    Finset.exists_subset_card_eq (hd_le_out x.1 x.2)
  choose T hT_sub hT_card using htrim
  let X := {v : Fin n // v ∈ Xstar}
  let E' : X → X → Prop := fun x y => y.1 ∈ T x
  have hE'_imp_E : ∀ x y : X, E' x y → E x.1 y.1 := fun x y h =>
    (Finset.mem_filter.mp (hT_sub x h)).2
  have hE' : ∀ u v : X, E' u v → ¬ E' v u := fun u v huv hvu =>
    hE u.1 v.1 (hE'_imp_E u v huv) (hE'_imp_E v u hvu)
  have h3' : ∀ u v w : X, E' u v → E' v w → ¬ E' w u := fun u v w huv hvw hwu =>
    h3 u.1 v.1 w.1 (hE'_imp_E u v huv) (hE'_imp_E v w hvw) (hE'_imp_E w u hwu)
  have hreg : ∀ x : X, (Finset.univ.filter (fun y : X => E' x y)).card = d := by
    intro x
    rw [← hT_card x]
    refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
    · intro y hy
      exact (Finset.mem_filter.mp hy).2
    · intro y1 _ y2 _ h
      exact Subtype.ext h
    · intro w hw
      have hwX : w ∈ Xstar := (Finset.mem_filter.mp (hT_sub x hw)).1
      exact ⟨⟨w, hwX⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
  have hext : ∀ Y : Finset X, Y.Nonempty →
      ∃ x ∈ Y, m * (Y.filter (fun y => E' x y)).card ≤ d * Y.card := by
    intro Y hYne
    let Y' : Finset (Fin n) := Y.image Subtype.val
    have hY'ne : Y'.Nonempty := hYne.image _
    have hY'mem : Y' ∈ nonEmptySubs :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hY'ne⟩
    have hY'card : Y'.card = Y.card :=
      Finset.card_image_of_injective Y Subtype.val_injective
    have hscore_le : score Y' ≤ score Xstar := hXmax Y' hY'mem
    have hY'pos : (0 : ℝ) < (Y'.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hY'ne
    have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have hdelta_le : m * delta Y' ≤ d * Y'.card := by
      dsimp only [score] at hscore_le
      have hmul := (div_le_div_iff₀ hY'pos hm_rpos).mp hscore_le
      have hcast : ((m * delta Y' : ℕ) : ℝ) ≤ ((d * Y'.card : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hcast
    obtain ⟨v0, hv0Y', hv0eq⟩ :=
      Finset.exists_mem_eq_inf' hY'ne (fun u => (Y'.filter (fun w => E u w)).card)
    obtain ⟨x0, hx0Y, hx0eq⟩ := Finset.mem_image.mp hv0Y'
    refine ⟨x0, hx0Y, ?_⟩
    have hcard_le : (Y.filter (fun y => E' x0 y)).card ≤ (Y'.filter (fun w => E v0 w)).card := by
      have hinj : (Y.filter (fun y => E' x0 y)).card =
          ((Y.filter (fun y => E' x0 y)).image Subtype.val).card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
      rw [hinj]
      refine Finset.card_le_card ?_
      intro w hw
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
      simp only [Finset.mem_filter] at hy ⊢
      refine ⟨Finset.mem_image_of_mem _ hy.1, ?_⟩
      rw [← hx0eq]
      exact hE'_imp_E x0 y hy.2
    have hdv0 : delta Y' = (Y'.filter (fun w => E v0 w)).card := by
      dsimp only [delta]; rw [dite_eq_left hY'ne, hv0eq]
    rw [hY'card] at hdelta_le
    rw [hdv0] at hdelta_le
    exact (Nat.mul_le_mul_left m hcard_le).trans hdelta_le
  refine ⟨X, inferInstance, inferInstance, m, d, E', inferInstance,
    hm_pos, ?_, hratio, hE', h3', hreg, hext⟩
  exact Fintype.card_coe Xstar

end HknPort.CH96a
