import Conjectures.Cuts.Refutee5c3436d2c0458700fba9da9.Endpoint

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Luo–Wu, arXiv:2612.38255 (2026).
-/

/-!
# Kriesell degree-two counterexample: the word-family interface (Lemma 2.2)

This file freezes the interface between the graph side (Section 3 of Luo–Wu) and the word
side (Section 4).

* `Hits L w` : two consecutive letters of `w` lie in `L`;
* `adjSet w L` : the set `A(L)` of labels whose word hits `L`;
* `adjPairs w`, `occ w e` : unordered adjacent pairs of a word and their number of
  occurrences in the whole family (a pair is *private* if `occ w e = 1`);
* `WordFamily P` : the words of Lemma 2.2 with (W1), (W2), (W3).

The field `priv` asks only that every position lies in *some* private adjacent pair; the
paper proves the stronger uniqueness property, but Section 3 uses only existence.  The fields
`w3_*` are the four lines of the table in (W3), written without division:
`5 ℓ / 4 ≤ |A(L)|` is `5 ℓ ≤ 4 |A(L)|`, `ℓ ≤ m / 2` is `2 ℓ ≤ m`, and so on.

The bridge lemmas at the end (`card_A_ge_pred`, `w3_mid'`, `hit_pair_unique`, ...) are the
exact forms consumed by Propositions 3.4 and 3.6.
-/

namespace Conjectures.Mathoverflow.KriesellDegreeTwo

/-! ### Words, hits and adjacent pairs -/

section Words

variable {α : Type*}

/-- `w` *hits* `L`: some two consecutive letters of `w` both lie in `L`. -/
def Hits (L : Finset α) (w : List α) : Prop :=
  ∃ s, ∃ hs : s + 1 < w.length, w[s] ∈ L ∧ w[s + 1] ∈ L

theorem Hits.mono {L L' : Finset α} {w : List α} (h : L ⊆ L') (hw : Hits L w) : Hits L' w := by
  obtain ⟨s, hs, h1, h2⟩ := hw
  exact ⟨s, hs, h h1, h h2⟩

open Classical in
/-- `A(L) = {i : w i hits L}`. -/
noncomputable def adjSet {ι : Type*} [Fintype ι] (w : ι → List α) (L : Finset α) : Finset ι :=
  Finset.univ.filter fun i => Hits L (w i)

theorem mem_adjSet {ι : Type*} [Fintype ι] {w : ι → List α} {L : Finset α} {i : ι} :
    i ∈ adjSet w L ↔ Hits L (w i) := by
  classical
  simp [adjSet]

theorem adjSet_mono {ι : Type*} [Fintype ι] {w : ι → List α} {L L' : Finset α} (h : L ⊆ L') :
    adjSet w L ⊆ adjSet w L' := by
  intro i hi
  rw [mem_adjSet] at hi ⊢
  exact hi.mono h

/-- The unordered adjacent pairs of a word, in order, with multiplicity. -/
def adjPairs (w : List α) : List (Sym2 α) := (w.zip w.tail).map fun e => s(e.1, e.2)

theorem length_adjPairs (w : List α) : (adjPairs w).length = w.length - 1 := by
  simp only [adjPairs, List.length_map, List.length_zip, List.length_tail]
  omega

theorem getElem_adjPairs (w : List α) (s : ℕ) (hs : s + 1 < w.length) :
    (adjPairs w)[s]'(by rw [length_adjPairs]; omega) = s(w[s], w[s + 1]) := by
  simp [adjPairs]

variable [DecidableEq α]

/-- Number of occurrences of the unordered pair `e` across the whole family `w`. -/
def occ {ι : Type*} [Fintype ι] (w : ι → List α) (e : Sym2 α) : ℕ :=
  ∑ i, (adjPairs (w i)).count e

/-- Two distinct positions carrying `e` force `count e ≥ 2`. -/
theorem two_le_count_of_getElem {β : Type*} [DecidableEq β] :
    ∀ {l : List β} {e : β} {s s' : ℕ} (hs : s < l.length) (hs' : s' < l.length),
      s < s' → l[s] = e → l[s'] = e → 2 ≤ l.count e
  | [], _, _, _, hs, _, _, _, _ => absurd hs (Nat.not_lt_zero _)
  | _ :: _, _, _, 0, _, _, hlt, _, _ => absurd hlt (Nat.not_lt_zero _)
  | a :: l, e, 0, s' + 1, _, hs', _, h1, h2 => by
      simp only [List.getElem_cons_zero] at h1
      simp only [List.getElem_cons_succ] at h2
      have hmem : e ∈ l := h2 ▸ List.getElem_mem _
      have hpos := List.count_pos_iff.2 hmem
      have hite : (if (e == e) = true then 1 else 0) = 1 := by simp
      rw [List.count_cons, h1, hite]
      omega
  | a :: l, e, s + 1, s' + 1, hs, hs', hlt, h1, h2 => by
      simp only [List.getElem_cons_succ] at h1 h2
      have := two_le_count_of_getElem (l := l) (Nat.lt_of_succ_lt_succ hs)
        (Nat.lt_of_succ_lt_succ hs') (Nat.lt_of_succ_lt_succ hlt) h1 h2
      exact this.trans List.count_le_count_cons

theorem count_pos_of_getElem {w : List α} {s : ℕ} (hs : s + 1 < w.length) :
    0 < (adjPairs w).count s(w[s], w[s + 1]) := by
  apply List.count_pos_iff.2
  rw [← getElem_adjPairs w s hs]
  exact List.getElem_mem _

/-- If `e` is private (occurs once in the family), two adjacent positions carrying `e`
coincide. -/
theorem occ_unique {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → List α} {e : Sym2 α}
    (he : occ w e = 1) {k k' : ι} {s s' : ℕ} (hs : s + 1 < (w k).length)
    (hs' : s' + 1 < (w k').length) (h1 : s((w k)[s], (w k)[s + 1]) = e)
    (h2 : s((w k')[s'], (w k')[s' + 1]) = e) : k = k' ∧ s = s' := by
  have c1 := count_pos_of_getElem hs
  have c2 := count_pos_of_getElem hs'
  rw [h1] at c1
  rw [h2] at c2
  have hle : ∀ j, (adjPairs (w j)).count e ≤ occ w e := fun j =>
    Finset.single_le_sum (f := fun i => (adjPairs (w i)).count e) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
  by_cases hkk : k = k'
  · subst hkk
    refine ⟨rfl, ?_⟩
    by_contra hss
    have hl : ∀ {t : ℕ} (ht : t + 1 < (w k).length),
        (adjPairs (w k))[t]'(by rw [length_adjPairs]; omega) = s((w k)[t], (w k)[t + 1]) :=
      fun ht => getElem_adjPairs _ _ ht
    have h2le : 2 ≤ (adjPairs (w k)).count e := by
      rcases lt_or_gt_of_ne hss with h | h
      · exact two_le_count_of_getElem _ _ h ((hl hs).trans h1) ((hl hs').trans h2)
      · exact two_le_count_of_getElem _ _ h ((hl hs').trans h2) ((hl hs).trans h1)
    have := hle k
    omega
  · exfalso
    have hsum : (adjPairs (w k)).count e + (adjPairs (w k')).count e ≤ occ w e := by
      unfold occ
      calc (adjPairs (w k)).count e + (adjPairs (w k')).count e
          = ∑ j ∈ {k, k'}, (adjPairs (w j)).count e :=
            (Finset.sum_pair (f := fun j => (adjPairs (w j)).count e) hkk).symm
        _ ≤ ∑ j, (adjPairs (w j)).count e :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega

end Words

/-! ### The frozen interface -/

/-- **Lemma 2.2** of Luo–Wu: a family of words over the letters `Y`, one word per label,
satisfying (W1), (W2), (W3) for the endpoint data `D` of `P`. -/
structure WordFamily (P : Params) where
  /-- The word of label `i`; its letters are the hub neighbours of the internal vertices of
  the ordinary path `P_i`, in order. -/
  w : ZMod P.q → List (ZMod P.q)
  /-- Every letter lies in `Y`. -/
  mem_Yset : ∀ i, ∀ y ∈ w i, y ∈ P.Yset
  /-- Every word has length at least two. -/
  two_le_length : ∀ i, 2 ≤ (w i).length
  /-- (W1) Consecutive letters are distinct. -/
  ne_succ : ∀ i (s : ℕ) (hs : s + 1 < (w i).length), (w i)[s] ≠ (w i)[s + 1]
  /-- (W1) Every position lies in an adjacent pair that occurs exactly once in the family. -/
  priv : ∀ i (s : ℕ) (hs : s < (w i).length), ∃ s' : ℕ, ∃ hs' : s' < (w i).length,
    (s' + 1 = s ∨ s + 1 = s') ∧ occ w s((w i)[s], (w i)[s']) = 1
  /-- (W2) The designated sets `L_{x,i}` (only meaningful for `i ∈ D x`). -/
  Ldes : P.X → ZMod P.q → Finset (ZMod P.q)
  /-- (W2) `L_{x,i} ⊆ Y`. -/
  Ldes_subset : ∀ x, ∀ i ∈ P.D x, Ldes x i ⊆ P.Yset
  /-- (W2) `|L_{x,i}| = d_x`. -/
  card_Ldes : ∀ x, ∀ i ∈ P.D x, (Ldes x i).card = P.d x
  /-- (W2) `A(L_{x,i}) = D(x) \ {i}`. -/
  adjSet_Ldes : ∀ x, ∀ i ∈ P.D x, adjSet w (Ldes x i) = (P.D x).erase i
  /-- (W3) `1 ≤ ℓ ≤ 40`: `|A(L)| ≥ ℓ - 1`. -/
  w3_small : ∀ L ⊆ P.Yset, L.card ≤ 40 → L.card - 1 ≤ (adjSet w L).card
  /-- (W3) `41 ≤ ℓ ≤ m / 2`, `L` not a designated 41-set: `|A(L)| ≥ 5 ℓ / 4`. -/
  w3_mid : ∀ L ⊆ P.Yset, 41 ≤ L.card → 2 * L.card ≤ P.m →
    (∀ x, ∀ i ∈ P.D x, P.d x = 41 → Ldes x i ≠ L) → 5 * L.card ≤ 4 * (adjSet w L).card
  /-- (W3) `m / 2 < ℓ ≤ m - 2`: `|A(L)| ≥ ℓ + n`. -/
  w3_large : ∀ L ⊆ P.Yset, P.m < 2 * L.card → L.card + 2 ≤ P.m →
    L.card + P.n ≤ (adjSet w L).card
  /-- (W3) `m - 1 ≤ ℓ ≤ m`: `A(L) = I`. -/
  w3_full : ∀ L ⊆ P.Yset, P.m ≤ L.card + 1 → adjSet w L = Finset.univ

namespace WordFamily

variable {P : Params} (W : WordFamily P)

/-- `A(L)` for the family `W`. -/
noncomputable abbrev A (L : Finset (ZMod P.q)) : Finset (ZMod P.q) := adjSet W.w L

theorem mem_A {L : Finset (ZMod P.q)} {i : ZMod P.q} : i ∈ W.A L ↔ Hits L (W.w i) :=
  mem_adjSet

theorem A_mono {L L' : Finset (ZMod P.q)} (h : L ⊆ L') : W.A L ⊆ W.A L' :=
  adjSet_mono h

theorem card_A_le (L : Finset (ZMod P.q)) : (W.A L).card ≤ P.q := by
  have := Finset.card_le_univ (W.A L)
  rwa [ZMod.card] at this

theorem A_Ldes {x : P.X} {i : ZMod P.q} (hi : i ∈ P.D x) : W.A (W.Ldes x i) = (P.D x).erase i :=
  W.adjSet_Ldes x i hi

theorem notMem_A_Ldes {x : P.X} {i : ZMod P.q} (hi : i ∈ P.D x) : i ∉ W.A (W.Ldes x i) := by
  rw [W.A_Ldes hi]
  exact Finset.notMem_erase i _

theorem card_A_Ldes {x : P.X} {i : ZMod P.q} (hi : i ∈ P.D x) :
    (W.A (W.Ldes x i)).card = P.d x - 1 := by
  rw [W.A_Ldes hi, P.card_D_erase hi]

/-- (W3) for `42 ≤ ℓ ≤ m / 2` (no exception needed). -/
theorem w3_mid' {L : Finset (ZMod P.q)} (hL : L ⊆ P.Yset) (h42 : 42 ≤ L.card)
    (hm : 2 * L.card ≤ P.m) : 5 * L.card ≤ 4 * (W.A L).card := by
  apply W.w3_mid L hL (by omega) hm
  intro x i hi hd heq
  have := W.card_Ldes x i hi
  rw [heq, hd] at this
  omega

/-- Every `L ⊆ Y` with `ℓ ≤ 41` has `|A(L)| ≥ ℓ - 1` (the designated 41-sets have exactly
`40` labels). -/
theorem card_A_ge_pred {L : Finset (ZMod P.q)} (hL : L ⊆ P.Yset) (h41 : L.card ≤ 41) :
    L.card - 1 ≤ (W.A L).card := by
  rcases Nat.lt_or_ge L.card 41 with h | h
  · exact W.w3_small L hL (by omega)
  · have hc : L.card = 41 := by omega
    by_cases hdes : ∃ x, ∃ i ∈ P.D x, P.d x = 41 ∧ W.Ldes x i = L
    · obtain ⟨x, i, hi, hd, rfl⟩ := hdes
      have := W.card_A_Ldes hi
      omega
    · have hm : 2 * L.card ≤ P.m := by
        have := P.m_eq
        have := P.p_large_lit
        omega
      have := W.w3_mid L hL (by omega) hm
        (fun x i hi hd heq => hdes ⟨x, i, hi, hd, heq⟩)
      show L.card - 1 ≤ (adjSet W.w L).card
      omega

/-- (W3), last line, as a cardinality. -/
theorem card_A_of_full {L : Finset (ZMod P.q)} (hL : L ⊆ P.Yset) (hm : P.m ≤ L.card + 1) :
    (W.A L).card = P.q := by
  show (adjSet W.w L).card = P.q
  rw [W.w3_full L hL hm, Finset.card_univ, ZMod.card]

/-- Letters of words are letters of `Y`, indexwise. -/
theorem getElem_mem_Yset (i : ZMod P.q) (s : ℕ) (hs : s < (W.w i).length) :
    (W.w i)[s] ∈ P.Yset :=
  W.mem_Yset i _ (List.getElem_mem hs)

/-- **Table 1, row 2.** Let positions `s, s'` of `w i` be adjacent with a private pair
`{y, y'} = {w_i(s), w_i(s')}`.  Then the only adjacent pair of positions in the whole
family with both letters in `{y, y'}` is `{s, s'}` in the word `w i`. -/
theorem hit_pair_unique {i : ZMod P.q} {s s' : ℕ} (hs : s < (W.w i).length)
    (hs' : s' < (W.w i).length) (hadj : s' + 1 = s ∨ s + 1 = s')
    (hocc : occ W.w s((W.w i)[s], (W.w i)[s']) = 1)
    {k : ZMod P.q} {u : ℕ} (hu : u + 1 < (W.w k).length)
    (h1 : (W.w k)[u] = (W.w i)[s] ∨ (W.w k)[u] = (W.w i)[s'])
    (h2 : (W.w k)[u + 1] = (W.w i)[s] ∨ (W.w k)[u + 1] = (W.w i)[s']) :
    k = i ∧ u = min s s' := by
  have hku := W.ne_succ k u hu
  -- the pair at `(k, u)` is the private pair
  have hpair : s((W.w k)[u], (W.w k)[u + 1]) = s((W.w i)[s], (W.w i)[s']) := by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hku
    · rw [h1, h2]
    · rw [h1, h2, Sym2.eq_swap]
    · exact absurd (h1.trans h2.symm) hku
  rcases hadj with hadj | hadj
  · -- `s = s' + 1`, the pair sits at position `s'`
    subst hadj
    have hpos : s((W.w i)[s'], (W.w i)[s' + 1]) = s((W.w i)[s' + 1], (W.w i)[s']) :=
      Sym2.eq_swap
    obtain ⟨hk, hu'⟩ := occ_unique hocc hu (by omega) hpair hpos
    exact ⟨hk, by omega⟩
  · -- `s' = s + 1`, the pair sits at position `s`
    subst hadj
    obtain ⟨hk, hu'⟩ := occ_unique hocc hu (by omega) hpair rfl
    exact ⟨hk, by omega⟩

end WordFamily

end Conjectures.Mathoverflow.KriesellDegreeTwo
