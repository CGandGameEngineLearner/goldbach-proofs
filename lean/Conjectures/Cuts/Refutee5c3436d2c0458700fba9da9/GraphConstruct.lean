import Conjectures.Cuts.Refutee5c3436d2c0458700fba9da9.Params
import Conjectures.Cuts.Refutee5c3436d2c0458700fba9da9.Endpoint
import Conjectures.Cuts.Refutee5c3436d2c0458700fba9da9.WordFamily

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Luo–Wu, arXiv:2612.38255 (2026).
-/

/-!
# Kriesell degree-two counterexample: the graph `G` (Section 3 of Luo–Wu)

Given a word family `W : WordFamily P`, this file builds the graph `graphOf W` of Section 3.

* The vertex type is `V W = P.T ⊕ PV W`, where `PV W = Σ k : P.PathIdx, Fin (len W k + 2)`.
  Position `0` and position `len W k + 1` of the path `P_k` are its endpoints. Position `s + 1`
  (with `s < len W k`) is the internal vertex that carries the letter `(word W k)[s]`.
* The ordinary path `P_i` uses the word `W.w i`. Its endpoint `0` is joined to
  `P.epoint i 0` and `P.epoint i 1`; its last endpoint is joined to `P.epoint i 2` and
  `P.epoint i 3`.
* The special path `Q_j` uses the word `dbl (P.Yset \ P.sblock j).toList` (each letter twice in
  succession). Its endpoints are joined to the four points `P.bpt j c` of the block `B_j`.

Results:

* `degree_inr` : every path vertex has degree `3`;
* `degree_hubX` : the hub `x ∈ X` has degree `P.d x`;
* `three_le_degree_hubY` : every hub `y ∈ Y` has degree at least `3`;
* `degree_ne_two` : no vertex has degree `2`;
* `connected` : the graph is connected;
* `card_cc_hubSet`, `ncard_hubSet`, `not_tough_of_gt_one` : deleting the hubs leaves `t = |T|`
  components, so the graph is not `s`-tough for `s > 1`;
* `path_edge_not_tough` : after deletion of a path edge, `X = T` leaves `|T| + 1` components;
* `edge_cases`, `forall_edge_of_hub` : every edge is a path edge or a hub edge, so it remains to
  treat hub edges (Proposition 3.6).

The predicates `tough` and `minimal` are the ones of the frozen statement, with the `let`s
unfolded.
-/

namespace Conjectures.Mathoverflow.KriesellDegreeTwo

open Finset

noncomputable section

/-! ### Toughness, as in the frozen statement -/

/-- `H` is `s`-tough: every vertex set `X` whose deletion leaves `c > 1` components has
`s * c ≤ |X|`. -/
def tough {V : Type} (H : SimpleGraph V) (s : ℝ) : Prop :=
  ∀ X : Set V, 1 < Nat.card (H.induce Xᶜ).ConnectedComponent →
    s * (Nat.card (H.induce Xᶜ).ConnectedComponent : ℝ) ≤ (X.ncard : ℝ)

/-- `G` is minimally `t`-tough. -/
def minimal {V : Type} (G : SimpleGraph V) (t : ℝ) : Prop :=
  (tough G t ∧ ∀ s : ℝ, t < s → ¬ tough G s) ∧ ∀ e ∈ G.edgeSet, ¬ tough (G.deleteEdges {e}) t

/-! ### Doubled lists -/

section Dbl

variable {α : Type*}

/-- Each letter of `l` written twice in succession. -/
def dbl (l : List α) : List α := l.flatMap fun y => [y, y]

@[simp] theorem dbl_nil : dbl ([] : List α) = [] := rfl

@[simp] theorem dbl_cons (y : α) (l : List α) : dbl (y :: l) = y :: y :: dbl l := rfl

theorem length_dbl (l : List α) : (dbl l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons y l ih => simp only [dbl_cons, List.length_cons, ih]; omega

theorem getElem_dbl : ∀ (l : List α) (s : ℕ) (hs : s < (dbl l).length),
    (dbl l)[s] = l[s / 2]'(by rw [length_dbl] at hs; omega)
  | [], s, hs => by simp at hs
  | y :: l, 0, _ => by simp
  | y :: l, 1, _ => by simp
  | y :: l, s + 2, hs => by
    have h := getElem_dbl l s (by simp only [dbl_cons, List.length_cons] at hs; omega)
    simp only [dbl_cons, List.getElem_cons_succ, h]
    simp [show (s + 2) / 2 = s / 2 + 1 by omega]

end Dbl

theorem fin2_cases (j : Fin 2) : j = 0 ∨ j = 1 := by
  fin_cases j <;> decide

theorem fin4_cases (c : Fin 4) : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by
  fin_cases c <;> decide

theorem exists_ne_fin2 (j : Fin 2) : ∃ j', j' ≠ j := by
  rcases fin2_cases j with rfl | rfl
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩

/-! ### The special blocks `B₁`, `B₂` and the endpoint hubs -/

namespace Params

variable (P : Params)

/-- The block `B₁`. -/
def sblock₁ : Finset (ZMod P.q) := Classical.choose P.exists_special_blocks

/-- The block `B₂`. -/
def sblock₂ : Finset (ZMod P.q) :=
  Classical.choose (Classical.choose_spec P.exists_special_blocks)

theorem sblock_spec : P.sblock₁ ⊆ P.Yset ∧ P.sblock₂ ⊆ P.Yset ∧ Disjoint P.sblock₁ P.sblock₂ ∧
    P.sblock₁.card = 4 ∧ P.sblock₂.card = 4 :=
  Classical.choose_spec (Classical.choose_spec P.exists_special_blocks)

/-- `sblock 0 = B₁`, `sblock 1 = B₂`. -/
def sblock : Fin 2 → Finset (ZMod P.q) := ![P.sblock₁, P.sblock₂]

theorem sblock_zero : P.sblock 0 = P.sblock₁ := rfl

theorem sblock_one : P.sblock 1 = P.sblock₂ := rfl

theorem sblock_subset (j : Fin 2) : P.sblock j ⊆ P.Yset := by
  rcases fin2_cases j with rfl | rfl
  · exact P.sblock_spec.1
  · exact P.sblock_spec.2.1

theorem card_sblock (j : Fin 2) : (P.sblock j).card = 4 := by
  rcases fin2_cases j with rfl | rfl
  · exact P.sblock_spec.2.2.2.1
  · exact P.sblock_spec.2.2.2.2

theorem disjoint_sblock {j j' : Fin 2} (h : j ≠ j') : Disjoint (P.sblock j) (P.sblock j') := by
  rcases fin2_cases j with rfl | rfl <;> rcases fin2_cases j' with rfl | rfl
  · exact absurd rfl h
  · exact P.sblock_spec.2.2.1
  · exact P.sblock_spec.2.2.1.symm
  · exact absurd rfl h

theorem exists_notMem_sblock (y : ZMod P.q) : ∃ j, y ∉ P.sblock j := by
  by_cases h : y ∈ P.sblock 0
  · exact ⟨1, Finset.disjoint_left.mp (P.disjoint_sblock (by decide)) h⟩
  · exact ⟨0, h⟩

/-- The four points of the block `B_j`, listed without repetition. -/
def bpt (j : Fin 2) (c : Fin 4) : ZMod P.q :=
  (P.sblock j).toList[c.val]'(by rw [Finset.length_toList, P.card_sblock]; exact c.isLt)

theorem bpt_mem (j : Fin 2) (c : Fin 4) : P.bpt j c ∈ P.sblock j :=
  Finset.mem_toList.mp (List.getElem_mem _)

theorem bpt_mem_Yset (j : Fin 2) (c : Fin 4) : P.bpt j c ∈ P.Yset :=
  P.sblock_subset j (P.bpt_mem j c)

theorem bpt_injective (j : Fin 2) : Function.Injective (P.bpt j) := by
  intro c c' h
  have hl : (P.sblock j).toList.length = 4 := by rw [Finset.length_toList, P.card_sblock]
  have := List.nodup_iff_injective_getElem.mp (Finset.nodup_toList (P.sblock j))
    (a₁ := ⟨c.val, by omega⟩) (a₂ := ⟨c'.val, by omega⟩) h
  exact Fin.ext (Fin.mk.inj_iff.mp this)

theorem exists_bpt {j : Fin 2} {y : ZMod P.q} (hy : y ∈ P.sblock j) : ∃ c, P.bpt j c = y := by
  obtain ⟨i, hi, hiy⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hy)
  have : i < 4 := by rwa [Finset.length_toList, P.card_sblock] at hi
  exact ⟨⟨i, this⟩, hiy⟩

/-- The four hubs joined to the endpoints of the path `k`: `ends k 0`, `ends k 1` at position
`0`, and `ends k 2`, `ends k 3` at the last position. -/
def ends : P.PathIdx → Fin 4 → P.T
  | .inl i, c => .inl (P.epoint i c)
  | .inr j, c => .inr ⟨P.bpt j c, P.bpt_mem_Yset j c⟩

@[simp] theorem ends_inl (i : ZMod P.q) (c : Fin 4) : P.ends (.inl i) c = .inl (P.epoint i c) :=
  rfl

@[simp] theorem ends_inr (j : Fin 2) (c : Fin 4) :
    P.ends (.inr j) c = .inr ⟨P.bpt j c, P.bpt_mem_Yset j c⟩ := rfl

theorem ends_injective (k : P.PathIdx) : Function.Injective (P.ends k) := by
  rcases k with i | j
  · intro c c' h
    simp only [ends_inl, Sum.inl.injEq] at h
    exact P.epoint_injective i h
  · intro c c' h
    simp only [ends_inr, Sum.inr.injEq, Subtype.mk.injEq] at h
    exact P.bpt_injective j h

end Params

/-! ### Vertices and edges -/

variable {P : Params} (W : WordFamily P)

/-- The word of the path `k`: `W.w i` on `P_i`, and the doubled list of `Y \ B_j` on `Q_j`. -/
def word : P.PathIdx → List (ZMod P.q)
  | .inl i => W.w i
  | .inr j => dbl (P.Yset \ P.sblock j).toList

@[simp] theorem word_inl (i : ZMod P.q) : word W (.inl i) = W.w i := rfl

@[simp] theorem word_inr (j : Fin 2) : word W (.inr j) = dbl (P.Yset \ P.sblock j).toList := rfl

/-- The number of internal vertices of the path `k`. -/
abbrev len (k : P.PathIdx) : ℕ := (word W k).length

theorem len_inr (j : Fin 2) : len W (.inr j) = 2 * (P.Yset \ P.sblock j).toList.length := by
  simp only [len, word_inr, length_dbl]

theorem word_mem_Yset (k : P.PathIdx) (s : ℕ) (hs : s < len W k) : (word W k)[s] ∈ P.Yset := by
  rcases k with i | j
  · exact W.getElem_mem_Yset i s hs
  · simp only [word_inr, getElem_dbl]
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp (List.getElem_mem _))).1

/-- Path vertices: position `a` of the path `k`. -/
abbrev PV : Type := Σ k : P.PathIdx, Fin (len W k + 2)

/-- All vertices: hubs and path vertices. -/
abbrev V : Type := P.T ⊕ PV W

theorem sigma_eq_iff {v : PV W} {k : P.PathIdx} {a : Fin (len W k + 2)} :
    v = ⟨k, a⟩ ↔ v.1 = k ∧ v.2.val = a.val := by
  obtain ⟨k', b⟩ := v
  constructor
  · intro h
    rw [Sigma.mk.inj_iff] at h
    obtain ⟨rfl, h⟩ := h
    exact ⟨rfl, by rw [eq_of_heq h]⟩
  · rintro ⟨h1, h2⟩
    change k' = k at h1
    subst h1
    exact congrArg (Sigma.mk k') (Fin.ext h2)

/-- The hub `t` is joined to the path vertex `v`. -/
def HubAdj (t : P.T) (v : PV W) : Prop :=
  (v.2.val = 0 ∧ (t = P.ends v.1 0 ∨ t = P.ends v.1 1)) ∨
  (v.2.val = len W v.1 + 1 ∧ (t = P.ends v.1 2 ∨ t = P.ends v.1 3)) ∨
  ∃ s, ∃ hs : s < len W v.1, v.2.val = s + 1 ∧ t = .inr ⟨(word W v.1)[s], word_mem_Yset W v.1 s hs⟩

/-- Consecutive vertices of the same path. -/
def PathAdj (v w : PV W) : Prop := v.1 = w.1 ∧ (v.2.val + 1 = w.2.val ∨ w.2.val + 1 = v.2.val)

/-- The graph `G` of Section 3. -/
def graphOf : SimpleGraph (V W) where
  Adj u v := match u, v with
    | .inl _, .inl _ => False
    | .inl t, .inr v => HubAdj W t v
    | .inr v, .inl t => HubAdj W t v
    | .inr v, .inr w => PathAdj W v w
  symm := ⟨by
    rintro (t | v) (t' | w) h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (t | v) h
    · exact h
    · obtain ⟨_, h | h⟩ := h <;> omega⟩

@[simp] theorem adj_inl_inl (t t' : P.T) : (graphOf W).Adj (.inl t) (.inl t') ↔ False := Iff.rfl

@[simp] theorem adj_inl_inr (t : P.T) (v : PV W) :
    (graphOf W).Adj (.inl t) (.inr v) ↔ HubAdj W t v := Iff.rfl

@[simp] theorem adj_inr_inl (t : P.T) (v : PV W) :
    (graphOf W).Adj (.inr v) (.inl t) ↔ HubAdj W t v := Iff.rfl

@[simp] theorem adj_inr_inr (v w : PV W) :
    (graphOf W).Adj (.inr v) (.inr w) ↔ PathAdj W v w := Iff.rfl

instance : DecidableRel (graphOf W).Adj := Classical.decRel _

theorem adj_of_hubAdj {t : P.T} {v : PV W} (h : HubAdj W t v) :
    (graphOf W).Adj (.inr v) (.inl t) := h

theorem adj_of_hubAdj' {t : P.T} {v : PV W} (h : HubAdj W t v) :
    (graphOf W).Adj (.inl t) (.inr v) := h

/-! ### Degrees -/

theorem degree_inr (v : PV W) [Fintype ((graphOf W).neighborSet (.inr v))] :
    (graphOf W).degree (.inr v) = 3 := by
  obtain ⟨k, a⟩ := v
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_three]
  rcases Nat.eq_zero_or_pos a.val with ha | ha
  · refine ⟨.inl (P.ends k 0), .inl (P.ends k 1), .inr ⟨k, ⟨1, by omega⟩⟩,
      fun h => absurd (P.ends_injective k (Sum.inl_injective h)) (by decide), by simp, by simp, ?_⟩
    ext u
    rw [SimpleGraph.mem_neighborFinset]
    rcases u with t | w
    · simp only [adj_inr_inl, HubAdj, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
        reduceCtorEq, or_false]
      constructor
      · rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨s, hs, h, -⟩)
        · exact h
        · omega
        · omega
      · intro h
        exact Or.inl ⟨ha, h⟩
    · simp only [adj_inr_inr, PathAdj, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
        false_or, Sum.inr.injEq, sigma_eq_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1.symm, by omega⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1.symm, by omega⟩
  · rcases Nat.lt_or_ge a.val (len W k + 1) with ha' | ha'
    · obtain ⟨s, hs⟩ : ∃ s, a.val = s + 1 := ⟨a.val - 1, by omega⟩
      have hsl : s < len W k := by omega
      refine ⟨.inl (.inr ⟨(word W k)[s], word_mem_Yset W k s hsl⟩), .inr ⟨k, ⟨s, by omega⟩⟩,
        .inr ⟨k, ⟨s + 2, by omega⟩⟩, by simp, by simp, by simp, ?_⟩
      ext u
      rw [SimpleGraph.mem_neighborFinset]
      rcases u with t | w
      · simp only [adj_inr_inl, HubAdj, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
          reduceCtorEq, or_false]
        constructor
        · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨s', hs', h, rfl⟩)
          · omega
          · omega
          · obtain rfl : s' = s := by omega
            rfl
        · rintro rfl
          exact Or.inr (Or.inr ⟨s, hsl, hs, rfl⟩)
      · simp only [adj_inr_inr, PathAdj, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
          false_or, Sum.inr.injEq, sigma_eq_iff]
        constructor
        · rintro ⟨h1, h2 | h2⟩
          · exact Or.inr ⟨h1.symm, by omega⟩
          · exact Or.inl ⟨h1.symm, by omega⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1.symm, by omega⟩
          · exact ⟨h1.symm, by omega⟩
    · have hlt := a.isLt
      refine ⟨.inl (P.ends k 2), .inl (P.ends k 3), .inr ⟨k, ⟨len W k, by omega⟩⟩,
        fun h => absurd (P.ends_injective k (Sum.inl_injective h)) (by decide), by simp, by simp,
        ?_⟩
      ext u
      rw [SimpleGraph.mem_neighborFinset]
      rcases u with t | w
      · simp only [adj_inr_inl, HubAdj, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
          reduceCtorEq, or_false]
        constructor
        · rintro (⟨h, -⟩ | ⟨-, h⟩ | ⟨s, hs, h, -⟩)
          · omega
          · exact h
          · omega
        · intro h
          exact Or.inr (Or.inl ⟨by omega, h⟩)
      · have hw := w.2.isLt
        simp only [adj_inr_inr, PathAdj, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
          false_or, Sum.inr.injEq, sigma_eq_iff]
        constructor
        · rintro ⟨h1, h2⟩
          subst h1
          exact ⟨rfl, by omega⟩
        · rintro ⟨h1, h2⟩
          subst h1
          exact ⟨rfl, by omega⟩

/-- The endpoint of the ordinary path `P_i` that is joined to `x ∈ E_i`. -/
def xend (i : ZMod P.q) (x : P.X) : Fin (len W (.inl i) + 2) :=
  if x.1.val < 2 then ⟨0, by omega⟩ else ⟨len W (.inl i) + 1, by omega⟩

theorem hubAdj_xend {i : ZMod P.q} {x : P.X} (hi : i ∈ P.D x) :
    HubAdj W (.inl x) ⟨.inl i, xend W i x⟩ := by
  have hx : P.epoint i x.1 = x := P.mem_E_iff.mp (P.mem_D.mp hi)
  unfold HubAdj
  by_cases hlt : x.1.val < 2
  · left
    refine ⟨by simp [xend, hlt], ?_⟩
    simp only [Params.ends_inl, Sum.inl.injEq]
    rcases fin4_cases x.1 with h | h | h | h <;> rw [h] at hx hlt
    · exact Or.inl hx.symm
    · exact Or.inr hx.symm
    · exact absurd hlt (by decide)
    · exact absurd hlt (by decide)
  · right; left
    refine ⟨by simp [xend, hlt], ?_⟩
    simp only [Params.ends_inl, Sum.inl.injEq]
    rcases fin4_cases x.1 with h | h | h | h <;> rw [h] at hx hlt
    · exact absurd hlt (by decide)
    · exact absurd hlt (by decide)
    · exact Or.inl hx.symm
    · exact Or.inr hx.symm

theorem eq_xend_of_hubAdj {x : P.X} {v : PV W} (h : HubAdj W (.inl x) v) :
    ∃ i ∈ P.D x, v = ⟨.inl i, xend W i x⟩ := by
  obtain ⟨k, a⟩ := v
  rcases k with i | j
  · refine ⟨i, ?_, ?_⟩
    · rcases h with ⟨-, h | h⟩ | ⟨-, h | h⟩ | ⟨s, hs, -, h⟩
      · simp only [Params.ends_inl, Sum.inl.injEq] at h
        rw [h]; exact P.epoint_mem_D i 0
      · simp only [Params.ends_inl, Sum.inl.injEq] at h
        rw [h]; exact P.epoint_mem_D i 1
      · simp only [Params.ends_inl, Sum.inl.injEq] at h
        rw [h]; exact P.epoint_mem_D i 2
      · simp only [Params.ends_inl, Sum.inl.injEq] at h
        rw [h]; exact P.epoint_mem_D i 3
      · exact absurd h (by simp)
    · rw [sigma_eq_iff]
      refine ⟨rfl, ?_⟩
      rcases h with ⟨ha, h | h⟩ | ⟨ha, h | h⟩ | ⟨s, hs, -, h⟩
      · simp only [Params.ends_inl, Sum.inl.injEq] at h
        subst h
        have ha' : a.val = 0 := ha
        simp [xend, ha', P.epoint_fst]
      · simp only [Params.ends_inl, Sum.inl.injEq] at h
        subst h
        have ha' : a.val = 0 := ha
        simp [xend, ha', P.epoint_fst]
      · simp only [Params.ends_inl, Sum.inl.injEq] at h
        subst h
        have ha' : a.val = len W (.inl i) + 1 := ha
        simp [xend, ha', P.epoint_fst]
      · simp only [Params.ends_inl, Sum.inl.injEq] at h
        subst h
        have ha' : a.val = len W (.inl i) + 1 := ha
        simp [xend, ha', P.epoint_fst]
      · exact absurd h (by simp)
  · exfalso
    rcases h with ⟨-, h | h⟩ | ⟨-, h | h⟩ | ⟨s, hs, -, h⟩ <;> simp at h

theorem degree_hubX (x : P.X) [Fintype ((graphOf W).neighborSet (.inl (.inl x)))] :
    (graphOf W).degree (.inl (.inl x)) = P.d x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have : (graphOf W).neighborFinset (.inl (.inl x)) =
      (P.D x).image fun i => (.inr ⟨.inl i, xend W i x⟩ : V W) := by
    ext u
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_image]
    rcases u with t | v
    · simp
    · rw [adj_inl_inr]
      constructor
      · intro h
        obtain ⟨i, hi, rfl⟩ := eq_xend_of_hubAdj W h
        exact ⟨i, hi, rfl⟩
      · rintro ⟨i, hi, h⟩
        rw [Sum.inr.injEq] at h
        subst h
        exact hubAdj_xend W hi
  rw [this, Finset.card_image_of_injective]
  · rfl
  · intro i i' h
    simp only [Sum.inr.injEq, Sigma.mk.inj_iff, Sum.inl.injEq] at h
    exact h.1

theorem hubAdj_special_two {y : P.Y} {j : Fin 2} (hy : y.1 ∉ P.sblock j) :
    ∃ u : ℕ, ∃ hu : 2 * u + 2 < len W (.inr j) + 2,
      HubAdj W (.inr y) ⟨.inr j, ⟨2 * u + 1, by omega⟩⟩ ∧
      HubAdj W (.inr y) ⟨.inr j, ⟨2 * u + 2, hu⟩⟩ := by
  have hmem : y.1 ∈ (P.Yset \ P.sblock j).toList :=
    Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨y.2, hy⟩)
  obtain ⟨u, hu, hyu⟩ := List.getElem_of_mem hmem
  have hlen := len_inr W j
  refine ⟨u, by omega, ?_, ?_⟩
  · refine Or.inr (Or.inr ⟨2 * u, show 2 * u < len W (.inr j) by omega, rfl, ?_⟩)
    congr 1
    apply Subtype.ext
    simp only [word_inr, getElem_dbl, show 2 * u / 2 = u by omega, hyu]
  · refine Or.inr (Or.inr ⟨2 * u + 1, show 2 * u + 1 < len W (.inr j) by omega, rfl, ?_⟩)
    congr 1
    apply Subtype.ext
    simp only [word_inr, getElem_dbl, show (2 * u + 1) / 2 = u by omega, hyu]

theorem hubAdj_special_one (y : P.Y) (j : Fin 2) : ∃ a, HubAdj W (.inr y) ⟨.inr j, a⟩ := by
  by_cases hy : y.1 ∈ P.sblock j
  · obtain ⟨c, hc⟩ := P.exists_bpt hy
    have hyc : (Sum.inr y : P.T) = P.ends (.inr j) c := by
      rw [Params.ends_inr]
      exact congrArg Sum.inr (Subtype.ext hc.symm)
    rcases fin4_cases c with rfl | rfl | rfl | rfl
    · exact ⟨⟨0, by omega⟩, Or.inl ⟨rfl, Or.inl hyc⟩⟩
    · exact ⟨⟨0, by omega⟩, Or.inl ⟨rfl, Or.inr hyc⟩⟩
    · exact ⟨⟨len W (.inr j) + 1, by omega⟩, Or.inr (Or.inl ⟨rfl, Or.inl hyc⟩)⟩
    · exact ⟨⟨len W (.inr j) + 1, by omega⟩, Or.inr (Or.inl ⟨rfl, Or.inr hyc⟩)⟩
  · obtain ⟨u, hu, h1, -⟩ := hubAdj_special_two W hy
    exact ⟨_, h1⟩

theorem three_le_degree_hubY (y : P.Y) [Fintype ((graphOf W).neighborSet (.inl (.inr y)))] :
    3 ≤ (graphOf W).degree (.inl (.inr y)) := by
  obtain ⟨j, hj⟩ := P.exists_notMem_sblock y.1
  obtain ⟨j', hj'⟩ := exists_ne_fin2 j
  obtain ⟨u, hu, h1, h2⟩ := hubAdj_special_two W hj
  obtain ⟨a, h3⟩ := hubAdj_special_one W y j'
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : ({.inr ⟨.inr j, ⟨2 * u + 1, by omega⟩⟩, .inr ⟨.inr j, ⟨2 * u + 2, hu⟩⟩,
      .inr ⟨.inr j', a⟩} : Finset (V W)) ⊆ (graphOf W).neighborFinset (.inl (.inr y)) := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rw [SimpleGraph.mem_neighborFinset]
    rcases hv with rfl | rfl | rfl
    · exact adj_of_hubAdj' W h1
    · exact adj_of_hubAdj' W h2
    · exact adj_of_hubAdj' W h3
  refine le_trans (le_of_eq ?_) (Finset.card_le_card hsub)
  refine (Finset.card_eq_three.mpr ⟨_, _, _, ?_, ?_, ?_, rfl⟩).symm
  · simp
  · simp [Ne.symm hj']
  · simp [Ne.symm hj']

/-- No vertex of `G` has degree `2`. -/
theorem degree_ne_two (v : V W) [Fintype ((graphOf W).neighborSet v)] :
    (graphOf W).degree v ≠ 2 := by
  rcases v with (x | y) | v
  · rw [degree_hubX]
    have := P.forty_le_d x
    omega
  · have := three_le_degree_hubY W y
    omega
  · rw [degree_inr]
    decide

/-! ### Connectivity -/

theorem reach_path (k : P.PathIdx) : ∀ (d : ℕ) (hd : d < len W k + 2),
    (graphOf W).Reachable (.inr ⟨k, ⟨0, by omega⟩⟩) (.inr ⟨k, ⟨d, hd⟩⟩)
  | 0, _ => SimpleGraph.Reachable.refl _
  | d + 1, hd => (reach_path k d (by omega)).trans
      (SimpleGraph.Adj.reachable (show PathAdj W ⟨k, ⟨d, by omega⟩⟩ ⟨k, ⟨d + 1, hd⟩⟩ from
        ⟨rfl, Or.inl rfl⟩))

theorem reach_any (k : P.PathIdx) (a b : Fin (len W k + 2)) :
    (graphOf W).Reachable (.inr ⟨k, a⟩) (.inr ⟨k, b⟩) :=
  (reach_path W k a.val a.isLt).symm.trans (reach_path W k b.val b.isLt)

theorem exists_letter_adj (k : P.PathIdx) :
    ∃ (a : Fin (len W k + 2)) (y : P.Y), HubAdj W (.inr y) ⟨k, a⟩ := by
  rcases k with i | j
  · have h0 : 0 < len W (.inl i) := by
      show 0 < (W.w i).length
      have := W.two_le_length i
      omega
    exact ⟨⟨1, by omega⟩, ⟨(word W (.inl i))[0], word_mem_Yset W _ 0 h0⟩,
      Or.inr (Or.inr ⟨0, h0, rfl, rfl⟩)⟩
  · exact ⟨⟨0, by omega⟩, ⟨P.bpt j 0, P.bpt_mem_Yset j 0⟩, Or.inl ⟨rfl, Or.inl rfl⟩⟩

/-- `G` is connected. -/
theorem connected : (graphOf W).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨.inr ⟨.inr 0, ⟨0, by omega⟩⟩, ?_⟩
  have hY : ∀ y : P.Y,
      (graphOf W).Reachable (.inr ⟨.inr 0, ⟨0, by omega⟩⟩) (.inl (.inr y)) := by
    intro y
    obtain ⟨a, ha⟩ := hubAdj_special_one W y 0
    exact (reach_any W _ _ a).trans (SimpleGraph.Adj.reachable (adj_of_hubAdj W ha))
  have hV : ∀ v : PV W, (graphOf W).Reachable (.inr ⟨.inr 0, ⟨0, by omega⟩⟩) (.inr v) := by
    rintro ⟨k, a⟩
    obtain ⟨a', y, h⟩ := exists_letter_adj W k
    exact ((hY y).trans (SimpleGraph.Adj.reachable (adj_of_hubAdj' W h))).trans
      (reach_any W k a' a)
  rintro ((x | y) | v)
  · obtain ⟨i, hi⟩ := P.D_nonempty x
    exact (hV _).trans (SimpleGraph.Adj.reachable (adj_of_hubAdj W (hubAdj_xend W hi)))
  · exact hY y
  · exact hV v

/-! ### Counting components through a labelling -/

/-- If `f` is constant along edges, `f u = f v` forces `u` and `v` into one component, and `f`
is onto, then the components of `K` correspond to the values of `f`. -/
theorem card_cc_of_label {α β : Type*} (K : SimpleGraph α) (f : α → β)
    (hadj : ∀ u v, K.Adj u v → f u = f v) (hreach : ∀ u v, f u = f v → K.Reachable u v)
    (hsurj : Function.Surjective f) : Nat.card K.ConnectedComponent = Nat.card β := by
  have hw : ∀ (u v : α) (p : K.Walk u v), f u = f v := by
    intro u v p
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hadj _ _ h).trans ih
  refine Nat.card_congr (Equiv.ofBijective
    (SimpleGraph.ConnectedComponent.lift f fun u v p _ => hw u v p) ⟨?_, ?_⟩)
  · intro c d
    refine SimpleGraph.ConnectedComponent.ind₂ (fun u v h => ?_) c d
    exact SimpleGraph.ConnectedComponent.sound (hreach u v h)
  · intro b
    obtain ⟨u, rfl⟩ := hsurj b
    exact ⟨K.connectedComponentMk u, rfl⟩

/-- A run of consecutive path vertices outside `S`, joined consecutively in `H`, lies in one
component of `H - S`. -/
theorem reach_run (H : SimpleGraph (V W)) (S : Set (V W)) (k : P.PathIdx) (lo : ℕ) :
    ∀ (d : ℕ) (hd : lo + d < len W k + 2)
      (hS : ∀ b (hb : b < len W k + 2), lo ≤ b → b ≤ lo + d →
        (Sum.inr ⟨k, ⟨b, hb⟩⟩ : V W) ∉ S)
      (_hadj : ∀ b (hb : b + 1 < len W k + 2), lo ≤ b → b + 1 ≤ lo + d →
        H.Adj (Sum.inr ⟨k, ⟨b, by omega⟩⟩) (Sum.inr ⟨k, ⟨b + 1, hb⟩⟩)),
      (H.induce Sᶜ).Reachable ⟨Sum.inr ⟨k, ⟨lo, by omega⟩⟩, hS lo (by omega) le_rfl (by omega)⟩
        ⟨Sum.inr ⟨k, ⟨lo + d, hd⟩⟩, hS (lo + d) hd (by omega) le_rfl⟩
  | 0, _, _, _ => SimpleGraph.Reachable.refl _
  | d + 1, hd, hS, hadj => by
    have ih := reach_run H S k lo d (by omega) (fun b hb h1 _ => hS b hb h1 (by omega))
      (fun b hb h1 _ => hadj b hb h1 (by omega))
    exact ih.trans (SimpleGraph.Adj.reachable (hadj (lo + d) (by omega) (by omega) (by omega)))

theorem reach_seg (H : SimpleGraph (V W)) (S : Set (V W)) (k : P.PathIdx) {lo hi : ℕ}
    (hle : lo ≤ hi) (hhi : hi < len W k + 2)
    (hS : ∀ b (hb : b < len W k + 2), lo ≤ b → b ≤ hi → (Sum.inr ⟨k, ⟨b, hb⟩⟩ : V W) ∉ S)
    (hadj : ∀ b (hb : b + 1 < len W k + 2), lo ≤ b → b + 1 ≤ hi →
      H.Adj (Sum.inr ⟨k, ⟨b, by omega⟩⟩) (Sum.inr ⟨k, ⟨b + 1, hb⟩⟩)) :
    (H.induce Sᶜ).Reachable ⟨Sum.inr ⟨k, ⟨lo, by omega⟩⟩, hS lo (by omega) le_rfl hle⟩
      ⟨Sum.inr ⟨k, ⟨hi, hhi⟩⟩, hS hi hhi hle le_rfl⟩ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact reach_run W H S k lo d hhi hS hadj

/-- Two vertices of a run `[lo, hi]` of path vertices outside `S` (consecutively joined in `H`)
lie in one component of `H - S`. -/
theorem reach_within (H : SimpleGraph (V W)) (S : Set (V W)) (k : P.PathIdx) {lo hi : ℕ}
    (hS : ∀ b (hb : b < len W k + 2), lo ≤ b → b ≤ hi → (Sum.inr ⟨k, ⟨b, hb⟩⟩ : V W) ∉ S)
    (hadj : ∀ b (hb : b + 1 < len W k + 2), lo ≤ b → b + 1 ≤ hi →
      H.Adj (Sum.inr ⟨k, ⟨b, by omega⟩⟩) (Sum.inr ⟨k, ⟨b + 1, hb⟩⟩))
    {a b : Fin (len W k + 2)} (ha1 : lo ≤ a.val) (ha2 : a.val ≤ hi) (hb1 : lo ≤ b.val)
    (hb2 : b.val ≤ hi) :
    (H.induce Sᶜ).Reachable ⟨Sum.inr ⟨k, a⟩, hS a a.isLt ha1 ha2⟩
      ⟨Sum.inr ⟨k, b⟩, hS b b.isLt hb1 hb2⟩ :=
  (reach_seg W H S k ha1 a.isLt (fun c hc h1 h2 => hS c hc h1 (by omega))
      (fun c hc h1 h2 => hadj c hc h1 (by omega))).symm.trans
    (reach_seg W H S k hb1 b.isLt (fun c hc h1 h2 => hS c hc h1 (by omega))
      (fun c hc h1 h2 => hadj c hc h1 (by omega)))

/-! ### Deleting all hubs -/

/-- The set `T` of all hubs. -/
def hubSet : Set (V W) := Set.range Sum.inl

theorem inr_notMem_hubSet (v : PV W) : (Sum.inr v : V W) ∉ hubSet W := by
  rintro ⟨t, ht⟩
  exact Sum.inl_ne_inr ht

theorem ncard_hubSet : (hubSet W).ncard = P.t := by
  rw [hubSet, Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card,
    Fintype.card_sum, P.card_X, P.card_Y, P.n_add_m]

/-- The path index of a vertex (junk value on hubs). -/
def pathOf : V W → P.PathIdx := Sum.elim (fun _ => .inr 0) Sigma.fst

/-- Deleting the hubs leaves exactly `t` components (the `t` paths). -/
theorem card_cc_hubSet : Nat.card ((graphOf W).induce (hubSet W)ᶜ).ConnectedComponent = P.t := by
  rw [← P.card_PathIdx, ← Nat.card_eq_fintype_card]
  refine card_cc_of_label _ (fun u => pathOf W u.1) ?_ ?_ ?_
  · rintro ⟨t | v, hu⟩ ⟨t' | w, hw⟩ h
    · exact (hu ⟨t, rfl⟩).elim
    · exact (hu ⟨t, rfl⟩).elim
    · exact (hw ⟨t', rfl⟩).elim
    · exact h.1
  · rintro ⟨t | ⟨k, a⟩, hu⟩ ⟨t' | ⟨k', b⟩, hw⟩ h
    · exact (hu ⟨t, rfl⟩).elim
    · exact (hu ⟨t, rfl⟩).elim
    · exact (hw ⟨t', rfl⟩).elim
    · change k = k' at h
      subst h
      exact reach_within W (graphOf W) (hubSet W) k (lo := 0) (hi := len W k + 1)
        (fun _ _ _ _ => inr_notMem_hubSet W _) (fun _ _ _ _ => ⟨rfl, Or.inl rfl⟩)
        (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega)
  · intro k
    exact ⟨⟨.inr ⟨k, ⟨0, by omega⟩⟩, inr_notMem_hubSet W _⟩, rfl⟩

/-- `G` is not `s`-tough for any `s > 1`: delete the hubs. -/
theorem not_tough_of_gt_one {s : ℝ} (hs : 1 < s) : ¬ tough (graphOf W) s := by
  intro h
  have ht : 0 < P.t := by rw [P.t_eq]; omega
  have := h (hubSet W) (by rw [card_cc_hubSet]; have := P.large_lit; rw [P.t_eq]; omega)
  rw [card_cc_hubSet, ncard_hubSet] at this
  have ht' : (0 : ℝ) < P.t := by exact_mod_cast ht
  nlinarith

/-! ### Deleting a path edge -/

theorem sym2_path_eq {k k' : P.PathIdx} {c d : Fin (len W k' + 2)} {a b : Fin (len W k + 2)}
    (h : s((Sum.inr ⟨k', c⟩ : V W), Sum.inr ⟨k', d⟩) = s(Sum.inr ⟨k, a⟩, Sum.inr ⟨k, b⟩)) :
    k' = k ∧ ((c.val = a.val ∧ d.val = b.val) ∨ (c.val = b.val ∧ d.val = a.val)) := by
  rw [Sym2.eq_iff] at h
  simp only [Sum.inr.injEq, sigma_eq_iff] at h
  rcases h with ⟨⟨h1, h2⟩, -, h3⟩ | ⟨⟨h1, h2⟩, -, h3⟩
  · exact ⟨h1, Or.inl ⟨h2, h3⟩⟩
  · exact ⟨h1, Or.inr ⟨h2, h3⟩⟩

/-- After deletion of the path edge `{a, b}` of `P_k`, the set `X = T` leaves `|T| + 1`
components, so `G - e` is not `1`-tough. -/
theorem path_edge_not_tough (k : P.PathIdx) (a b : Fin (len W k + 2)) (hab : b.val = a.val + 1) :
    ¬ tough ((graphOf W).deleteEdges {s(Sum.inr ⟨k, a⟩, Sum.inr ⟨k, b⟩)}) 1 := by
  have hadjH : ∀ (k' : P.PathIdx) (e : ℕ) (he : e + 1 < len W k' + 2), (k' ≠ k ∨ e ≠ a.val) →
      ((graphOf W).deleteEdges {s(Sum.inr ⟨k, a⟩, Sum.inr ⟨k, b⟩)}).Adj
        (Sum.inr ⟨k', ⟨e, by omega⟩⟩) (Sum.inr ⟨k', ⟨e + 1, he⟩⟩) := by
    intro k' e he hne
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    refine ⟨⟨rfl, Or.inl rfl⟩, fun heq => ?_⟩
    obtain ⟨hk, h | h⟩ := sym2_path_eq W heq
    · subst hk
      obtain ⟨h1, -⟩ : e = a.val ∧ e + 1 = b.val := h
      rcases hne with hne | hne
      · exact hne rfl
      · exact hne h1
    · obtain ⟨h1, h2⟩ : e = b.val ∧ e + 1 = a.val := h
      omega
  let f : V W → Option P.PathIdx :=
    Sum.elim (fun _ => none) fun w => if w.1 = k ∧ a.val < w.2.val then none else some w.1
  have hc : Nat.card (((graphOf W).deleteEdges {s(Sum.inr ⟨k, a⟩, Sum.inr ⟨k, b⟩)}).induce
      (hubSet W)ᶜ).ConnectedComponent = P.t + 1 := by
    rw [show P.t + 1 = Nat.card (Option P.PathIdx) by
      rw [Nat.card_eq_fintype_card, Fintype.card_option, P.card_PathIdx]]
    refine card_cc_of_label _ (fun u => f u.1) ?_ ?_ ?_
    · rintro ⟨t | ⟨k1, c⟩, hu⟩ ⟨t' | ⟨k2, d⟩, hw⟩ h
      · exact (hu ⟨t, rfl⟩).elim
      · exact (hu ⟨t, rfl⟩).elim
      · exact (hw ⟨t', rfl⟩).elim
      · change ((graphOf W).deleteEdges _).Adj _ _ at h
        rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at h
        obtain ⟨⟨h1, h2⟩, hne⟩ := h
        change k1 = k2 at h1
        change c.val + 1 = d.val ∨ d.val + 1 = c.val at h2
        subst h1
        simp only [f, Sum.elim_inr]
        by_cases hk : k1 = k
        · subst hk
          have key : ¬ (c.val = a.val ∧ d.val = b.val) ∧ ¬ (c.val = b.val ∧ d.val = a.val) := by
            constructor
            · rintro ⟨hc, hd⟩
              apply hne
              show s((Sum.inr ⟨k1, c⟩ : V W), Sum.inr ⟨k1, d⟩) = s(Sum.inr ⟨k1, a⟩, Sum.inr ⟨k1, b⟩)
              rw [show c = a from Fin.ext hc, show d = b from Fin.ext hd]
            · rintro ⟨hc, hd⟩
              apply hne
              show s((Sum.inr ⟨k1, c⟩ : V W), Sum.inr ⟨k1, d⟩) = s(Sum.inr ⟨k1, a⟩, Sum.inr ⟨k1, b⟩)
              rw [show c = b from Fin.ext hc, show d = a from Fin.ext hd, Sym2.eq_swap]
          have hiff : (a.val < c.val ↔ a.val < d.val) := by
            constructor <;> intro <;> omega
          simp only [hiff]
        · simp [hk]
    · rintro ⟨t | ⟨k1, c⟩, hu⟩ ⟨t' | ⟨k2, d⟩, hw⟩ h
      · exact (hu ⟨t, rfl⟩).elim
      · exact (hu ⟨t, rfl⟩).elim
      · exact (hw ⟨t', rfl⟩).elim
      · change f (Sum.inr ⟨k1, c⟩) = f (Sum.inr ⟨k2, d⟩) at h
        simp only [f, Sum.elim_inr] at h
        have hcl := c.isLt
        have hdl := d.isLt
        by_cases h1 : k1 = k ∧ a.val < c.val <;> by_cases h2 : k2 = k ∧ a.val < d.val
        · obtain ⟨hk1, hc⟩ := h1
          obtain ⟨hk2, hd⟩ := h2
          subst k1 k2
          exact reach_within W _ (hubSet W) k (lo := a.val + 1) (hi := len W k + 1)
            (fun _ _ _ _ => inr_notMem_hubSet W _)
            (fun e he h3 _ => hadjH k e he (Or.inr (by omega))) (by omega) (by omega) (by omega)
            (by omega)
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false h2)] at h
          exact absurd h (by simp)
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true h2)] at h
          exact absurd h (by simp)
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)] at h
          have hk12 := Option.some.inj h
          subst k2
          by_cases hk : k1 = k
          · subst k1
            have hc : c.val ≤ a.val := by
              by_contra hh
              exact h1 ⟨rfl, by omega⟩
            have hd : d.val ≤ a.val := by
              by_contra hh
              exact h2 ⟨rfl, by omega⟩
            exact reach_within W _ (hubSet W) k (lo := 0) (hi := a.val)
              (fun _ _ _ _ => inr_notMem_hubSet W _)
              (fun e he _ h4 => hadjH k e he (Or.inr (by omega))) (Nat.zero_le _) hc
              (Nat.zero_le _) hd
          · exact reach_within W _ (hubSet W) k1 (lo := 0) (hi := len W k1 + 1)
              (fun _ _ _ _ => inr_notMem_hubSet W _)
              (fun e he _ _ => hadjH k1 e he (Or.inl hk)) (Nat.zero_le _) (by omega)
              (Nat.zero_le _) (by omega)
    · rintro (_ | k')
      · exact ⟨⟨Sum.inr ⟨k, b⟩, inr_notMem_hubSet W _⟩, by simp [f, hab]⟩
      · exact ⟨⟨Sum.inr ⟨k', ⟨0, by omega⟩⟩, inr_notMem_hubSet W _⟩, by simp [f]⟩
  intro h
  have ht : 0 < P.t := by rw [P.t_eq]; omega
  have := h (hubSet W) (by rw [hc]; omega)
  rw [hc, ncard_hubSet] at this
  push_cast at this
  linarith

/-- Deleting any path edge destroys `1`-toughness (witness `X = T`). -/
theorem pathAdj_edge_not_tough {v w : PV W} (h : PathAdj W v w) :
    ¬ tough ((graphOf W).deleteEdges {s(Sum.inr v, Sum.inr w)}) 1 := by
  obtain ⟨k, a⟩ := v
  obtain ⟨k', b⟩ := w
  obtain ⟨hk, h⟩ := h
  change k = k' at hk
  subst hk
  change a.val + 1 = b.val ∨ b.val + 1 = a.val at h
  rcases h with h | h
  · exact path_edge_not_tough W k a b h.symm
  · rw [Sym2.eq_swap]
    exact path_edge_not_tough W k b a h.symm

/-! ### Edge classification -/

/-- Every edge of `G` is a path edge or a hub edge. -/
theorem edge_cases {e : Sym2 (V W)} (he : e ∈ (graphOf W).edgeSet) :
    (∃ v w : PV W, PathAdj W v w ∧ e = s(Sum.inr v, Sum.inr w)) ∨
      ∃ (t : P.T) (v : PV W), HubAdj W t v ∧ e = s(Sum.inl t, Sum.inr v) := by
  induction e using Sym2.ind with
  | h x y =>
    rw [SimpleGraph.mem_edgeSet] at he
    rcases x with t | v <;> rcases y with t' | w
    · exact (he : False).elim
    · exact Or.inr ⟨t, w, he, rfl⟩
    · exact Or.inr ⟨t', v, he, Sym2.eq_swap⟩
    · exact Or.inl ⟨v, w, he, rfl⟩

/-- To show that deleting any edge destroys `1`-toughness it suffices to treat hub edges. -/
theorem forall_edge_of_hub
    (h : ∀ (t : P.T) (v : PV W), HubAdj W t v →
      ¬ tough ((graphOf W).deleteEdges {s(Sum.inl t, Sum.inr v)}) 1) :
    ∀ e ∈ (graphOf W).edgeSet, ¬ tough ((graphOf W).deleteEdges {e}) 1 := by
  intro e he
  rcases edge_cases W he with ⟨v, w, hvw, rfl⟩ | ⟨t, v, htv, rfl⟩
  · exact pathAdj_edge_not_tough W hvw
  · exact h t v htv

/-- Hub edges at ordinary paths: endpoint edges go to `X`, internal edges to the letter. -/
theorem hubAdj_inl_cases {i : ZMod P.q} {a : Fin (len W (.inl i) + 2)} {t : P.T}
    (h : HubAdj W t ⟨.inl i, a⟩) :
    (a.val = 0 ∧ (t = .inl (P.epoint i 0) ∨ t = .inl (P.epoint i 1))) ∨
    (a.val = (W.w i).length + 1 ∧ (t = .inl (P.epoint i 2) ∨ t = .inl (P.epoint i 3))) ∨
    ∃ s, ∃ hs : s < (W.w i).length, a.val = s + 1 ∧
      t = .inr ⟨(W.w i)[s], W.getElem_mem_Yset i s hs⟩ := h

/-- Hub edges at special paths go to letters. -/
theorem hubAdj_inr_cases {j : Fin 2} {a : Fin (len W (.inr j) + 2)} {t : P.T}
    (h : HubAdj W t ⟨.inr j, a⟩) : ∃ y : P.Y, t = .inr y := by
  rcases h with ⟨-, h | h⟩ | ⟨-, h | h⟩ | ⟨s, hs, -, h⟩ <;> exact ⟨_, h⟩

end

end Conjectures.Mathoverflow.KriesellDegreeTwo
