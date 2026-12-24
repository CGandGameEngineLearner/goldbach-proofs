import Conjectures.Cuts.Refutee5c3436d2c0458700fba9da9.GraphCount

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Luo–Wu, arXiv:2612.38255 (2026).
-/

/-!
# Kriesell degree-two counterexample: witnesses for edge deletion (Lemma 3.5, Proposition 3.6)

For every edge `e` of `G = graphOf W`, the graph `G - e` is not `1`-tough. Path edges are
done in `GraphConstruct` (`pathAdj_edge_not_tough`). For a hub edge `e`, Luo–Wu choose a set
`U` of surviving hubs and delete

* the hubs outside `U`, and
* the *marked* vertices (path vertices adjacent in `G - e` to `U`) on the *inactive* paths.

A path is inactive if it has no marked endpoint and no two consecutive marked positions.

**Lemma 3.5** (`GraphWitness.lemma_3_5`). Let `act` be a set of paths with `|act| ≤ |U|`
such that every path outside `act` is inactive. Then the witness set `S = W_e` satisfies
`c((G - e) - S) ≥ |S| + 1`. By Lemma 3.1 (`lemma_3_1`),
`c + ∑ a(P) = |S| + ℓ + z + b_all`, where `ℓ + z = |U|` and `b_all ≥ 1`. An inactive path has
`a(P) = 0` and a path in `act` keeps all its vertices, so `a(P) ≤ 1`. This inequality is the
part of the lemma that refutes toughness; the connectivity hypothesis of the paper (which gives
equality) is not needed.

**Proposition 3.6** (Table 1). The choices of `U` and `act`:

| deleted edge | `U` | `act` |
|---|---|---|
| `y` – vertex of `Q_j` | `{y}` | `{Q_{3-j}}` |
| `y` – internal vertex of `P_i` | `{y, y'}` (private pair, (W1)) | `{Q_1, Q_2}` |
| `x` – endpoint of `P_i` | `{x} ∪ L_{x,i}` | `D(x) \ {i}` and `Q_1, Q_2` |

Main results: `edge_delete_not_tough` and `minimal_of_tough`.
-/

namespace Conjectures.Mathoverflow.KriesellDegreeTwo

open Finset

noncomputable section

variable {P : Params} (W : WordFamily P)

namespace GraphWitness

/-! ### Marked vertices, inactive paths and the witness set -/

/-- The path vertex `v` is adjacent in `H` to a hub of `U`. -/
def Marked (H : SimpleGraph (V W)) (U : Finset P.T) (v : PV W) : Prop :=
  ∃ t ∈ U, H.Adj (Sum.inr v) (Sum.inl t)

/-- The path `k` has no marked endpoint and no two consecutive marked positions. -/
structure Inactive (H : SimpleGraph (V W)) (U : Finset P.T) (k : P.PathIdx) : Prop where
  endpt : ∀ a : Fin (len W k + 2), (a.val = 0 ∨ a.val = len W k + 1) →
    ¬ Marked W H U ⟨k, a⟩
  consec : ∀ a b : Fin (len W k + 2), b.val = a.val + 1 → Marked W H U ⟨k, a⟩ →
    ¬ Marked W H U ⟨k, b⟩

/-- The witness set `W_e`: the hubs outside `U` and the marked vertices of the paths outside
`act`. -/
def wset (H : SimpleGraph (V W)) (U : Finset P.T) (act : Finset P.PathIdx) : Set (V W) :=
  {u | Sum.elim (fun t => t ∉ U) (fun v => v.1 ∉ act ∧ Marked W H U v) u}

section Witness

variable {H : SimpleGraph (V W)} {U : Finset P.T} {act : Finset P.PathIdx}

theorem inl_mem_wset {t : P.T} : (Sum.inl t : V W) ∈ wset W H U act ↔ t ∉ U := Iff.rfl

theorem inr_mem_wset {v : PV W} :
    (Sum.inr v : V W) ∈ wset W H U act ↔ v.1 ∉ act ∧ Marked W H U v := Iff.rfl

open Classical in
/-- An inactive path outside `act` has `a(P) = h_P + j_P + d_P = 0`. -/
theorem aP_eq_zero {k : P.PathIdx} (hk : k ∉ act) (hin : Inactive W H U k) :
    aP W (wset W H U act) H k = 0 := by
  have hmem : ∀ a : Fin (len W k + 2), (Sum.inr ⟨k, a⟩ : V W) ∈ wset W H U act →
      Marked W H U ⟨k, a⟩ := fun a h => ((inr_mem_wset W).mp h).2
  have h0 : ¬ delAt W (wset W H U act) k 0 := fun ⟨hb, h⟩ =>
    hin.endpt ⟨0, hb⟩ (Or.inl rfl) (hmem _ h)
  have h1 : ¬ delAt W (wset W H U act) k (len W k + 1) := fun ⟨hb, h⟩ =>
    hin.endpt ⟨_, hb⟩ (Or.inr rfl) (hmem _ h)
  have hh : hP W (wset W H U act) k = 0 := by simp [hP, h0, h1]
  have hj : jP W (wset W H U act) k = 0 := by
    rw [jP, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro a - ⟨ha, hb, hb'⟩
    exact hin.consec a ⟨a.val + 1, hb⟩ rfl (hmem a ((delAt_iff W _).mp ha)) (hmem _ hb')
  have hd : dP W (wset W H U act) H k = 0 := by
    rw [dP, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro _ - ⟨-, a, hrun, t, ht, hadj⟩
    have htU : t ∈ U := by
      by_contra hne
      exact ht ((inl_mem_wset W).mpr hne)
    exact notMem_of_inRun W _ hrun hrun.1 le_rfl ((inr_mem_wset W).mpr ⟨hk, t, htU, hadj⟩)
  rw [aP, hh, hj, hd]

open Classical in
/-- A path of `act` loses no vertex, so `a(P) = 1 - f_P ≤ 1`. -/
theorem aP_le_one {k : P.PathIdx} (hk : k ∈ act) : aP W (wset W H U act) H k ≤ 1 := by
  have hR : Rset W (wset W H U act) k = ∅ := by
    rw [Rset, Finset.filter_eq_empty_iff]
    intro _ _ h
    exact ((inr_mem_wset W).mp h).1 hk
  have := aP_eq W (wset W H U act) H k
  rw [hR, Finset.card_empty] at this
  omega

open Classical in
/-- The surviving hubs are exactly `U`: `ℓ + z = |U|`. -/
theorem card_Lset_add_card_Zset :
    (Lset W (wset W H U act)).card + (Zset W (wset W H U act)).card = U.card := by
  have hL : (Lset W (wset W H U act)).card =
      ∑ y : P.Y, if (Sum.inr y : P.T) ∈ U then 1 else 0 := by
    rw [Lset, Finset.card_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : (Sum.inr y : P.T) ∈ U <;> simp [h, inl_mem_wset]
  have hZ : (Zset W (wset W H U act)).card =
      ∑ x : P.X, if (Sum.inl x : P.T) ∈ U then 1 else 0 := by
    rw [Zset, Finset.card_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : (Sum.inl x : P.T) ∈ U <;> simp [h, inl_mem_wset]
  have hU : U.card = ∑ t : P.T, if t ∈ U then 1 else 0 := by
    rw [← Finset.card_filter]
    congr 1
    ext t
    simp
  rw [hL, hZ, hU, Fintype.sum_sum_type]
  exact add_comm _ _

/-- **Lemma 3.5** (counting part). If every path outside `act` is inactive and
`|act| ≤ |U|`, then `c(H - W_e) ≥ |W_e| + 1`. -/
theorem lemma_3_5 (hH : PathLike W H) (hU : U.Nonempty) (hcard : act.card ≤ U.card)
    (hin : ∀ k, k ∉ act → Inactive W H U k) :
    (wset W H U act).ncard + 1 ≤ Nat.card (H.induce (wset W H U act)ᶜ).ConnectedComponent := by
  have h31 := lemma_3_1 W (wset W H U act) H hH
  have hsum : ∑ k, aP W (wset W H U act) H k ≤ act.card := by
    calc ∑ k, aP W (wset W H U act) H k = ∑ k ∈ act, aP W (wset W H U act) H k :=
          (Finset.sum_subset (Finset.subset_univ act)
            fun k _ hk => aP_eq_zero W hk (hin k hk)).symm
      _ ≤ act.card • 1 := Finset.sum_le_card_nsmul _ _ _ fun k hk => aP_le_one W hk
      _ = act.card := by rw [smul_eq_mul, mul_one]
  have hLZ := card_Lset_add_card_Zset W (H := H) (U := U) (act := act)
  have hball : 0 < ball W (wset W H U act) H := by
    obtain ⟨t, ht⟩ := hU
    have htS : (Sum.inl t : V W) ∉ wset W H U act := fun h => (inl_mem_wset W).mp h ht
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, ⟨Sum.inl t, htS⟩, ⟨t, rfl⟩, rfl⟩
  omega

/-- **Lemma 3.5** (witness criterion): under the hypotheses of `lemma_3_5`, if some hub lies
outside `U`, then `H` is not `1`-tough. -/
theorem not_tough_of_witness (hH : PathLike W H) (hU : U.Nonempty) {t₀ : P.T} (ht₀ : t₀ ∉ U)
    (hcard : act.card ≤ U.card) (hin : ∀ k, k ∉ act → Inactive W H U k) : ¬ tough H 1 := by
  intro htough
  have hc := lemma_3_5 W hH hU hcard hin
  have hS : 0 < (wset W H U act).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨Sum.inl t₀, (inl_mem_wset W).mpr ht₀⟩
  have h := htough (wset W H U act) (by omega)
  rw [one_mul] at h
  have h' : Nat.card (H.induce (wset W H U act)ᶜ).ConnectedComponent ≤
      (wset W H U act).ncard := by exact_mod_cast h
  omega

end Witness

/-! ### Marked vertices in `G - e` -/

theorem marked_hubAdj {F : Set (Sym2 (V W))} {U : Finset P.T} {v : PV W}
    (h : Marked W ((graphOf W).deleteEdges F) U v) : ∃ t ∈ U, HubAdj W t v := by
  obtain ⟨t, ht, hadj⟩ := h
  exact ⟨t, ht, (SimpleGraph.deleteEdges_adj.mp hadj).1⟩

/-- A vertex marked in `G - e` is adjacent to a hub of `U` by an edge other than `e`. -/
theorem marked_del {t₀ : P.T} {v₀ v : PV W} {U : Finset P.T}
    (h : Marked W ((graphOf W).deleteEdges {s(Sum.inl t₀, Sum.inr v₀)}) U v) :
    ∃ t ∈ U, HubAdj W t v ∧ (v = v₀ → t ≠ t₀) := by
  obtain ⟨t, ht, hadj⟩ := h
  rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hadj
  refine ⟨t, ht, hadj.1, fun hv htt => hadj.2 ?_⟩
  subst hv htt
  exact Sym2.eq_swap

theorem marked_single {y : P.Y} {v₀ v : PV W}
    (hm : Marked W ((graphOf W).deleteEdges {s(Sum.inl (.inr y), Sum.inr v₀)}) {.inr y} v) :
    HubAdj W (.inr y) v ∧ v ≠ v₀ := by
  obtain ⟨t, ht, hadj, hne⟩ := marked_del W hm
  rw [Finset.mem_singleton] at ht
  subst ht
  exact ⟨hadj, fun hv => hne hv rfl⟩

/-- An internal path vertex has exactly one hub neighbour, its letter. -/
theorem hubAdj_internal {t : P.T} {k : P.PathIdx} {a : Fin (len W k + 2)}
    (h : HubAdj W t ⟨k, a⟩) (h0 : a.val ≠ 0) (h1 : a.val ≠ len W k + 1) :
    ∃ s, ∃ hs : s < len W k, a.val = s + 1 ∧
      t = .inr ⟨(word W k)[s], word_mem_Yset W k s hs⟩ := by
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ | h
  · exact absurd h h0
  · exact absurd h h1
  · exact h

/-- Marked vertices of an ordinary path: endpoints are marked only by hubs in `X`, internal
vertices by their letter. -/
theorem marked_ord {F : Set (Sym2 (V W))} {U : Finset P.T} {i : ZMod P.q}
    {b : Fin (len W (.inl i) + 2)} (hm : Marked W ((graphOf W).deleteEdges F) U ⟨.inl i, b⟩) :
    (∃ x : P.X, (Sum.inl x : P.T) ∈ U ∧ HubAdj W (.inl x) ⟨.inl i, b⟩) ∨
      ∃ u, ∃ hu : u < (W.w i).length, b.val = u + 1 ∧
        (Sum.inr ⟨(W.w i)[u], W.getElem_mem_Yset i u hu⟩ : P.T) ∈ U := by
  obtain ⟨t, htU, ht⟩ := marked_hubAdj W hm
  rcases t with x | y
  · exact Or.inl ⟨x, htU, ht⟩
  · rcases hubAdj_inl_cases W ht with ⟨-, h | h⟩ | ⟨-, h | h⟩ | ⟨u, hu, hb, h⟩
    · exact (Sum.inr_ne_inl h).elim
    · exact (Sum.inr_ne_inl h).elim
    · exact (Sum.inr_ne_inl h).elim
    · exact (Sum.inr_ne_inl h).elim
    · rw [h] at htU
      exact Or.inr ⟨u, hu, hb, htU⟩

/-- An ordinary path is inactive if every marked vertex is internal with a letter position
satisfying `M`, and `M` never holds at two consecutive positions. -/
theorem inactive_ord_of {H : SimpleGraph (V W)} {U : Finset P.T} {i : ZMod P.q}
    (M : ℕ → Prop)
    (hlet : ∀ b : Fin (len W (.inl i) + 2), Marked W H U ⟨.inl i, b⟩ →
      ∃ u, u < (W.w i).length ∧ b.val = u + 1 ∧ M u)
    (hcons : ∀ u, u + 1 < (W.w i).length → M u → M (u + 1) → False) :
    Inactive W H U (.inl i) where
  endpt b hb hm := by
    obtain ⟨u, hu, hbu, -⟩ := hlet b hm
    have hl : len W (.inl i) = (W.w i).length := rfl
    omega
  consec b b' hbb' hm hm' := by
    obtain ⟨u, -, hbu, hM⟩ := hlet b hm
    obtain ⟨u', hu', hbu', hM'⟩ := hlet b' hm'
    obtain rfl : u' = u + 1 := by omega
    exact hcons u hu' hM hM'

/-! ### The special paths -/

theorem sp_inj {j : Fin 2} {u u' : ℕ} (hu : u < (P.Yset \ P.sblock j).toList.length)
    (hu' : u' < (P.Yset \ P.sblock j).toList.length)
    (h : (P.Yset \ P.sblock j).toList[u] = (P.Yset \ P.sblock j).toList[u']) : u = u' := by
  have := List.nodup_iff_injective_getElem.mp (Finset.nodup_toList (P.Yset \ P.sblock j))
    (a₁ := ⟨u, hu⟩) (a₂ := ⟨u', hu'⟩) h
  exact Fin.mk.inj_iff.mp this

theorem sp_notMem {j : Fin 2} {u : ℕ} (hu : u < (P.Yset \ P.sblock j).toList.length) :
    (P.Yset \ P.sblock j).toList[u] ∉ P.sblock j :=
  (Finset.mem_sdiff.mp (Finset.mem_toList.mp (List.getElem_mem hu))).2

/-- The letter at an internal position `b` of `Q_j` is the `(b - 1) / 2`-th letter of
`Y \ B_j`. -/
theorem special_int {y : P.Y} {j : Fin 2} {b : Fin (len W (.inr j) + 2)}
    (h : HubAdj W (.inr y) ⟨.inr j, b⟩) (h0 : b.val ≠ 0) (h1 : b.val ≠ len W (.inr j) + 1) :
    ∃ hu : (b.val - 1) / 2 < (P.Yset \ P.sblock j).toList.length,
      (P.Yset \ P.sblock j).toList[(b.val - 1) / 2] = y.1 := by
  obtain ⟨s, hs, hb, ht⟩ := hubAdj_internal W h h0 h1
  have hy : y.1 = (word W (.inr j))[s] := congrArg Subtype.val (Sum.inr_injective ht)
  have hl := len_inr W j
  obtain rfl : s = b.val - 1 := by omega
  refine ⟨by omega, ?_⟩
  rw [hy]
  simp only [word_inr, getElem_dbl]

/-- A letter at an endpoint of `Q_j` is a point of `B_j`: `bpt j c` with `c < 2` at position
`0` and `c ≥ 2` at the last position. -/
theorem special_end {y : P.Y} {j : Fin 2} {b : Fin (len W (.inr j) + 2)}
    (h : HubAdj W (.inr y) ⟨.inr j, b⟩) (hb : b.val = 0 ∨ b.val = len W (.inr j) + 1) :
    ∃ c : Fin 4, P.bpt j c = y.1 ∧ (b.val = 0 → c.val < 2) ∧ (b.val ≠ 0 → 2 ≤ c.val) := by
  rcases h with ⟨h0, h | h⟩ | ⟨h0, h | h⟩ | ⟨s, hs, h0, -⟩
  · change b.val = 0 at h0
    simp only [Params.ends_inr, Sum.inr.injEq] at h
    exact ⟨0, (congrArg Subtype.val h).symm, fun _ => by decide, fun h' => absurd h0 h'⟩
  · change b.val = 0 at h0
    simp only [Params.ends_inr, Sum.inr.injEq] at h
    exact ⟨1, (congrArg Subtype.val h).symm, fun _ => by decide, fun h' => absurd h0 h'⟩
  · change b.val = len W (.inr j) + 1 at h0
    simp only [Params.ends_inr, Sum.inr.injEq] at h
    exact ⟨2, (congrArg Subtype.val h).symm, fun h' => by omega, fun _ => by decide⟩
  · change b.val = len W (.inr j) + 1 at h0
    simp only [Params.ends_inr, Sum.inr.injEq] at h
    exact ⟨3, (congrArg Subtype.val h).symm, fun h' => by omega, fun _ => by decide⟩
  · change b.val = s + 1 at h0
    change s < len W (.inr j) at hs
    omega

/-- **Table 1, row 1, the path `Q_j` itself.** After deleting `y – v` with `v` on `Q_j`, the
path `Q_j` has no marked endpoint and no two consecutive marked positions. -/
theorem inactive_special {y : P.Y} {j : Fin 2} {a : Fin (len W (.inr j) + 2)}
    (h : HubAdj W (.inr y) ⟨.inr j, a⟩) :
    Inactive W ((graphOf W).deleteEdges {s(Sum.inl (.inr y), Sum.inr ⟨.inr j, a⟩)}) {.inr y}
      (.inr j) := by
  -- a vertex of `Q_j` adjacent to a point of `B_j` is an endpoint
  have hend_of : ∀ c : Fin 4, P.bpt j c = y.1 → ∀ b : Fin (len W (.inr j) + 2),
      HubAdj W (.inr y) ⟨.inr j, b⟩ → b.val = 0 ∨ b.val = len W (.inr j) + 1 := by
    intro c hc b hb
    by_contra hcon
    obtain ⟨hu, hlu⟩ := special_int W hb (not_or.mp hcon).1 (not_or.mp hcon).2
    exact sp_notMem hu (by rw [hlu, ← hc]; exact P.bpt_mem j c)
  have hend : ∀ b : Fin (len W (.inr j) + 2), (b.val = 0 ∨ b.val = len W (.inr j) + 1) →
      ¬ Marked W ((graphOf W).deleteEdges {s(Sum.inl (.inr y), Sum.inr ⟨.inr j, a⟩)})
        {.inr y} ⟨.inr j, b⟩ := by
    intro b hb hm
    obtain ⟨hbadj, hne⟩ := marked_single W hm
    have hne' : b.val ≠ a.val := fun e => hne ((sigma_eq_iff W).mpr ⟨rfl, e⟩)
    obtain ⟨c, hc, hc0, hc1⟩ := special_end W hbadj hb
    have ha := hend_of c hc a h
    obtain ⟨c', hc', hc0', hc1'⟩ := special_end W h ha
    obtain rfl : c = c' := P.bpt_injective j (hc.trans hc'.symm)
    by_cases hb0 : b.val = 0
    · have h1 := hc0 hb0
      have h2 := hc1' (by omega)
      omega
    · have h1 := hc1 hb0
      have h2 := hc0' (by omega)
      omega
  refine ⟨hend, fun b b' hbb' hm hm' => ?_⟩
  by_cases hb0 : b.val = 0
  · exact hend b (Or.inl hb0) hm
  by_cases hb1 : b'.val = len W (.inr j) + 1
  · exact hend b' (Or.inr hb1) hm'
  obtain ⟨hbadj, hne⟩ := marked_single W hm
  obtain ⟨hbadj', hne2⟩ := marked_single W hm'
  have hb'lt := b'.isLt
  obtain ⟨hu, hlu⟩ := special_int W hbadj hb0 (by omega)
  obtain ⟨hu', hlu'⟩ := special_int W hbadj' (by omega) hb1
  have hne1 : b.val ≠ a.val := fun e => hne ((sigma_eq_iff W).mpr ⟨rfl, e⟩)
  have hne1' : b'.val ≠ a.val := fun e => hne2 ((sigma_eq_iff W).mpr ⟨rfl, e⟩)
  by_cases ha : a.val = 0 ∨ a.val = len W (.inr j) + 1
  · obtain ⟨c, hc, -, -⟩ := special_end W h ha
    rcases hend_of c hc b hbadj with h' | h' <;> omega
  · obtain ⟨hua, hlua⟩ := special_int W h (not_or.mp ha).1 (not_or.mp ha).2
    have e1 := sp_inj hu hu' (hlu.trans hlu'.symm)
    have e2 := sp_inj hu hua (hlu.trans hlua.symm)
    omega

/-! ### Table 1 -/

/-- **Table 1, row 1.** `U = {y}`; the only active path is the other special path. -/
theorem row1 {y : P.Y} {j : Fin 2} {a : Fin (len W (.inr j) + 2)}
    (h : HubAdj W (.inr y) ⟨.inr j, a⟩) :
    ¬ tough ((graphOf W).deleteEdges {s(Sum.inl (.inr y), Sum.inr ⟨.inr j, a⟩)}) 1 := by
  obtain ⟨j', hj'⟩ := exists_ne_fin2 j
  have key : ∀ a b c : Fin 2, b ≠ a → c ≠ b → c = a := by decide
  refine not_tough_of_witness W (pathLike_deleteEdges_hub W _ _) (U := {Sum.inr y})
    (act := {Sum.inr j'}) (Finset.singleton_nonempty _) (t₀ := Sum.inl (0, 0)) (by simp)
    (by simp) ?_
  intro k hk
  rcases k with i | j''
  · refine inactive_ord_of W (fun u => ∃ hu : u < (W.w i).length, (W.w i)[u] = y.1) ?_ ?_
    · intro b hm
      rcases marked_ord W hm with ⟨x, hx, -⟩ | ⟨u, hu, hb, hmem⟩
      · simp at hx
      · exact ⟨u, hu, hb, hu,
          congrArg Subtype.val (Sum.inr_injective (Finset.mem_singleton.mp hmem))⟩
    · rintro u hu ⟨_, h1⟩ ⟨_, h2⟩
      exact W.ne_succ i u hu (h1.trans h2.symm)
  · have hne : j'' ≠ j' := fun e => hk (by rw [e]; exact Finset.mem_singleton_self _)
    obtain rfl := key j j' j'' hj' hne
    exact inactive_special W h

theorem w_ne_of_adj {i : ZMod P.q} {s s' : ℕ} (hs : s < (W.w i).length)
    (hs' : s' < (W.w i).length) (hadj : s' + 1 = s ∨ s + 1 = s') :
    (W.w i)[s] ≠ (W.w i)[s'] := by
  rcases hadj with rfl | rfl
  · exact (W.ne_succ i s' hs).symm
  · exact W.ne_succ i s hs'

/-- **Table 1, row 2.** For the internal vertex at letter position `s` of `P_i`, let `s'` be
the position paired with it by (W1). Then `U = {y, y'}` with `y = w_i(s)`, `y' = w_i(s')`, and
the active paths are `Q_1, Q_2`. -/
theorem row2 {i : ZMod P.q} {a : Fin (len W (.inl i) + 2)} {t : P.T}
    {s : ℕ} (hs : s < (W.w i).length) (ha : a.val = s + 1)
    (ht : t = .inr ⟨(W.w i)[s], W.getElem_mem_Yset i s hs⟩) :
    ¬ tough ((graphOf W).deleteEdges {s(Sum.inl t, Sum.inr ⟨.inl i, a⟩)}) 1 := by
  obtain ⟨s', hs', hadj, hocc⟩ := W.priv i s hs
  have hyy := w_ne_of_adj W hs hs' hadj
  obtain ⟨y, hy⟩ : ∃ y : P.Y, y.1 = (W.w i)[s] := ⟨⟨_, W.getElem_mem_Yset i s hs⟩, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y : P.Y, y.1 = (W.w i)[s'] := ⟨⟨_, W.getElem_mem_Yset i s' hs'⟩, rfl⟩
  have ht' : t = Sum.inr y := ht.trans (congrArg Sum.inr (Subtype.ext hy.symm))
  subst ht'
  have hU : (Sum.inr y : P.T) ≠ Sum.inr y' := fun e =>
    hyy (hy.symm.trans ((congrArg Subtype.val (Sum.inr_injective e)).trans hy'))
  have hA : (Sum.inr 0 : P.PathIdx) ≠ Sum.inr 1 := Sum.inr_injective.ne (by decide)
  refine not_tough_of_witness W (pathLike_deleteEdges_hub W _ _) (U := {Sum.inr y, Sum.inr y'})
    (act := {Sum.inr 0, Sum.inr 1}) (Finset.insert_nonempty _ _) (t₀ := Sum.inl (0, 0))
    (by simp) ((Finset.card_pair hA).trans (Finset.card_pair hU).symm).le ?_
  intro k hk
  rcases k with i'' | j
  · refine inactive_ord_of W (fun u => ∃ hu : u < (W.w i'').length,
      ((W.w i'')[u] = y.1 ∨ (W.w i'')[u] = y'.1) ∧ (i'' = i → u ≠ s)) ?_ ?_
    · intro b hm
      obtain ⟨t', ht'U, ht', hne⟩ := marked_del W hm
      rcases hubAdj_inl_cases W ht' with ⟨-, rfl | rfl⟩ | ⟨-, rfl | rfl⟩ | ⟨u, hu, hb, rfl⟩
      · simp at ht'U
      · simp at ht'U
      · simp at ht'U
      · simp at ht'U
      · refine ⟨u, hu, hb, hu, ?_, fun hii hus => ?_⟩
        · rw [Finset.mem_insert, Finset.mem_singleton] at ht'U
          rcases ht'U with e | e
          · exact Or.inl (congrArg Subtype.val (Sum.inr_injective e))
          · exact Or.inr (congrArg Subtype.val (Sum.inr_injective e))
        · subst hii
          subst hus
          exact hne ((sigma_eq_iff W).mpr ⟨rfl, (by omega : b.val = a.val)⟩)
            (congrArg Sum.inr (Subtype.ext hy.symm))
    · rintro u hu ⟨_, h1, hn1⟩ ⟨_, h2, hn2⟩
      rw [hy, hy'] at h1 h2
      obtain ⟨hk', hum⟩ := W.hit_pair_unique hs hs' hadj hocc hu h1 h2
      have := hn1 hk'
      have := hn2 hk'
      omega
  · rcases fin2_cases j with rfl | rfl <;> simp at hk

/-- **Table 1, row 3.** For the endpoint of `P_i` joined to `x` (`i ∈ D(x)`),
`U = {x} ∪ L_{x,i}`; the active paths are `P_{i'}` for `i' ∈ D(x) \ {i}` and `Q_1, Q_2`. -/
theorem row3 {x : P.X} {i : ZMod P.q} (hi : i ∈ P.D x) :
    ¬ tough ((graphOf W).deleteEdges {s(Sum.inl (.inl x), Sum.inr ⟨.inl i, xend W i x⟩)}) 1 := by
  have hsub : ∀ y ∈ W.Ldes x i, y ∈ P.Yset := fun y hy => W.Ldes_subset x i hi hy
  have key : ∀ c : Fin 4, c + 1 ≠ c := by decide
  refine not_tough_of_witness W (pathLike_deleteEdges_hub W _ _)
    (U := ({x} : Finset P.X).disjSum ((W.Ldes x i).subtype (· ∈ P.Yset)))
    (act := ((P.D x).erase i).disjSum (Finset.univ : Finset (Fin 2)))
    ⟨Sum.inl x, Finset.inl_mem_disjSum.mpr (Finset.mem_singleton_self x)⟩
    (t₀ := Sum.inl (x.1 + 1, x.2))
    (fun h => key x.1 (congrArg Prod.fst (Finset.mem_singleton.mp (Finset.inl_mem_disjSum.mp h))))
    ?_ ?_
  · rw [Finset.card_disjSum, Finset.card_disjSum, Finset.card_singleton, Finset.card_univ,
      Fintype.card_fin, P.card_D_erase hi, Finset.card_subtype, Finset.filter_true_of_mem hsub,
      W.card_Ldes x i hi]
    have := P.forty_le_d x
    omega
  rintro (i' | j) hk
  · refine inactive_ord_of W (fun u => ∃ hu : u < (W.w i').length, (W.w i')[u] ∈ W.Ldes x i)
      ?_ ?_
    · intro b hm
      obtain ⟨t', ht'U, ht', hne⟩ := marked_del W hm
      rcases t' with x' | y'
      · exfalso
        have hx' : x' = x := Finset.mem_singleton.mp (Finset.inl_mem_disjSum.mp ht'U)
        subst hx'
        obtain ⟨i₂, hi₂, hv⟩ := eq_xend_of_hubAdj W ht'
        rw [sigma_eq_iff] at hv
        obtain ⟨hv1, hv2⟩ := hv
        have hii : i' = i₂ := Sum.inl_injective hv1
        subst hii
        by_cases hieq : i' = i
        · subst hieq
          exact hne ((sigma_eq_iff W).mpr ⟨rfl, hv2⟩) rfl
        · exact hk (Finset.inl_mem_disjSum.mpr (Finset.mem_erase.mpr ⟨hieq, hi₂⟩))
      · have hy' : y'.1 ∈ W.Ldes x i := Finset.mem_subtype.mp (Finset.inr_mem_disjSum.mp ht'U)
        rcases hubAdj_inl_cases W ht' with ⟨-, h' | h'⟩ | ⟨-, h' | h'⟩ | ⟨u, hu, hb, h'⟩
        · exact (Sum.inr_ne_inl h').elim
        · exact (Sum.inr_ne_inl h').elim
        · exact (Sum.inr_ne_inl h').elim
        · exact (Sum.inr_ne_inl h').elim
        · have e : y'.1 = (W.w i')[u] := congrArg Subtype.val (Sum.inr_injective h')
          exact ⟨u, hu, hb, hu, by rw [← e]; exact hy'⟩
    · rintro u hu ⟨_, h1⟩ ⟨_, h2⟩
      have hA : i' ∈ W.A (W.Ldes x i) := W.mem_A.mpr ⟨u, hu, h1, h2⟩
      rw [W.A_Ldes hi] at hA
      exact hk (Finset.inl_mem_disjSum.mpr hA)
  · exact absurd (Finset.inr_mem_disjSum.mpr (Finset.mem_univ j)) hk

end GraphWitness

open GraphWitness in
/-- **Proposition 3.6.** Deleting a hub edge destroys `1`-toughness. -/
theorem hub_edge_not_tough (t : P.T) (v : PV W) (h : HubAdj W t v) :
    ¬ tough ((graphOf W).deleteEdges {s(Sum.inl t, Sum.inr v)}) 1 := by
  obtain ⟨k, a⟩ := v
  rcases k with i | j
  · have hX : ∀ x : P.X, HubAdj W (.inl x) ⟨.inl i, a⟩ →
        ¬ tough ((graphOf W).deleteEdges {s(Sum.inl (.inl x), Sum.inr ⟨.inl i, a⟩)}) 1 := by
      intro x hx
      obtain ⟨i', hi', hv⟩ := eq_xend_of_hubAdj W hx
      rw [hv]
      exact row3 W hi'
    rcases hubAdj_inl_cases W h with ⟨-, rfl | rfl⟩ | ⟨-, rfl | rfl⟩ | ⟨s, hs, ha, ht⟩
    · exact hX _ h
    · exact hX _ h
    · exact hX _ h
    · exact hX _ h
    · exact row2 W hs ha ht
  · obtain ⟨y, rfl⟩ := hubAdj_inr_cases W h
    exact row1 W h

/-- Every edge deletion destroys `1`-toughness. -/
theorem edge_delete_not_tough :
    ∀ e ∈ (graphOf W).edgeSet, ¬ tough ((graphOf W).deleteEdges {e}) 1 :=
  forall_edge_of_hub W (hub_edge_not_tough W)

/-- If `G` is `1`-tough, then `G` is minimally `1`-tough and has no vertex of degree `2`. -/
theorem minimal_of_tough (htough : tough (graphOf W) 1) :
    minimal (graphOf W) 1 ∧
      ∀ (v : V W) [Fintype ((graphOf W).neighborSet v)], (graphOf W).degree v ≠ 2 :=
  ⟨⟨⟨htough, fun _ hs => not_tough_of_gt_one W hs⟩, edge_delete_not_tough W⟩,
    fun v _ => degree_ne_two W v⟩

end

end Conjectures.Mathoverflow.KriesellDegreeTwo
