import Conjectures.Cuts.Refutee5c3436d2c0458700fba9da9.Params
import Conjectures.Cuts.Refutee5c3436d2c0458700fba9da9.Endpoint
import Conjectures.Cuts.Refutee5c3436d2c0458700fba9da9.WordFamily

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Luo–Wu, arXiv:2612.38255 (2026).
-/

/-!
# Kriesell degree-two counterexample: path bounds (Lemmas 3.2 and 3.3)

This file is the one-dimensional part of Section 3 of Luo–Wu.  It does not mention the graph.

A `CutPath H` is a path with vertices `0, …, len + 1` (type `Fin (len + 2)`), the set
`nb v : Finset H` of hub neighbours of each path vertex, and the set `cut` of deleted path
vertices (`R_P = V(P) ∩ S` in the paper).  For a set `U` of surviving hubs:

* `hP` counts the deleted endpoints (`h_P`);
* `jP` counts the path edges whose two ends are deleted (`j_P`);
* `dP U` counts the attached segments (`d_P`): the segments of `P − R_P` with a neighbour in `U`;
* `aP U = hP + jP + dP U` is `a(P)` of Lemma 3.1.

A segment is identified by `seg v`, the number of deleted vertices before `v`: two surviving
vertices lie in the same segment exactly when `seg` agrees (`seg_eq_iff`).

The components of `G − S` enter only through a map `part : H → κ` (the component of a
surviving hub) and the hypothesis `SegCoherent`: the surviving hub neighbours of one segment
lie in one part.

* `hP_eq`, `jP_eq`, `dP_eq_starts` : the same three numbers written with indicator terms,
  first ends of deleted edges, and segment starts;
* `special_path_bound`, `special_paths_bound` : Lemma 3.2;
* `ordinary_path_bound`, `ordinary_path_bound_J`, `ordinary_paths_bound`, `ordinary_paths_M` :
  Lemma 3.3.
-/

namespace Conjectures.Mathoverflow.KriesellDegreeTwo

open Finset

/-! ### Cut paths -/

/-- A path with vertices `0, …, len + 1`, hub neighbourhoods `nb`, and deleted vertices `cut`. -/
structure CutPath (H : Type*) where
  /-- The number of internal vertices. -/
  len : ℕ
  /-- The hub neighbours of each path vertex. -/
  nb : Fin (len + 2) → Finset H
  /-- The deleted path vertices `R_P = V(P) ∩ S`. -/
  cut : Finset (Fin (len + 2))

namespace CutPath

variable {H κ : Type*} (c : CutPath H)

/-- The segment index of `v`: the number of deleted vertices before `v`. -/
def seg (v : Fin (c.len + 2)) : ℕ := (c.cut.filter fun w => w < v).card

/-- The deleted endpoints. -/
def cutEnds : Finset (Fin (c.len + 2)) := c.cut.filter fun v => v.val = 0 ∨ v.val = c.len + 1

/-- The path edges `{s, s + 1}` whose two ends are deleted. -/
def cutEdges : Finset (Fin (c.len + 1)) :=
  univ.filter fun s => s.castSucc ∈ c.cut ∧ s.succ ∈ c.cut

/-- The segment indices of the attached segments. -/
def liveSegs [DecidableEq H] (U : Finset H) : Finset ℕ :=
  (univ.filter fun v => v ∉ c.cut ∧ ∃ y ∈ c.nb v, y ∈ U).image c.seg

/-- `h_P`: the number of deleted endpoints. -/
def hP : ℕ := c.cutEnds.card

/-- `j_P`: the number of path edges with both ends deleted. -/
def jP : ℕ := c.cutEdges.card

/-- `d_P`: the number of attached segments. -/
def dP [DecidableEq H] (U : Finset H) : ℕ := (c.liveSegs U).card

/-- `a(P) = h_P + j_P + d_P`. -/
def aP [DecidableEq H] (U : Finset H) : ℕ := c.hP + c.jP + c.dP U

/-- The surviving hub neighbours of one segment lie in one part. -/
def SegCoherent (U : Finset H) (part : H → κ) : Prop :=
  ∀ u v : Fin (c.len + 2), u ∉ c.cut → v ∉ c.cut → c.seg u = c.seg v →
    ∀ y ∈ c.nb u, y ∈ U → ∀ y' ∈ c.nb v, y' ∈ U → part y = part y'

theorem filter_lt_subset {u v : Fin (c.len + 2)} (huv : u ≤ v) :
    (c.cut.filter fun w => w < u) ⊆ c.cut.filter fun w => w < v := by
  intro w hw
  rw [mem_filter] at hw ⊢
  exact ⟨hw.1, lt_of_lt_of_le hw.2 huv⟩

/-- Two vertices `u ≤ v` have the same segment index iff no vertex in `[u, v)` is deleted. -/
theorem seg_eq_iff {u v : Fin (c.len + 2)} (huv : u ≤ v) :
    c.seg u = c.seg v ↔ ∀ w, u ≤ w → w < v → w ∉ c.cut := by
  constructor
  · intro h w huw hwv hw
    have heq : (c.cut.filter fun w => w < u) = c.cut.filter fun w => w < v :=
      eq_of_subset_of_card_le (c.filter_lt_subset huv) (le_of_eq h.symm)
    have hmem : w ∈ c.cut.filter fun w => w < v := mem_filter.2 ⟨hw, hwv⟩
    rw [← heq, mem_filter] at hmem
    exact absurd hmem.2 (not_lt.2 huw)
  · intro h
    unfold seg
    congr 1
    ext w
    rw [mem_filter, mem_filter]
    constructor
    · rintro ⟨hw, hwu⟩
      exact ⟨hw, lt_of_lt_of_le hwu huv⟩
    · rintro ⟨hw, hwv⟩
      refine ⟨hw, ?_⟩
      by_contra hwu
      exact h w (not_lt.1 hwu) hwv hw

/-! #### Other forms of `h_P`, `j_P`, `d_P` -/

/-- `s` is the first vertex of a segment. -/
abbrev IsStart (s : Fin (c.len + 2)) : Prop :=
  s ∉ c.cut ∧ (s.val = 0 ∨ ∃ w ∈ c.cut, w.val + 1 = s.val)

/-- `h_P` as two indicator terms, one for each endpoint. -/
theorem hP_eq : c.hP = (if (0 : Fin (c.len + 2)) ∈ c.cut then 1 else 0) +
    (if Fin.last (c.len + 1) ∈ c.cut then 1 else 0) := by
  have hne : (0 : Fin (c.len + 2)) ≠ Fin.last (c.len + 1) := by
    intro h
    have h' := congrArg Fin.val h
    rw [Fin.val_zero, Fin.val_last] at h'
    omega
  have key : c.cutEnds = (c.cut.filter fun v => v = 0) ∪
      c.cut.filter fun v => v = Fin.last (c.len + 1) := by
    ext v
    rw [cutEnds, mem_filter, mem_union, mem_filter, mem_filter, Fin.ext_iff, Fin.ext_iff,
      Fin.val_zero, Fin.val_last]
    tauto
  rw [hP, key, card_union_of_disjoint (disjoint_filter.2 fun v _ (h0 : v = 0)
    (hl : v = Fin.last (c.len + 1)) => hne (h0.symm.trans hl)),
    filter_eq', filter_eq']
  split_ifs <;> simp

/-- `j_P` indexed by the first end of each deleted edge. -/
theorem jP_eq : c.jP = (univ.filter fun a : Fin (c.len + 2) =>
    a ∈ c.cut ∧ ∃ b ∈ c.cut, b.val = a.val + 1).card := by
  unfold jP cutEdges
  refine card_bij (fun s _ => s.castSucc) ?_ ?_ ?_
  · intro s hs
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hs
    exact mem_filter.2 ⟨mem_univ _, h1, s.succ, h2, rfl⟩
  · intro s _ s' _ h
    exact Fin.castSucc_injective _ h
  · intro a ha
    obtain ⟨-, ha1, b, hb, hab⟩ := mem_filter.1 ha
    have hlt : a.val < c.len + 1 := by
      have := b.isLt
      omega
    have hcs : Fin.castSucc (⟨a.val, hlt⟩ : Fin (c.len + 1)) = a := Fin.ext rfl
    have hsu : Fin.succ (⟨a.val, hlt⟩ : Fin (c.len + 1)) = b := Fin.ext (by rw [hab]; rfl)
    refine ⟨⟨a.val, hlt⟩, mem_filter.2 ⟨mem_univ _, ?_, ?_⟩, hcs⟩
    · rw [hcs]
      exact ha1
    · rw [hsu]
      exact hb

/-- `d_P` as the number of segment starts whose segment contains a vertex with a hub in `U`. -/
theorem dP_eq_starts [DecidableEq H] (U : Finset H) :
    c.dP U = (univ.filter fun s => c.IsStart s ∧ ∃ a, s ≤ a ∧
      (∀ w, s ≤ w → w ≤ a → w ∉ c.cut) ∧ ∃ y ∈ c.nb a, y ∈ U).card := by
  symm
  unfold dP liveSegs
  refine card_bij (fun s _ => c.seg s) ?_ ?_ ?_
  · intro s hs
    obtain ⟨-, a, hsa, hrun, y, hy, hyU⟩ := (mem_filter.1 hs).2
    have hseg : c.seg s = c.seg a := (c.seg_eq_iff hsa).2 fun w h1 h2 => hrun w h1 h2.le
    rw [hseg]
    exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hrun a hsa le_rfl, y, hy, hyU⟩)
  · have key : ∀ s s' : Fin (c.len + 2), c.IsStart s' → s < s' → c.seg s ≠ c.seg s' := by
      intro s s' hs' hlt heq
      rcases hs'.2 with h0 | ⟨w, hw, hws⟩
      · rw [Fin.lt_def] at hlt
        omega
      · refine (c.seg_eq_iff hlt.le).1 heq w ?_ ?_ hw
        · rw [Fin.le_def]
          rw [Fin.lt_def] at hlt
          omega
        · rw [Fin.lt_def]
          omega
    intro s hs s' hs' heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key s s' (mem_filter.1 hs').2.1 h heq
    · exact key s' s (mem_filter.1 hs).2.1 h heq.symm
  · intro σ hσ
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hσ
    obtain ⟨-, hvc, y, hy, hyU⟩ := mem_filter.1 hv
    have hT : (univ.filter fun u : Fin (c.len + 2) =>
        u ≤ v ∧ ∀ w, u ≤ w → w ≤ v → w ∉ c.cut).Nonempty :=
      ⟨v, mem_filter.2 ⟨mem_univ _, le_rfl, fun w h1 h2 => le_antisymm h2 h1 ▸ hvc⟩⟩
    obtain ⟨-, hsv, hrun⟩ := mem_filter.1 (min'_mem _ hT)
    refine ⟨_, mem_filter.2 ⟨mem_univ _, ⟨hrun _ le_rfl hsv, ?_⟩, v, hsv, hrun, y, hy, hyU⟩,
      (c.seg_eq_iff hsv).2 fun w h1 h2 => hrun w h1 h2.le⟩
    by_cases h0 : (min' _ hT).val = 0
    · exact Or.inl h0
    · right
      refine ⟨⟨(min' _ hT).val - 1, by omega⟩, ?_, by simp only; omega⟩
      by_contra hw
      have hmem : (⟨(min' _ hT).val - 1, by omega⟩ : Fin (c.len + 2)) ∈
          univ.filter fun u : Fin (c.len + 2) => u ≤ v ∧ ∀ w, u ≤ w → w ≤ v → w ∉ c.cut := by
        refine mem_filter.2 ⟨mem_univ _, ?_, fun u h1 h2 => ?_⟩
        · rw [Fin.le_def] at hsv ⊢
          simp only
          omega
        · by_cases hu : u.val = (min' _ hT).val - 1
          · have hu' : u = ⟨(min' _ hT).val - 1, by omega⟩ := Fin.ext hu
            rw [hu']
            exact hw
          · refine hrun u ?_ h2
            rw [Fin.le_def] at h1 ⊢
            simp only at h1
            omega
      have hle := min'_le _ _ hmem
      rw [Fin.le_def] at hle
      simp only at hle
      omega

/-- `k` has a private object on the path: a deleted edge whose left end has the single hub
neighbour `y` of part `k`, or a surviving vertex with a surviving hub neighbour of part `k`. -/
def Covers (U : Finset H) (part : H → κ) (k : κ) : Prop :=
  (∃ s ∈ c.cutEdges, ∃ y, c.nb s.castSucc = {y} ∧ y ∈ U ∧ part y = k) ∨
    ∃ v, v ∉ c.cut ∧ ∃ y ∈ c.nb v, y ∈ U ∧ part y = k

/-- Distinct parts that cover objects on a path count distinct deleted edges or attached
segments. -/
theorem card_le_jP_add_dP [DecidableEq H] {U : Finset H} {part : H → κ}
    (hcoh : c.SegCoherent U part) (Q : Finset κ) (hQ : ∀ k ∈ Q, c.Covers U part k) :
    Q.card ≤ c.jP + c.dP U := by
  rw [jP, dP, ← card_disjSum]
  refine card_le_card_of_forall_subsingleton
    (r := fun k o => Sum.elim (fun s => ∃ y, c.nb s.castSucc = {y} ∧ y ∈ U ∧ part y = k)
      (fun σ => ∃ v, v ∉ c.cut ∧ c.seg v = σ ∧ ∃ y ∈ c.nb v, y ∈ U ∧ part y = k) o) ?_ ?_
  · intro k hk
    rcases hQ k hk with ⟨s, hs, y, hy⟩ | ⟨v, hv, y, hy, hyU, hyk⟩
    · exact ⟨Sum.inl s, inl_mem_disjSum.2 hs, y, hy⟩
    · refine ⟨Sum.inr (c.seg v), inr_mem_disjSum.2 ?_, v, hv, rfl, y, hy, hyU, hyk⟩
      exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hv, y, hy, hyU⟩)
  · rintro (s | σ) _ k₁ ⟨-, hk₁⟩ k₂ ⟨-, hk₂⟩
    · obtain ⟨y₁, h₁, -, rfl⟩ := hk₁
      obtain ⟨y₂, h₂, -, rfl⟩ := hk₂
      rw [h₁, singleton_inj] at h₂
      rw [h₂]
    · obtain ⟨v₁, hv₁, hs₁, y₁, hy₁, hU₁, rfl⟩ := hk₁
      obtain ⟨v₂, hv₂, hs₂, y₂, hy₂, hU₂, rfl⟩ := hk₂
      exact hcoh v₁ v₂ hv₁ hv₂ (hs₁.trans hs₂.symm) y₁ hy₁ hU₁ y₂ hy₂ hU₂

/-- Parts whose chosen hub sits at a deleted endpoint: at most two per deleted endpoint. -/
theorem card_le_two_mul_hP [DecidableEq H] {part : H → κ}
    (h0 : (c.nb 0).card ≤ 2) (hl : (c.nb (Fin.last _)).card ≤ 2)
    (Q : Finset κ) (hQ : ∀ k ∈ Q, ∃ e ∈ c.cutEnds, ∃ y ∈ c.nb e, part y = k) :
    Q.card ≤ 2 * c.hP := by
  calc Q.card ≤ (c.cutEnds.biUnion c.nb).card := by
        refine card_le_card_of_forall_subsingleton (r := fun k y => part y = k) ?_ ?_
        · intro k hk
          obtain ⟨e, he, y, hy, hyk⟩ := hQ k hk
          exact ⟨y, mem_biUnion.2 ⟨e, he, hy⟩, hyk⟩
        · intro y _ k₁ hk₁ k₂ hk₂
          exact hk₁.2.symm.trans hk₂.2
    _ ≤ ∑ e ∈ c.cutEnds, (c.nb e).card := card_biUnion_le
    _ ≤ ∑ _e ∈ c.cutEnds, 2 := by
        refine sum_le_sum fun e he => ?_
        rcases (mem_filter.1 he).2 with h | h
        · have he0 : e = 0 := Fin.ext h
          rw [he0]
          exact h0
        · have hel : e = Fin.last _ := Fin.ext h
          rw [hel]
          exact hl
    _ = 2 * c.hP := by rw [sum_const, smul_eq_mul, mul_comm, hP]

theorem one_le_hP {e : Fin (c.len + 2)} (he : e ∈ c.cutEnds) : 1 ≤ c.hP :=
  card_pos.2 ⟨e, he⟩

/-- A surviving hub `y` at an endpoint `e`: the endpoint is deleted, or `part y` covers. -/
theorem endpoint_cases {U : Finset H} {part : H → κ} {e : Fin (c.len + 2)}
    (he : e.val = 0 ∨ e.val = c.len + 1) {y : H} (hy : y ∈ c.nb e) (hyU : y ∈ U) :
    e ∈ c.cutEnds ∨ c.Covers U part (part y) := by
  by_cases hc : e ∈ c.cut
  · exact Or.inl (mem_filter.2 ⟨hc, he⟩)
  · exact Or.inr (Or.inr ⟨e, hc, y, hy, hyU, rfl⟩)

/-- Two consecutive vertices with surviving hubs `y` (the only hub of the left one) and `y'`:
the edge is deleted, or one of the two vertices survives. -/
theorem covers_of_edge {U : Finset H} {part : H → κ} (s : Fin (c.len + 1)) {y y' : H}
    (hy : c.nb s.castSucc = {y}) (hy' : y' ∈ c.nb s.succ) (hyU : y ∈ U) (hyU' : y' ∈ U) :
    c.Covers U part (part y) ∨ c.Covers U part (part y') := by
  by_cases h1 : s.castSucc ∈ c.cut
  · by_cases h2 : s.succ ∈ c.cut
    · exact Or.inl (Or.inl ⟨s, mem_filter.2 ⟨mem_univ _, h1, h2⟩, y, hy, hyU, rfl⟩)
    · exact Or.inr (Or.inr ⟨s.succ, h2, y', hy', hyU', rfl⟩)
  · refine Or.inl (Or.inr ⟨s.castSucc, h1, y, ?_, hyU, rfl⟩)
    rw [hy]
    exact mem_singleton_self y

theorem exists_endpoint {y : H} (hy : y ∈ c.nb 0 ∨ y ∈ c.nb (Fin.last _)) :
    ∃ e : Fin (c.len + 2), (e.val = 0 ∨ e.val = c.len + 1) ∧ y ∈ c.nb e := by
  rcases hy with h | h
  · exact ⟨0, Or.inl rfl, h⟩
  · exact ⟨Fin.last _, Or.inr rfl, h⟩

end CutPath

/-! ### Parts meeting `L`, the set `Z₀`, and the doubled word -/

section Parts

variable {H κ α β : Type*}

/-- The parts met by the hubs `ι y`, `y ∈ L`. -/
def partsOf [DecidableEq κ] (part : H → κ) (ι : α → H) (L : Finset α) : Finset κ :=
  L.image fun y => part (ι y)

/-- `b_j`: the parts meeting `L` all of whose letters in `L` lie in `B`. -/
def blockParts [DecidableEq κ] [DecidableEq α] (part : H → κ) (ι : α → H) (L B : Finset α) :
    Finset κ :=
  partsOf part ι L \ partsOf part ι (L \ B)

/-- `Z₀`: the hubs of `Z` whose part does not meet `L`. -/
def Z0 [DecidableEq κ] (part : H → κ) (ιX : β → H) (ιY : α → H) (L : Finset α)
    (Z : Finset β) : Finset β :=
  Z.filter fun x => part (ιX x) ∉ partsOf part ιY L

/-- All parts of `U = L ∪ Z`; its size is `b_all`. -/
def partsAll [DecidableEq κ] (part : H → κ) (ιX : β → H) (ιY : α → H) (L : Finset α)
    (Z : Finset β) : Finset κ :=
  partsOf part ιY L ∪ partsOf part ιX Z

theorem mem_of_mem_blockParts [DecidableEq κ] [DecidableEq α] {part : H → κ} {ι : α → H}
    {L B : Finset α} {k : κ} (hk : k ∈ blockParts part ι L B) {y : α} (hy : y ∈ L)
    (hyk : part (ι y) = k) : y ∈ B := by
  by_contra hyB
  exact (mem_sdiff.1 hk).2 (mem_image.2 ⟨y, mem_sdiff.2 ⟨hy, hyB⟩, hyk⟩)

theorem blockParts_subset [DecidableEq κ] [DecidableEq α] (part : H → κ) (ι : α → H)
    (L B : Finset α) : blockParts part ι L B ⊆ partsOf part ι L :=
  sdiff_subset

theorem Z0_subset [DecidableEq κ] (part : H → κ) (ιX : β → H) (ιY : α → H) (L : Finset α)
    (Z : Finset β) : Z0 part ιX ιY L Z ⊆ Z :=
  filter_subset _ _

/-- `b_all ≤ b + z₀`. -/
theorem card_partsAll_le [DecidableEq κ] (part : H → κ) (ιX : β → H) (ιY : α → H)
    (L : Finset α) (Z : Finset β) :
    (partsAll part ιX ιY L Z).card ≤ (partsOf part ιY L).card + (Z0 part ιX ιY L Z).card := by
  calc (partsAll part ιX ιY L Z).card
      ≤ (partsOf part ιY L ∪ partsOf part ιX (Z0 part ιX ιY L Z)).card := by
        refine card_le_card (union_subset subset_union_left fun k hk => ?_)
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hk
        by_cases hxL : part (ιX x) ∈ partsOf part ιY L
        · exact mem_union_left _ hxL
        · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.2 ⟨hx, hxL⟩))
    _ ≤ (partsOf part ιY L).card + (partsOf part ιX (Z0 part ιX ιY L Z)).card :=
        card_union_le _ _
    _ ≤ (partsOf part ιY L).card + (Z0 part ιX ιY L Z).card :=
        Nat.add_le_add_left card_image_le _

/-- Every letter of `l` occupies two consecutive positions of `l.flatMap fun a => [a, a]`. -/
theorem exists_double (l : List α) {y : α} (hy : y ∈ l) :
    ∃ s, ∃ hs : s + 1 < (l.flatMap fun a => [a, a]).length,
      (l.flatMap fun a => [a, a])[s] = y ∧ (l.flatMap fun a => [a, a])[s + 1] = y := by
  induction l with
  | nil => simp at hy
  | cons a t ih =>
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨0, by simp, by simp, by simp⟩
    · obtain ⟨s, hs, h1, h2⟩ := ih hy
      refine ⟨s + 1 + 1, by
        simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at hs ⊢
        omega, ?_, ?_⟩
      · simpa using h1
      · simpa using h2

end Parts

/-! ### Path shapes -/

section Shapes

variable {H : Type*}

/-- The shape of a special path `Q_j` (only what Lemma 3.2 uses): each letter of `Y ∖ B` is the
single hub of two consecutive path vertices, and each letter of `B` is a hub of an endpoint,
which has at most two hubs. -/
structure SpecialShape (P : Params) (c : CutPath H) (ιY : ZMod P.q → H)
    (B : Finset (ZMod P.q)) : Prop where
  double : ∀ y ∈ P.Yset \ B, ∃ s : Fin (c.len + 1), c.nb s.castSucc = {ιY y} ∧
    c.nb s.succ = {ιY y}
  endpoint : ∀ y ∈ B, ιY y ∈ c.nb 0 ∨ ιY y ∈ c.nb (Fin.last _)
  card_nb_zero : (c.nb 0).card ≤ 2
  card_nb_last : (c.nb (Fin.last _)).card ≤ 2

/-- The shape of the ordinary path `P_i`: internal vertex `s + 1` has the single hub `w_i(s)`, and
the four endpoint hubs `E_i` sit at the two endpoints. -/
structure OrdinaryShape (P : Params) (W : WordFamily P) (i : ZMod P.q) (c : CutPath H)
    (ιX : P.X → H) (ιY : ZMod P.q → H) : Prop where
  len_eq : c.len = (W.w i).length
  internal : ∀ (v : Fin (c.len + 2)) (s : ℕ) (hs : s < (W.w i).length), v.val = s + 1 →
    c.nb v = {ιY (W.w i)[s]}
  endpoint : ∀ j : Fin 4, ιX (P.epoint i j) ∈ c.nb 0 ∨ ιX (P.epoint i j) ∈ c.nb (Fin.last _)

/-- The special path built from the word `(Y ∖ B).toList.flatMap fun y => [y, y]` has the
special shape. -/
theorem specialShape_of_word (P : Params) (c : CutPath H) (ιY : ZMod P.q → H)
    (B : Finset (ZMod P.q))
    (hlen : c.len = ((P.Yset \ B).toList.flatMap fun a => [a, a]).length)
    (hint : ∀ (v : Fin (c.len + 2)) (s : ℕ)
      (hs : s < ((P.Yset \ B).toList.flatMap fun a => [a, a]).length), v.val = s + 1 →
      c.nb v = {ιY ((P.Yset \ B).toList.flatMap fun a => [a, a])[s]})
    (hend : ∀ y ∈ B, ιY y ∈ c.nb 0 ∨ ιY y ∈ c.nb (Fin.last _))
    (h0 : (c.nb 0).card ≤ 2) (hl : (c.nb (Fin.last _)).card ≤ 2) :
    SpecialShape P c ιY B where
  double y hy := by
    obtain ⟨s, hs, h1, h2⟩ := exists_double _ (mem_toList.2 hy)
    refine ⟨⟨s + 1, by omega⟩, ?_, ?_⟩
    · rw [hint _ s (by omega) rfl, h1]
    · rw [hint _ (s + 1) hs rfl, h2]
  endpoint := hend
  card_nb_zero := h0
  card_nb_last := hl

end Shapes

/-! ### Lemma 3.2: the special paths -/

section Special

variable {H κ : Type*} {P : Params}

/-- Lemma 3.2, one path: `a(Q_j) ≥ b − ⌊b_j / 2⌋`. -/
theorem special_path_bound [DecidableEq H] [DecidableEq κ] {c : CutPath H} {U : Finset H}
    {part : H → κ} (hcoh : c.SegCoherent U part) {ιY : ZMod P.q → H} {B : Finset (ZMod P.q)}
    (hS : SpecialShape P c ιY B) {L : Finset (ZMod P.q)} (hL : L ⊆ P.Yset)
    (hLU : ∀ y ∈ L, ιY y ∈ U) :
    (partsOf part ιY L).card - (blockParts part ιY L B).card / 2 ≤ c.aP U := by
  have hQ1 : partsOf part ιY (L \ B) ⊆ partsOf part ιY L := image_subset_image sdiff_subset
  have hQsplit : (blockParts part ιY L B).card + (partsOf part ιY (L \ B)).card =
      (partsOf part ιY L).card := card_sdiff_add_card_eq_card hQ1
  have hsplit := card_filter_add_card_filter_not
    (s := blockParts part ιY L B) (fun k => ∃ e ∈ c.cutEnds, ∃ y ∈ c.nb e, part y = k)
  have he := c.card_le_two_mul_hP hS.card_nb_zero hS.card_nb_last
    ((blockParts part ιY L B).filter fun k => ∃ e ∈ c.cutEnds, ∃ y ∈ c.nb e, part y = k)
    (fun k hk => (mem_filter.1 hk).2)
  have hcov := c.card_le_jP_add_dP hcoh (partsOf part ιY (L \ B) ∪
    (blockParts part ιY L B).filter fun k => ¬ ∃ e ∈ c.cutEnds, ∃ y ∈ c.nb e, part y = k)
    (by
      intro k hk
      rcases mem_union.1 hk with hk | hk
      · obtain ⟨y, hy, rfl⟩ := mem_image.1 hk
        obtain ⟨hyL, hyB⟩ := mem_sdiff.1 hy
        obtain ⟨s, h1, h2⟩ := hS.double y (mem_sdiff.2 ⟨hL hyL, hyB⟩)
        have hy2 : ιY y ∈ c.nb s.succ := by
          rw [h2]
          exact mem_singleton_self _
        rcases c.covers_of_edge (part := part) s h1 hy2 (hLU y hyL) (hLU y hyL) with h | h <;>
          exact h
      · obtain ⟨hk2, hne⟩ := mem_filter.1 hk
        obtain ⟨y, hyL, rfl⟩ := mem_image.1 (blockParts_subset part ιY L B hk2)
        have hyB := mem_of_mem_blockParts hk2 hyL rfl
        obtain ⟨e, he, hye⟩ := c.exists_endpoint (hS.endpoint y hyB)
        rcases c.endpoint_cases (part := part) he hye (hLU y hyL) with h | h
        · exact absurd ⟨e, h, ιY y, hye, rfl⟩ hne
        · exact h)
  have hdisj : (partsOf part ιY (L \ B) ∪
      (blockParts part ιY L B).filter fun k => ¬ ∃ e ∈ c.cutEnds, ∃ y ∈ c.nb e, part y = k).card
      = (partsOf part ιY (L \ B)).card +
        ((blockParts part ιY L B).filter fun k =>
          ¬ ∃ e ∈ c.cutEnds, ∃ y ∈ c.nb e, part y = k).card := by
    refine card_union_of_disjoint (disjoint_left.2 fun k hk1 hk2 => ?_)
    exact (mem_sdiff.1 (mem_filter.1 hk2).1).2 hk1
  unfold CutPath.aP
  omega

/-- Lemma 3.2: `a(Q₁) + a(Q₂) ≥ 2b − ⌊b/2⌋ ≥ b + 1` (for `b ≥ 1`), and `≥ b + 2` when `b ≥ 2` and
`L ⊄ B₁ ∪ B₂`.  Here `b` is the number of parts meeting `L`. -/
theorem special_paths_bound [DecidableEq H] [DecidableEq κ] {c₁ c₂ : CutPath H}
    {U : Finset H} {part : H → κ} (hcoh₁ : c₁.SegCoherent U part)
    (hcoh₂ : c₂.SegCoherent U part) {ιY : ZMod P.q → H} {B₁ B₂ : Finset (ZMod P.q)}
    (hS₁ : SpecialShape P c₁ ιY B₁) (hS₂ : SpecialShape P c₂ ιY B₂) (hB : Disjoint B₁ B₂)
    {L : Finset (ZMod P.q)} (hL : L ⊆ P.Yset) (hLU : ∀ y ∈ L, ιY y ∈ U) :
    2 * (partsOf part ιY L).card - (partsOf part ιY L).card / 2 ≤ c₁.aP U + c₂.aP U ∧
      (0 < (partsOf part ιY L).card → (partsOf part ιY L).card + 1 ≤ c₁.aP U + c₂.aP U) ∧
      (2 ≤ (partsOf part ιY L).card → (L \ (B₁ ∪ B₂)).Nonempty →
        (partsOf part ιY L).card + 2 ≤ c₁.aP U + c₂.aP U) := by
  have h₁ := special_path_bound hcoh₁ hS₁ hL hLU
  have h₂ := special_path_bound hcoh₂ hS₂ hL hLU
  have hdisj : Disjoint (blockParts part ιY L B₁) (blockParts part ιY L B₂) := by
    refine disjoint_left.2 fun k hk1 hk2 => ?_
    obtain ⟨y, hy, rfl⟩ := mem_image.1 (blockParts_subset part ιY L B₁ hk1)
    exact disjoint_left.1 hB (mem_of_mem_blockParts hk1 hy rfl)
      (mem_of_mem_blockParts hk2 hy rfl)
  have hsum : (blockParts part ιY L B₁).card + (blockParts part ιY L B₂).card ≤
      (partsOf part ιY L).card := by
    rw [← card_union_of_disjoint hdisj]
    exact card_le_card (union_subset (blockParts_subset _ _ _ _) (blockParts_subset _ _ _ _))
  refine ⟨by omega, fun _ => by omega, fun hb2 hne => ?_⟩
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨hy₀L, hy₀B⟩ := mem_sdiff.1 hy₀
  have hk₀ : part (ιY y₀) ∈ partsOf part ιY L := mem_image_of_mem _ hy₀L
  have hsum' : (blockParts part ιY L B₁).card + (blockParts part ιY L B₂).card ≤
      (partsOf part ιY L).card - 1 := by
    rw [← card_union_of_disjoint hdisj, ← card_erase_of_mem hk₀]
    refine card_le_card fun k hk => mem_erase.2 ⟨?_, ?_⟩
    · rintro rfl
      rcases mem_union.1 hk with hk | hk
      · exact hy₀B (mem_union_left _ (mem_of_mem_blockParts hk hy₀L rfl))
      · exact hy₀B (mem_union_right _ (mem_of_mem_blockParts hk hy₀L rfl))
    · rcases mem_union.1 hk with hk | hk <;> exact blockParts_subset _ _ _ _ hk
  omega

end Special

/-! ### Lemma 3.3: the ordinary paths -/

section Ordinary

variable {H κ : Type*} {P : Params}

/-- A label of `A(L)`: some part meeting `L` covers an object on its path. -/
theorem covers_of_mem_A {W : WordFamily P} {i : ZMod P.q} {c : CutPath H} {ιX : P.X → H}
    {ιY : ZMod P.q → H} (hS : OrdinaryShape P W i c ιX ιY) {U : Finset H} {part : H → κ}
    {L : Finset (ZMod P.q)} (hLU : ∀ y ∈ L, ιY y ∈ U) (hi : i ∈ W.A L) :
    ∃ y ∈ L, c.Covers U part (part (ιY y)) := by
  obtain ⟨s, hs, h1, h2⟩ := W.mem_A.1 hi
  have hlt : s + 1 < c.len + 1 := by
    rw [hS.len_eq]
    omega
  have hn1 : c.nb (Fin.castSucc ⟨s + 1, hlt⟩) = {ιY (W.w i)[s]} :=
    hS.internal _ s (by omega) rfl
  have hn2 : c.nb (Fin.succ ⟨s + 1, hlt⟩) = {ιY (W.w i)[s + 1]} :=
    hS.internal _ (s + 1) hs rfl
  have hy2 : ιY (W.w i)[s + 1] ∈ c.nb (Fin.succ ⟨s + 1, hlt⟩) := by
    rw [hn2]
    exact mem_singleton_self _
  rcases c.covers_of_edge (part := part) _ hn1 hy2 (hLU _ h1) (hLU _ h2) with h | h
  · exact ⟨_, h1, h⟩
  · exact ⟨_, h2, h⟩

/-- A hub `x` with `i ∈ D(x)` is a hub of an endpoint of `P_i`. -/
theorem endpoint_of_mem_D {W : WordFamily P} {i : ZMod P.q} {c : CutPath H} {ιX : P.X → H}
    {ιY : ZMod P.q → H} (hS : OrdinaryShape P W i c ιX ιY) {x : P.X} (hx : i ∈ P.D x) :
    ∃ e : Fin (c.len + 2), (e.val = 0 ∨ e.val = c.len + 1) ∧ ιX x ∈ c.nb e := by
  have hxE := P.mem_E_iff.1 (P.mem_D.1 hx)
  have h := hS.endpoint x.1
  rw [hxE] at h
  exact c.exists_endpoint h

/-- Lemma 3.3, one path: `P_i` carries one object for `A(L)` and one for `D(Z₀)`, and they
differ. -/
theorem ordinary_path_bound [DecidableEq H] [DecidableEq κ] {W : WordFamily P} {i : ZMod P.q}
    {c : CutPath H} {ιX : P.X → H} {ιY : ZMod P.q → H} (hS : OrdinaryShape P W i c ιX ιY)
    {U : Finset H} {part : H → κ} (hcoh : c.SegCoherent U part) {L : Finset (ZMod P.q)}
    {Z : Finset P.X} (hLU : ∀ y ∈ L, ιY y ∈ U) (hZU : ∀ x ∈ Z, ιX x ∈ U) :
    (if i ∈ W.A L then 1 else 0) + (if i ∈ P.DZ (Z0 part ιX ιY L Z) then 1 else 0) ≤
      c.aP U := by
  unfold CutPath.aP
  split_ifs with hA hD hD
  · obtain ⟨y, hyL, hcov⟩ := covers_of_mem_A (part := part) hS hLU hA
    obtain ⟨x, hxZ0, hx⟩ := P.mem_DZ.1 hD
    obtain ⟨hxZ, hxL⟩ := mem_filter.1 hxZ0
    obtain ⟨e, he, hxe⟩ := endpoint_of_mem_D hS hx
    rcases c.endpoint_cases (part := part) he hxe (hZU x hxZ) with hend | hcov2
    · have h1 := c.one_le_hP hend
      have h2 := c.card_le_jP_add_dP hcoh {part (ιY y)} (by simpa using hcov)
      rw [card_singleton] at h2
      omega
    · have hne : part (ιY y) ≠ part (ιX x) := fun h => hxL (h ▸ mem_image_of_mem _ hyL)
      have h2 := c.card_le_jP_add_dP hcoh {part (ιY y), part (ιX x)} (by
        intro k hk
        rcases mem_insert.1 hk with rfl | hk
        · exact hcov
        · rw [mem_singleton.1 hk]
          exact hcov2)
      rw [card_pair hne] at h2
      omega
  · obtain ⟨y, -, hcov⟩ := covers_of_mem_A (part := part) hS hLU hA
    have h2 := c.card_le_jP_add_dP hcoh {part (ιY y)} (by simpa using hcov)
    rw [card_singleton] at h2
    omega
  · obtain ⟨x, hxZ0, hx⟩ := P.mem_DZ.1 hD
    obtain ⟨e, he, hxe⟩ := endpoint_of_mem_D hS hx
    rcases c.endpoint_cases (part := part) he hxe (hZU x (mem_filter.1 hxZ0).1) with hend | hcov2
    · have h1 := c.one_le_hP hend
      omega
    · have h2 := c.card_le_jP_add_dP hcoh {part (ιX x)} (by simpa using hcov2)
      rw [card_singleton] at h2
      omega
  · omega

/-- Lemma 3.3, one path: every label of `J = A(L) ∪ D(Z)` has `a(P_i) ≥ 1`. -/
theorem ordinary_path_bound_J [DecidableEq H] {W : WordFamily P} {i : ZMod P.q}
    {c : CutPath H} {ιX : P.X → H} {ιY : ZMod P.q → H} (hS : OrdinaryShape P W i c ιX ιY)
    {U : Finset H} {part : H → κ} (hcoh : c.SegCoherent U part) {L : Finset (ZMod P.q)}
    {Z : Finset P.X} (hLU : ∀ y ∈ L, ιY y ∈ U) (hZU : ∀ x ∈ Z, ιX x ∈ U)
    (hi : i ∈ W.A L ∪ P.DZ Z) : 1 ≤ c.aP U := by
  unfold CutPath.aP
  rcases mem_union.1 hi with hA | hD
  · obtain ⟨y, -, hcov⟩ := covers_of_mem_A (part := part) hS hLU hA
    have h2 := c.card_le_jP_add_dP hcoh {part (ιY y)} (by simpa using hcov)
    rw [card_singleton] at h2
    omega
  · obtain ⟨x, hxZ, hx⟩ := P.mem_DZ.1 hD
    obtain ⟨e, he, hxe⟩ := endpoint_of_mem_D hS hx
    rcases c.endpoint_cases (part := part) he hxe (hZU x hxZ) with hend | hcov2
    · have h1 := c.one_le_hP hend
      omega
    · have h2 := c.card_le_jP_add_dP hcoh {part (ιX x)} (by simpa using hcov2)
      rw [card_singleton] at h2
      omega

theorem card_eq_sum_ite {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ι) :
    s.card = ∑ i, if i ∈ s then 1 else 0 := by
  rw [sum_ite_mem, univ_inter, card_eq_sum_ones]

/-- Lemma 3.3: `∑ a(P_i) ≥ |A(L)| + |D(Z₀)|` and `∑ a(P_i) ≥ |J|`, `J = A(L) ∪ D(Z)`. -/
theorem ordinary_paths_bound [DecidableEq H] [DecidableEq κ] {W : WordFamily P}
    {cs : ZMod P.q → CutPath H} {ιX : P.X → H} {ιY : ZMod P.q → H}
    (hS : ∀ i, OrdinaryShape P W i (cs i) ιX ιY) {U : Finset H} {part : H → κ}
    (hcoh : ∀ i, (cs i).SegCoherent U part) {L : Finset (ZMod P.q)} {Z : Finset P.X}
    (hLU : ∀ y ∈ L, ιY y ∈ U) (hZU : ∀ x ∈ Z, ιX x ∈ U) :
    (W.A L).card + (P.DZ (Z0 part ιX ιY L Z)).card ≤ ∑ i, (cs i).aP U ∧
      (W.A L ∪ P.DZ Z).card ≤ ∑ i, (cs i).aP U := by
  constructor
  · rw [card_eq_sum_ite (W.A L), card_eq_sum_ite (P.DZ _), ← sum_add_distrib]
    exact sum_le_sum fun i _ => ordinary_path_bound (hS i) (hcoh i) hLU hZU
  · calc (W.A L ∪ P.DZ Z).card = ∑ _i ∈ W.A L ∪ P.DZ Z, 1 := card_eq_sum_ones _
      _ ≤ ∑ i ∈ W.A L ∪ P.DZ Z, (cs i).aP U :=
          sum_le_sum fun i hi => ordinary_path_bound_J (hS i) (hcoh i) hLU hZU hi
      _ ≤ ∑ i, (cs i).aP U := sum_le_sum_of_subset (subset_univ _)

/-- Lemma 3.3 in the paper's form: `∑ a(P_i) ≥ M = max {|A(L)| + 10 z₀, |J|}`. -/
theorem ordinary_paths_M [DecidableEq H] [DecidableEq κ] {W : WordFamily P}
    {cs : ZMod P.q → CutPath H} {ιX : P.X → H} {ιY : ZMod P.q → H}
    (hS : ∀ i, OrdinaryShape P W i (cs i) ιX ιY) {U : Finset H} {part : H → κ}
    (hcoh : ∀ i, (cs i).SegCoherent U part) {L : Finset (ZMod P.q)} {Z : Finset P.X}
    (hLU : ∀ y ∈ L, ιY y ∈ U) (hZU : ∀ x ∈ Z, ιX x ∈ U) :
    max ((W.A L).card + 10 * (Z0 part ιX ιY L Z).card) (W.A L ∪ P.DZ Z).card ≤
      ∑ i, (cs i).aP U := by
  obtain ⟨h1, h2⟩ := ordinary_paths_bound hS hcoh hLU hZU
  have h10 := (le_max_left _ _).trans (P.card_DZ_ge (Z0 part ιX ιY L Z))
  exact max_le (by omega) h2

end Ordinary

end Conjectures.Mathoverflow.KriesellDegreeTwo
