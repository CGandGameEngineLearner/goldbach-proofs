import Mathlib
import Conjectures.Erdos.P585.K44
import Conjectures.Erdos.P585.Spec
import Conjectures.Erdos.P585.ProbFoundations
import Conjectures.Erdos.P585.Sec6PathCoverHelpers
import Conjectures.Erdos.P585.Lemma62Base

/-!
# Section 6 Lemma 6.2 Records and Forced-End Bound (6.5)

Second helper module for `Conjectures.Erdos.P585.Lemma62`:
1. `RecordSparse`, `trailVerts`, `trailGraph`, and `trailVerts_recordSparse` (any stopped
   record trail meets every `l`-ball for `1 ≤ l ≤ u` in at most `2 * l + 6` vertices).
2. `sparse_union_ball_bound` (pairwise `(2 * u)`-separated sparse records satisfy the
   `10 * (2 * l + 1)` ball condition of Lemma 6.1).
3. `prob_separated_records_le`: inductive separated-record probability bound via Lemma 6.1.
4. `exists_matching_forced_bound`: simultaneous forced-end weight bound `(6.5)`.
-/

namespace Conjectures.Erdos.P585

open scoped BigOperators

/-- Local sparsity property of a single record `R`: every ball of radius `l ∈ [1, u]` meets `R`
in at most `2 * l + 6` vertices (note `2 * l + 6 ≤ 10 * (2 * l + 1)` for `l ≥ 1`). -/
def RecordSparse {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (u : ℕ) (R : Finset V) : Prop :=
  ∀ (x : V) (l : ℕ), 1 ≤ l → l ≤ u → (R ∩ Spec.ballFinset H x l).card ≤ 2 * l + 6

/-- Vertex set of a length-`j` pair trail `τ`. -/
noncomputable def trailVerts {V : Type} [DecidableEq V] {L : Set V} {U : Finset V}
    (M : SimpleGraph U) [DecidableRel M.Adj] (hM : Spec.IsPerfectMatching M)
    {j : ℕ} (τ : Fin (j + 1) → LPair L U) : Finset V :=
  Finset.univ.biUnion (fun r : Fin (j + 1) => pairVerts M hM (τ r))

/-- Partial matching formed by the `j` directed `J`-edges of a pair trail `τ`. -/
noncomputable def trailGraph {V : Type} {L : Set V} {U : Finset V}
    (M : SimpleGraph U) [DecidableRel M.Adj] (hM : Spec.IsPerfectMatching M)
    {j : ℕ} (τ : Fin (j + 1) → LPair L U) : SimpleGraph U :=
  SimpleGraph.fromEdgeSet
    {e : Sym2 U | ∃ r : Fin j, e = s(partnerOf M hM (τ r.castSucc).1, (τ r.succ).1)}

lemma trailGraph_le {V : Type} {L : Set V} {U : Finset V}
    {M J : SimpleGraph U} [DecidableRel M.Adj] (hM : Spec.IsPerfectMatching M)
    {j : ℕ} {τ : Fin (j + 1) → LPair L U}
    (hadj : ∀ r : Fin j, J.Adj (partnerOf M hM (τ r.castSucc).1) (τ r.succ).1) :
    trailGraph M hM τ ≤ J := by
  intro x y hxy
  rw [trailGraph, SimpleGraph.fromEdgeSet_adj] at hxy
  rcases hxy.1 with ⟨r, he⟩
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hadj r
  · exact (hadj r).symm

/-- Every vertex incident to `trailGraph M hM τ` lies in `trailVerts M hM τ`. -/
lemma mem_trailVerts_of_trailGraph_adj {V : Type} [DecidableEq V] {L : Set V} {U : Finset V}
    {M : SimpleGraph U} [DecidableRel M.Adj] (hM : Spec.IsPerfectMatching M)
    {j : ℕ} {τ : Fin (j + 1) → LPair L U} {x y : U}
    (hxy : (trailGraph M hM τ).Adj x y) : x.1 ∈ trailVerts M hM τ := by
  rw [trailGraph, SimpleGraph.fromEdgeSet_adj] at hxy
  rcases hxy.1 with ⟨r, he⟩
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Finset.mem_biUnion.mpr ⟨r.castSucc, Finset.mem_univ _, by simp [pairVerts]⟩
  · exact Finset.mem_biUnion.mpr ⟨r.succ, Finset.mem_univ _, by simp [pairVerts]⟩

/-- If both endpoints maps `r ↦ τ r.castSucc` and `r ↦ τ r.succ` are injective, then
`trailGraph M hM τ` has maximum degree at most `1`. -/
lemma trailGraph_degree_le_one {V : Type} [DecidableEq V] {H : SimpleGraph V} {L R : Set V}
    (hbip : BipartiteParts H L R) {U : Finset V}
    {M : SimpleGraph U} [DecidableRel M.Adj]
    (hMsub : M ≤ Spec.induceFinset H U) (hM : Spec.IsPerfectMatching M)
    {j : ℕ} {τ : Fin (j + 1) → LPair L U}
    (hinj_c : Function.Injective (fun r : Fin j => τ r.castSucc))
    (hinj_s : Function.Injective (fun r : Fin j => τ r.succ))
    [DecidableRel (trailGraph M hM τ).Adj] (x : U) :
    (trailGraph M hM τ).degree x ≤ 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_le_one.mpr (fun y₁ hy₁ y₂ hy₂ => ?_)
  have h1 := (SimpleGraph.mem_neighborFinset _ _ _).mp hy₁
  have h2 := (SimpleGraph.mem_neighborFinset _ _ _).mp hy₂
  rw [trailGraph, SimpleGraph.fromEdgeSet_adj] at h1 h2
  rcases h1.1 with ⟨r₁, he₁⟩
  rcases h2.1 with ⟨r₂, he₂⟩
  by_cases hxL : x.1 ∈ L
  · rcases Sym2.eq_iff.mp he₁ with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩
    · exact (partnerOf_not_mem_left hbip hMsub hM (τ r₁.castSucc).2 (hx1 ▸ hxL)).elim
    · rcases Sym2.eq_iff.mp he₂ with ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩
      · exact (partnerOf_not_mem_left hbip hMsub hM (τ r₂.castSucc).2 (hx2 ▸ hxL)).elim
      · have hr : r₁ = r₂ := hinj_s (Subtype.ext (by rw [← hx1, hx2]))
        rw [hy1, hy2, hr]
  · rcases Sym2.eq_iff.mp he₁ with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩
    · rcases Sym2.eq_iff.mp he₂ with ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩
      · have hr : r₁ = r₂ := hinj_c (Subtype.ext (partnerOf_injective M hM (by rw [← hx1, hx2])))
        rw [hy1, hy2, hr]
      · exact (hxL (hx2 ▸ (τ r₂.succ).2)).elim
    · exact (hxL (hx1 ▸ (τ r₁.succ).2)).elim

/-- Combining two vertex-disjoint sub matchings preserves max degree `≤ 1`. -/
lemma sup_degree_le_one_of_disjoint {U : Type} [Fintype U] [DecidableEq U]
    {G₁ G₂ : SimpleGraph U} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (G₁ ⊔ G₂).Adj]
    (h1 : ∀ x, G₁.degree x ≤ 1) (h2 : ∀ x, G₂.degree x ≤ 1)
    (hdisj : ∀ x y, G₁.degree x = 1 → ¬ G₂.Adj x y) (x : U) :
    (G₁ ⊔ G₂).degree x ≤ 1 := by
  by_cases h0 : G₁.degree x = 0
  · have hsub : (G₁ ⊔ G₂).neighborFinset x ⊆ G₂.neighborFinset x := by
      intro y hy
      rcases (SimpleGraph.mem_neighborFinset _ _ _).mp hy with hG1 | hG2
      · have hpos : 0 < G₁.degree x := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨y, (SimpleGraph.mem_neighborFinset _ _ _).mpr hG1⟩
        omega
      · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hG2
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact le_trans (Finset.card_le_card hsub)
      (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact h2 x)
  · have hdeg1 : G₁.degree x = 1 := by have := h1 x; omega
    have hsub : (G₁ ⊔ G₂).neighborFinset x ⊆ G₁.neighborFinset x := by
      intro y hy
      rcases (SimpleGraph.mem_neighborFinset _ _ _).mp hy with hG1 | hG2
      · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hG1
      · exact (hdisj x y hdeg1 hG2).elim
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact le_trans (Finset.card_le_card hsub)
      (by rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg1])

/-- Geometric gap bound on a sub-trail: if `τ a` and `τ b` (`a ≤ b < a + h_cut`) are at
`H`-distance `≤ 2 * l`, then `b - a ≤ l + 1`. -/
private lemma trail_sub_gap_le {V : Type} [DecidableEq V]
    {H : SimpleGraph V} {L : Set V} {U : Finset V}
    {M J : SimpleGraph U} [DecidableRel M.Adj]
    (hMsub : M ≤ Spec.induceFinset H U) (hJsub : J ≤ Spec.induceFinset H U)
    (hdisj : Spec.EdgeDisjoint M J) (hM : Spec.IsPerfectMatching M)
    {h_cut j l : ℕ} (hl_hcut : l + 1 ≤ h_cut)
    (hgirth : Spec.girthGt H (4 * h_cut))
    {τ : Fin (j + 1) → LPair L U}
    (hadj : ∀ r : Fin j, J.Adj (partnerOf M hM (τ r.castSucc).1) (τ r.succ).1)
    {a b : Fin j} (hab : a.1 ≤ b.1) (hgap : b.1 < a.1 + h_cut)
    {v_a v_b : V} (hva_p : v_a ∈ pairVerts M hM (τ a.castSucc))
    (hvb_p : v_b ∈ pairVerts M hM (τ b.castSucc))
    (hclose_ab : VertsClose H (2 * l) v_a v_b) :
    b.1 - a.1 ≤ l + 1 := by
  have ha_lt : a.1 < j := a.isLt
  have hb_lt : b.1 < j := b.isLt
  let k := b.1 - a.1
  have hk_def : k = b.1 - a.1 := rfl
  have hk_lt : k < h_cut := by omega
  let τ_sub : Fin (k + 1) → LPair L U := fun r => τ ⟨a.1 + r.1, by omega⟩
  have hadj_sub : ∀ r : Fin k, J.Adj (partnerOf M hM (τ_sub r.castSucc).1) (τ_sub r.succ).1 := by
    intro r
    have h := hadj ⟨a.1 + r.1, by omega⟩
    have hc : (⟨a.1 + r.1, by omega⟩ : Fin j).castSucc = ⟨a.1 + r.1, by omega⟩ := rfl
    have hs : (⟨a.1 + r.1, by omega⟩ : Fin j).succ = ⟨a.1 + (r.1 + 1), by omega⟩ :=
      Fin.ext (by simp [Nat.add_assoc])
    rwa [hc, hs] at h
  let w_sub := expandTrailWalk hMsub hJsub hM τ_sub hadj_sub
  have hw_nb : IsNonbacktracking w_sub :=
    expandTrailWalk_isNonbacktracking hMsub hJsub hdisj hM τ_sub hadj_sub
  have hw_len : w_sub.length = 2 * k := expandTrailWalk_length hMsub hJsub hM τ_sub hadj_sub
  have hw_path : w_sub.IsPath :=
    isPath_of_isNonbacktracking_of_high_girth hgirth hw_nb (by omega)
  have hclose_pair_left : ∀ (p : LPair L U) (v : V), v ∈ pairVerts M hM p →
      VertsClose H 1 p.1.1 v := by
    intro p v hv
    unfold pairVerts at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ⟨SimpleGraph.Reachable.refl _, by simp⟩
    · have hadjM : H.Adj p.1.1 (partnerOf M hM p.1).1 := hMsub (adj_partnerOf M hM p.1)
      exact ⟨hadjM.reachable, H.dist_le (SimpleGraph.Walk.cons hadjM SimpleGraph.Walk.nil)⟩
  have h0_eq : τ_sub 0 = τ a.castSucc := congrArg τ (Fin.ext (by simp))
  have hlast_eq : τ_sub (Fin.last k) = τ b.castSucc := congrArg τ (Fin.ext (by simp; omega))
  have hcl_a : VertsClose H 1 (τ_sub 0).1.1 v_a := by
    rw [h0_eq]; exact hclose_pair_left _ _ hva_p
  have hcl_b : VertsClose H 1 v_b (τ_sub (Fin.last k)).1.1 := by
    rw [hlast_eq]; exact vertsClose_symm (hclose_pair_left _ _ hvb_p)
  have hcl_ends : VertsClose H (2 * l + 2) (τ_sub 0).1.1 (τ_sub (Fin.last k)).1.1 := by
    refine ⟨(hcl_a.1.trans hclose_ab.1).trans hcl_b.1, ?_⟩
    have htri1 := dist_triangle_of_reachable hcl_a.1 (hclose_ab.1.trans hcl_b.1)
    have htri2 := dist_triangle_of_reachable hclose_ab.1 hcl_b.1
    have h1 := hcl_a.2
    have h2 := hclose_ab.2
    have h3 := hcl_b.2
    omega
  obtain ⟨q_short, hq_path, hq_len⟩ := hcl_ends.1.exists_path_of_dist
  have hq_le : q_short.length ≤ 2 * h_cut := by have := hcl_ends.2; omega
  have heq : w_sub = q_short := unique_path_of_high_girth (r := 2 * h_cut)
    (fun z c hc => by have := hgirth z c hc; omega) hw_path hq_path (by omega) hq_le
  have hlen_eq : w_sub.length = q_short.length := by rw [heq]
  have := hcl_ends.2
  omega

/-- Any stopped record trail satisfies `RecordSparse` (`≤ 2 * l + 6` vertices per `l`-ball for
`1 ≤ l ≤ u`), provided `2 * u ≤ R_close`, `u + 1 ≤ h_cut`, and `girthGt H (4 * h_cut)`. -/
lemma trailVerts_recordSparse {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {L : Set V} {U : Finset V}
    {M J : SimpleGraph U} [DecidableRel M.Adj]
    (hMsub : M ≤ Spec.induceFinset H U) (hJsub : J ≤ Spec.induceFinset H U)
    (hdisj : Spec.EdgeDisjoint M J) (hM : Spec.IsPerfectMatching M)
    {u h_cut R_close j : ℕ}
    (h2u : 2 * u ≤ R_close) (hu_hcut : u + 1 ≤ h_cut)
    (hgirth : Spec.girthGt H (4 * h_cut))
    {τ : Fin (j + 1) → LPair L U}
    (hadj : ∀ r : Fin j, J.Adj (partnerOf M hM (τ r.castSucc).1) (τ r.succ).1)
    (hnostop : ∀ t₁ t₂ : Fin (j + 1), t₂.1 < j → t₁.1 + h_cut ≤ t₂.1 →
      ¬ PairClose H M hM R_close (τ t₁) (τ t₂)) :
    RecordSparse H u (trailVerts M hM τ) := by
  intro x l _ hlu
  let B := Spec.ballFinset H x l
  let pref : Finset V := (Finset.univ : Finset (Fin j)).biUnion
    (fun r => pairVerts M hM (τ r.castSucc))
  have hsplit : trailVerts M hM τ ⊆ pref ∪ pairVerts M hM (τ (Fin.last j)) := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨r, _, hvr⟩
    by_cases hlast : r.1 < j
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨⟨r.1, hlast⟩, Finset.mem_univ _, by simpa using hvr⟩)
    · have hr : r = Fin.last j := Fin.ext (by simp only [Fin.val_last]; omega)
      subst hr
      exact Finset.mem_union_right _ hvr
  have hpair_le : (pairVerts M hM (τ (Fin.last j))).card ≤ 2 := Finset.card_le_two
  have hpref_le : (pref ∩ B).card ≤ 2 * l + 4 := by
    let Idx : Finset (Fin j) :=
      Finset.univ.filter (fun r => (pairVerts M hM (τ r.castSucc) ∩ B).Nonempty)
    have hpref_sub : pref ∩ B ⊆ Idx.biUnion (fun r => pairVerts M hM (τ r.castSucc)) := by
      intro v hv
      rcases Finset.mem_inter.mp hv with ⟨hvP, hvB⟩
      rcases Finset.mem_biUnion.mp hvP with ⟨r, _, hvr⟩
      exact Finset.mem_biUnion.mpr ⟨r,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v, Finset.mem_inter.mpr ⟨hvr, hvB⟩⟩⟩, hvr⟩
    by_cases hIdx_ne : Idx.Nonempty
    · obtain ⟨a, ha_def⟩ : ∃ a, a = Idx.min' hIdx_ne := ⟨_, rfl⟩
      obtain ⟨b, hb_def⟩ : ∃ b, b = Idx.max' hIdx_ne := ⟨_, rfl⟩
      have ha_mem : a ∈ Idx := ha_def ▸ Finset.min'_mem Idx hIdx_ne
      have hb_mem : b ∈ Idx := hb_def ▸ Finset.max'_mem Idx hIdx_ne
      have hab : a.1 ≤ b.1 := ha_def ▸ Finset.min'_le Idx b hb_mem
      rcases (Finset.mem_filter.mp ha_mem).2 with ⟨v_a, hva⟩
      rcases (Finset.mem_filter.mp hb_mem).2 with ⟨v_b, hvb⟩
      have hva_p : v_a ∈ pairVerts M hM (τ a.castSucc) := (Finset.mem_inter.mp hva).1
      have hva_B : v_a ∈ B := (Finset.mem_inter.mp hva).2
      have hvb_p : v_b ∈ pairVerts M hM (τ b.castSucc) := (Finset.mem_inter.mp hvb).1
      have hvb_B : v_b ∈ B := (Finset.mem_inter.mp hvb).2
      have hclose_ab : VertsClose H (2 * l) v_a v_b := by
        have h1 := l62_mem_ballFinset_iff.mp hva_B
        have h2 := l62_mem_ballFinset_iff.mp hvb_B
        refine ⟨h1.1.symm.trans h2.1, ?_⟩
        have htri := dist_triangle_of_reachable h1.1.symm h2.1
        have hcomm : H.dist v_a x = H.dist x v_a := SimpleGraph.dist_comm
        omega
      have hgap : b.1 < a.1 + h_cut := by
        by_contra hge
        push Not at hge
        have hpc : PairClose H M hM R_close (τ a.castSucc) (τ b.castSucc) :=
          ⟨v_a, hva_p, v_b, hvb_p, ⟨hclose_ab.1, by have := hclose_ab.2; omega⟩⟩
        exact hnostop a.castSucc b.castSucc b.isLt hge hpc
      have hk_le : b.1 - a.1 ≤ l + 1 :=
        trail_sub_gap_le hMsub hJsub hdisj hM (by omega) hgirth hadj hab hgap hva_p hvb_p hclose_ab
      have hIdx_card : Idx.card ≤ l + 2 := by
        have hsub_icc : Idx.image Fin.val ⊆ Finset.Icc a.1 b.1 := by
          intro n hn
          rcases Finset.mem_image.mp hn with ⟨r, hr, rfl⟩
          exact Finset.mem_Icc.mpr ⟨ha_def ▸ Finset.min'_le Idx r hr, hb_def ▸ Finset.le_max' Idx r hr⟩
        have h1 : Idx.card = (Idx.image Fin.val).card :=
          (Finset.card_image_of_injective Idx Fin.val_injective).symm
        have h2 : (Idx.image Fin.val).card ≤ (Finset.Icc a.1 b.1).card :=
          Finset.card_le_card hsub_icc
        have h3 : (Finset.Icc a.1 b.1).card = b.1 + 1 - a.1 := Nat.card_Icc _ _
        omega
      have hp1 : (pref ∩ B).card ≤ (Idx.biUnion (fun r => pairVerts M hM (τ r.castSucc))).card :=
        Finset.card_le_card hpref_sub
      have hp2 : (Idx.biUnion (fun r => pairVerts M hM (τ r.castSucc))).card ≤
          ∑ r ∈ Idx, (pairVerts M hM (τ r.castSucc)).card := Finset.card_biUnion_le
      have hp3 : ∑ r ∈ Idx, (pairVerts M hM (τ r.castSucc)).card ≤ ∑ _r ∈ Idx, 2 :=
        Finset.sum_le_sum (fun r _ => by unfold pairVerts; exact Finset.card_le_two)
      have hp4 : ∑ _r ∈ Idx, 2 = Idx.card * 2 := by simp
      omega
    · have hIdx_emp : Idx = ∅ := Finset.not_nonempty_iff_eq_empty.mp hIdx_ne
      rw [hIdx_emp, Finset.biUnion_empty, Finset.subset_empty] at hpref_sub
      rw [hpref_sub, Finset.card_empty]
      exact Nat.zero_le _
  have hc1 : (trailVerts M hM τ ∩ B).card ≤
      ((pref ∪ pairVerts M hM (τ (Fin.last j))) ∩ B).card :=
    Finset.card_le_card (fun v hv =>
      Finset.mem_inter.mpr ⟨hsplit (Finset.mem_inter.mp hv).1, (Finset.mem_inter.mp hv).2⟩)
  have hc2 : ((pref ∪ pairVerts M hM (τ (Fin.last j))) ∩ B).card =
      ((pref ∩ B) ∪ (pairVerts M hM (τ (Fin.last j)) ∩ B)).card := by
    rw [Finset.union_inter_distrib_right]
  have hc3 : ((pref ∩ B) ∪ (pairVerts M hM (τ (Fin.last j)) ∩ B)).card ≤
      (pref ∩ B).card + (pairVerts M hM (τ (Fin.last j)) ∩ B).card :=
    Finset.card_union_le _ _
  have hc4 : (pairVerts M hM (τ (Fin.last j)) ∩ B).card ≤ 2 :=
    le_trans (Finset.card_le_card Finset.inter_subset_left) hpair_le
  change (trailVerts M hM τ ∩ B).card ≤ 2 * l + 6
  omega

/-- When `S` is covered by a list of `RecordSparse` sets at pairwise distance `> 2 * u`,
every `l`-ball (`1 ≤ l ≤ u`) meets `S` in at most `10 * (2 * l + 1)` vertices. -/
lemma sparse_union_ball_bound {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {u : ℕ} {S : Finset V} {Recs : List (Finset V)}
    (hcover : ∀ v ∈ S, ∃ R ∈ Recs, v ∈ R)
    (hsparse : ∀ R ∈ Recs, RecordSparse H u R)
    (hfar : Recs.Pairwise (SetsFar H (2 * u)))
    (x : V) (l : ℕ) (hl1 : 1 ≤ l) (hlu : l ≤ u) :
    (S ∩ Spec.ballFinset H x l).card ≤ 10 * (2 * l + 1) := by
  have h1 : (S ∩ Spec.ballFinset H x l).card ≤ 2 * l + 6 := by
    by_cases hemp : (S ∩ Spec.ballFinset H x l).Nonempty
    · rcases hemp with ⟨v₀, hv₀⟩
      rcases hcover v₀ (Finset.mem_inter.mp hv₀).1 with ⟨R₀, hR₀, hv₀R⟩
      have hsub : S ∩ Spec.ballFinset H x l ⊆ R₀ ∩ Spec.ballFinset H x l := by
        intro v hv
        rcases Finset.mem_inter.mp hv with ⟨hvS, hvB⟩
        rcases hcover v hvS with ⟨R₁, hR₁, hvR₁⟩
        by_cases hReq : R₁ = R₀
        · exact Finset.mem_inter.mpr ⟨hReq ▸ hvR₁, hvB⟩
        · exfalso
          have hfar01 : SetsFar H (2 * u) R₀ R₁ := by
            have hpw := List.pairwise_iff_getElem.mp hfar
            rcases List.mem_iff_getElem.mp hR₀ with ⟨i, hi, rfl⟩
            rcases List.mem_iff_getElem.mp hR₁ with ⟨j, hj, rfl⟩
            rcases lt_trichotomy i j with hij | rfl | hji
            · exact hpw i j hi hj hij
            · exact (hReq rfl).elim
            · exact setsFar_symm (hpw j i hj hi hji)
          rcases ball_meets_at_most_one_of_setsFar hlu hfar01 x with he1 | he2
          · exact Finset.notMem_empty v₀
              (he1 ▸ Finset.mem_inter.mpr ⟨hv₀R, (Finset.mem_inter.mp hv₀).2⟩)
          · exact Finset.notMem_empty v
              (he2 ▸ Finset.mem_inter.mpr ⟨hvR₁, hvB⟩)
      exact le_trans (Finset.card_le_card hsub) (hsparse R₀ hR₀ x l hl1 hlu)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hemp]
      simp
  omega

private lemma sum_biUnion_le_sum {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 : ∑ b ∈ t a ∪ s.biUnion t, f b ≤
        ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := by
      rw [← Finset.sum_union_inter]
      have hnn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg (fun b _ => hf b)
      linarith
    linarith

open Classical in
/-- Inductive separated-record probability bound:
given an already-revealed sub matching `F₀ ≤ J` whose matched vertices are covered by a
list `Recs` of pairwise `(2 * u)`-separated `RecordSparse` sets, and a prescribed list `starts`
of starting pairs, the `μ`-mass of completions `F ⊇ F₀` in which every `a ∈ starts` is bad
and all their records are pairwise `(2 * u)`-separated from each other and from `Recs` is at most
`(q_rec) ^ starts.length * ∑_{F ⊇ F₀} μ F`, where
`q_rec = (4 * L_len + 1)^2 * (2 * (3 * d)^(40 * ℓ)) * (C_part / d)^h_cut`. -/
theorem prob_separated_records_le {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {L R : Set V} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts H L R)
    {U : Finset V} (M J : SimpleGraph U) [DecidableRel M.Adj] [DecidableRel J.Adj]
    (hMsub : M ≤ Spec.induceFinset H U) (hJsub : J ≤ Spec.induceFinset H U)
    (hdisj : Spec.EdgeDisjoint M J) (hM : Spec.IsPerfectMatching M)
    {d u ℓ L_len h_cut : ℕ} {C_part : ℝ}
    (hd_pos : 1 ≤ d) (hC_pos : 0 < C_part)
    (hdegH : ∀ v : V, H.degree v ≤ 2 * d)
    (h2u : 2 * u ≤ 40 * ℓ) (hu_hcut : u + 1 ≤ h_cut)
    (hgirth : Spec.girthGt H (4 * h_cut))
    (μ : {F : SimpleGraph U // F ≤ J ∧ Spec.IsPerfectMatching F} → ℝ)
    (hμ_nn : ∀ F, 0 ≤ μ F)
    (h61_cond : ∀ (F₀ : SimpleGraph U) [DecidableRel F₀.Adj],
      F₀ ≤ J →
      (∀ x : U, F₀.degree x ≤ 1) →
      (∃ F : {F : SimpleGraph U // F ≤ J ∧ Spec.IsPerfectMatching F}, F₀ ≤ F.1) →
      (∀ (x : V) (l : ℕ), 1 ≤ l → l ≤ u →
        (((Finset.univ.filter (fun z : U => F₀.degree z = 1)).map
            ⟨Subtype.val, Subtype.val_injective⟩) ∩
          Spec.ballFinset H x l).card ≤ 10 * (2 * l + 1)) →
      ∀ (a b : U), J.Adj a b → F₀.degree a = 0 → F₀.degree b = 0 →
        (∑ F ∈ Finset.univ.filter (fun F => F₀ ≤ F.1 ∧ F.1.Adj a b), μ F) ≤
          (C_part / (d : ℝ)) *
            (∑ F ∈ Finset.univ.filter (fun F => F₀ ≤ F.1), μ F))
    (starts : List (LPair L U))
    (F₀ : SimpleGraph U) [DecidableRel F₀.Adj] (Recs : List (Finset V))
    (hF₀_le : F₀ ≤ J) (hF₀_deg : ∀ x : U, F₀.degree x ≤ 1)
    (hRec_cov : ∀ x : U, F₀.degree x = 1 → ∃ A ∈ Recs, x.1 ∈ A)
    (hRec_sp : ∀ A ∈ Recs, RecordSparse H u A)
    (hRec_far : Recs.Pairwise (SetsFar H (2 * u))) :
    let q_rec : ℝ :=
      ((4 * L_len + 1 : ℕ) : ℝ) ^ 2 * (2 * ((3 * d : ℕ) : ℝ) ^ (40 * ℓ)) *
        (C_part / (d : ℝ)) ^ h_cut
    (∑ F ∈ Finset.univ.filter (fun F =>
        F₀ ≤ F.1 ∧
        (∀ a ∈ starts, isBadPair hbip M F.1 hMsub (le_trans F.2.1 hJsub) hM F.2.2 L_len h_cut (40 * ℓ) a) ∧
        (∀ a ∈ starts, ∀ A ∈ Recs,
          SetsFar H (2 * u) (recordVerts hbip M F.1 hMsub (le_trans F.2.1 hJsub) hM F.2.2 L_len h_cut (40 * ℓ) a) A) ∧
        (starts.Pairwise (fun a b =>
          SetsFar H (2 * u)
            (recordVerts hbip M F.1 hMsub (le_trans F.2.1 hJsub) hM F.2.2 L_len h_cut (40 * ℓ) a)
            (recordVerts hbip M F.1 hMsub (le_trans F.2.1 hJsub) hM F.2.2 L_len h_cut (40 * ℓ) b)))),
      μ F) ≤
      q_rec ^ starts.length * (∑ F ∈ Finset.univ.filter (fun F => F₀ ≤ F.1), μ F) := by
  let ΩM := {F : SimpleGraph U // F ≤ J ∧ Spec.IsPerfectMatching F}
  let q_rec : ℝ :=
    ((4 * L_len + 1 : ℕ) : ℝ) ^ 2 * (2 * ((3 * d : ℕ) : ℝ) ^ (40 * ℓ)) *
      (C_part / (d : ℝ)) ^ h_cut
  induction starts generalizing F₀ Recs with
  | nil =>
    simp only [List.length_nil, pow_zero, one_mul, List.not_mem_nil, false_implies,
      implies_true, List.Pairwise.nil, and_true]
    exact le_rfl
  | cons a rest ih =>
    let Ev : Finset ΩM := Finset.univ.filter (fun F =>
      F₀ ≤ F.1 ∧
      (∀ x ∈ a :: rest, isBadPair hbip M F.1 hMsub (le_trans F.2.1 hJsub) hM F.2.2 L_len h_cut (40 * ℓ) x) ∧
      (∀ x ∈ a :: rest, ∀ A ∈ Recs,
        SetsFar H (2 * u) (recordVerts hbip M F.1 hMsub (le_trans F.2.1 hJsub) hM F.2.2 L_len h_cut (40 * ℓ) x) A) ∧
      ((a :: rest).Pairwise (fun x y =>
        SetsFar H (2 * u)
          (recordVerts hbip M F.1 hMsub (le_trans F.2.1 hJsub) hM F.2.2 L_len h_cut (40 * ℓ) x)
          (recordVerts hbip M F.1 hMsub (le_trans F.2.1 hJsub) hM F.2.2 L_len h_cut (40 * ℓ) y))))
    let ValidRec (j : ℕ) : Finset (Fin (j + 1) → LPair L U) :=
      Finset.univ.filter (fun τ =>
        h_cut ≤ j ∧
        τ 0 = a ∧
        (∀ r : Fin j, J.Adj (partnerOf M hM (τ r.castSucc).1) (τ r.succ).1) ∧
        (Function.Injective (fun r : Fin j => τ r.castSucc)) ∧
        (Function.Injective (fun r : Fin j => τ r.succ)) ∧
        (∃ i : Fin (j + 1), i.1 + h_cut ≤ j ∧ PairClose H M hM (40 * ℓ) (τ i) (τ (Fin.last j))) ∧
        (∀ t₁ t₂ : Fin (j + 1), t₂.1 < j → t₁.1 + h_cut ≤ t₂.1 →
          ¬ PairClose H M hM (40 * ℓ) (τ t₁) (τ t₂)) ∧
        (∀ A ∈ Recs, SetsFar H (2 * u) (trailVerts M hM τ) A))
    have hmem_valid : ∀ F ∈ Ev,
        let j := recLen hbip M F.1 hMsub (le_trans F.2.1 hJsub) hM F.2.2 L_len h_cut (40 * ℓ) a
        let σ := nextPerm hbip hMsub (le_trans F.2.1 hJsub) hM F.2.2
        let τ : Fin (j + 1) → LPair L U := fun r => σ^[r.1] a
        j ≤ 4 * L_len ∧ τ ∈ ValidRec j ∧ F₀ ⊔ trailGraph M hM τ ≤ F.1 ∧
        recordVerts hbip M F.1 hMsub (le_trans F.2.1 hJsub) hM F.2.2 L_len h_cut (40 * ℓ) a =
          trailVerts M hM τ := by
      intro F hF
      have hF' := (Finset.mem_filter.mp hF).2
      have hbad_a := hF'.2.1 a List.mem_cons_self
      let σ := nextPerm hbip hMsub (le_trans F.2.1 hJsub) hM F.2.2
      let j := recLen hbip M F.1 hMsub (le_trans F.2.1 hJsub) hM F.2.2 L_len h_cut (40 * ℓ) a
      have hj_eq_find : j = Nat.find hbad_a := by
        simp only [j, recLen, hbad_a, ↓reduceDIte]
      have hj_spec : j ≤ 4 * L_len ∧ ∃ i : ℕ, i + h_cut ≤ j ∧
          PairClose H M hM (40 * ℓ) (σ^[i] a) (σ^[j] a) := by
        rw [hj_eq_find]; exact Nat.find_spec hbad_a
      have hj_min : ∀ j' < j, ¬ (j' ≤ 4 * L_len ∧ ∃ i : ℕ, i + h_cut ≤ j' ∧
          PairClose H M hM (40 * ℓ) (σ^[i] a) (σ^[j'] a)) := by
        intro j' hj'
        rw [hj_eq_find] at hj'
        exact Nat.find_min hbad_a hj'
      let τ : Fin (j + 1) → LPair L U := fun r => σ^[r.1] a
      have hadj_τ : ∀ r : Fin j, J.Adj (partnerOf M hM (τ r.castSucc).1) (τ r.succ).1 := by
        intro r
        have hFadj : F.1.Adj (partnerOf M hM (τ r.castSucc).1) (τ r.succ).1 := by
          simp only [τ, Fin.val_succ, Fin.val_castSucc, Function.iterate_succ_apply']
          exact adj_partnerOf F.1 F.2.2 (partnerOf M hM (σ^[r.1] a).1)
        exact F.2.1 hFadj
      have hnostop_τ : ∀ t₁ t₂ : Fin (j + 1), t₂.1 < j → t₁.1 + h_cut ≤ t₂.1 →
          ¬ PairClose H M hM (40 * ℓ) (τ t₁) (τ t₂) := by
        intro t₁ t₂ ht₂ hgap hpc
        exact hj_min t₂.1 ht₂ ⟨by omega, t₁.1, hgap, hpc⟩
      have hinj_aux : ∀ (r₁ r₂ : Fin j), τ r₁.castSucc = τ r₂.castSucc → r₁.1 < r₂.1 → False := by
        intro r₁ r₂ heq hlt
        have hpc : PairClose H M hM (40 * ℓ) (τ r₁.castSucc) (τ r₂.castSucc) := by
          rw [heq]
          exact ⟨(τ r₂.castSucc).1.1, by simp [pairVerts], (τ r₂.castSucc).1.1, by simp [pairVerts],
            SimpleGraph.Reachable.refl _, by simp⟩
        by_cases hgap : r₁.1 + h_cut ≤ r₂.1
        · exact hnostop_τ r₁.castSucc r₂.castSucc r₂.2 hgap hpc
        · let k := r₂.1 - r₁.1
          have hk_def : k = r₂.1 - r₁.1 := rfl
          have hret : σ^[k] (σ^[r₁.1] a) = σ^[r₁.1] a := by
            have hsum : k + r₁.1 = r₂.1 := by omega
            rw [← Function.iterate_add_apply, hsum]
            exact heq.symm
          let τ' : Fin (k + 1) → LPair L U := fun m => σ^[m.1] (σ^[r₁.1] a)
          have hadj' : ∀ m : Fin k, F.1.Adj (partnerOf M hM (τ' m.castSucc).1) (τ' m.succ).1 := by
            intro m
            simp only [τ', Fin.val_succ, Fin.val_castSucc, Function.iterate_succ_apply']
            exact adj_partnerOf F.1 F.2.2 _
          let w := expandTrailWalk hMsub (le_trans F.2.1 hJsub) hM τ' hadj'
          have hnb : IsNonbacktracking w :=
            expandTrailWalk_isNonbacktracking hMsub (le_trans F.2.1 hJsub)
              (fun x y ⟨h1, h2⟩ => hdisj x y ⟨h1, F.2.1 h2⟩) hM τ' hadj'
          have hpath : w.IsPath :=
            isPath_of_isNonbacktracking_of_high_girth hgirth hnb
              (by rw [expandTrailWalk_length]; omega)
          have hend : (τ' (Fin.last k)).1.1 = (τ' 0).1.1 := by
            simp only [τ', Fin.val_last, Fin.val_zero, Function.iterate_zero, id_eq]
            exact congrArg (fun q => q.1.1) hret
          let w' : H.Walk (τ' 0).1.1 (τ' 0).1.1 := w.copy rfl hend
          have hnil : w' = SimpleGraph.Walk.nil :=
            isPath_eq_nil ((SimpleGraph.Walk.isPath_copy w rfl hend).mpr hpath)
          have hlen0 : w.length = 0 := by
            have := congrArg SimpleGraph.Walk.length hnil
            simpa [w'] using this
          rw [expandTrailWalk_length] at hlen0
          omega
      have hinj_τ : Function.Injective (fun r : Fin j => τ r.castSucc) := by
        intro r₁ r₂ heq
        dsimp only at heq
        rcases lt_trichotomy r₁.1 r₂.1 with hlt | heq' | hgt
        · exact (hinj_aux r₁ r₂ heq hlt).elim
        · exact Fin.ext heq'
        · exact (hinj_aux r₂ r₁ heq.symm hgt).elim
      have hinj_succ : Function.Injective (fun r : Fin j => τ r.succ) := by
        intro r₁ r₂ heq
        dsimp only at heq
        have h1 : σ (τ r₁.castSucc) = σ (τ r₂.castSucc) := by
          simpa [τ, Fin.val_succ, Fin.val_castSucc, Function.iterate_succ_apply'] using heq
        exact hinj_τ (σ.injective h1)
      have hrec_eq : recordVerts hbip M F.1 hMsub (le_trans F.2.1 hJsub) hM F.2.2 L_len h_cut (40 * ℓ) a =
          trailVerts M hM τ := by
        unfold recordVerts trailVerts
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, true_and, τ, j]
        constructor
        · rintro ⟨t, ht, hv⟩; exact ⟨⟨t, ht⟩, hv⟩
        · rintro ⟨r, hv⟩; exact ⟨r.1, r.2, hv⟩
      have hle_F : F₀ ⊔ trailGraph M hM τ ≤ F.1 := by
        refine sup_le hF'.1 ?_
        refine trailGraph_le hM (fun r => ?_)
        simp only [τ, Fin.val_succ, Fin.val_castSucc, Function.iterate_succ_apply']
        exact adj_partnerOf F.1 F.2.2 _
      refine ⟨hj_spec.1, ?_, hle_F, hrec_eq⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, rfl, hadj_τ, hinj_τ, hinj_succ, ?_, hnostop_τ, ?_⟩
      · rcases hj_spec.2 with ⟨i, hi, _⟩; omega
      · rcases hj_spec.2 with ⟨i, hi, hpc⟩
        exact ⟨⟨i, by omega⟩, hi, hpc⟩
      · intro A hA
        rw [← hrec_eq]
        exact hF'.2.2.1 a List.mem_cons_self A hA
    have hstep_ih : ∀ (j : ℕ) (τ : Fin (j + 1) → LPair L U),
        τ ∈ ValidRec j →
        (∑ F ∈ Ev.filter (fun F => F₀ ⊔ trailGraph M hM τ ≤ F.1), μ F) ≤
          q_rec ^ rest.length *
            (∑ F ∈ Finset.univ.filter (fun F : ΩM => F₀ ⊔ trailGraph M hM τ ≤ F.1), μ F) := by
      intro j τ hτ
      rcases (Finset.mem_filter.mp hτ).2 with
        ⟨_, hτ0, hadj_τ, hinj_c, hinj_s, hstop_τ, hnostop_τ, hfar_Recs⟩
      have hF1_le : F₀ ⊔ trailGraph M hM τ ≤ J := sup_le hF₀_le (trailGraph_le hM hadj_τ)
      have hdisj_V : ∀ x : U, F₀.degree x = 1 → x.1 ∉ trailVerts M hM τ := by
        intro x hx hmem
        rcases hRec_cov x hx with ⟨A, hA, hxA⟩
        exact hfar_Recs A hA x.1 hmem x.1 hxA ⟨SimpleGraph.Reachable.refl _, by simp⟩
      have hF1_deg : ∀ x : U, (F₀ ⊔ trailGraph M hM τ).degree x ≤ 1 :=
        sup_degree_le_one_of_disjoint hF₀_deg
          (trailGraph_degree_le_one hbip hMsub hM hinj_c hinj_s)
          (fun x _ hx1 hTr => hdisj_V x hx1 (mem_trailVerts_of_trailGraph_adj hM hTr))
      have hRec1_cov : ∀ x : U, (F₀ ⊔ trailGraph M hM τ).degree x = 1 →
          ∃ A ∈ trailVerts M hM τ :: Recs, x.1 ∈ A := by
        intro x hx
        have hne : ((F₀ ⊔ trailGraph M hM τ).neighborFinset x).Nonempty :=
          Finset.card_pos.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree, hx]; norm_num)
        rcases hne with ⟨y, hy⟩
        rcases (SimpleGraph.mem_neighborFinset _ _ _).mp hy with hF0 | hTr
        · have h1 : F₀.degree x = 1 := by
            have hle := hF₀_deg x
            have hpos : 0 < F₀.degree x := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨y, (SimpleGraph.mem_neighborFinset _ _ _).mpr hF0⟩
            omega
          rcases hRec_cov x h1 with ⟨A, hA, hxA⟩
          exact ⟨A, List.mem_cons_of_mem _ hA, hxA⟩
        · exact ⟨trailVerts M hM τ, List.mem_cons_self, mem_trailVerts_of_trailGraph_adj hM hTr⟩
      have hRec1_sp : ∀ A ∈ trailVerts M hM τ :: Recs, RecordSparse H u A := by
        intro A hA
        rcases List.mem_cons.mp hA with rfl | hA'
        · exact trailVerts_recordSparse hMsub hJsub hdisj hM h2u hu_hcut hgirth hadj_τ hnostop_τ
        · exact hRec_sp A hA'
      have hRec1_far : (trailVerts M hM τ :: Recs).Pairwise (SetsFar H (2 * u)) :=
        List.Pairwise.cons hfar_Recs hRec_far
      have hih := ih (F₀ ⊔ trailGraph M hM τ) (trailVerts M hM τ :: Recs)
        hF1_le hF1_deg hRec1_cov hRec1_sp hRec1_far
      have hsub_ev : Ev.filter (fun F => F₀ ⊔ trailGraph M hM τ ≤ F.1) ⊆
          Finset.univ.filter (fun F : ΩM =>
            F₀ ⊔ trailGraph M hM τ ≤ F.1 ∧
            (∀ x ∈ rest, isBadPair hbip M F.1 hMsub (le_trans F.2.1 hJsub) hM F.2.2 L_len h_cut (40 * ℓ) x) ∧
            (∀ x ∈ rest, ∀ A ∈ trailVerts M hM τ :: Recs,
              SetsFar H (2 * u) (recordVerts hbip M F.1 hMsub (le_trans F.2.1 hJsub) hM F.2.2 L_len h_cut (40 * ℓ) x) A) ∧
            (rest.Pairwise (fun x y =>
              SetsFar H (2 * u)
                (recordVerts hbip M F.1 hMsub (le_trans F.2.1 hJsub) hM F.2.2 L_len h_cut (40 * ℓ) x)
                (recordVerts hbip M F.1 hMsub (le_trans F.2.1 hJsub) hM F.2.2 L_len h_cut (40 * ℓ) y)))) := by
        intro F hF
        rcases Finset.mem_filter.mp hF with ⟨hFEv, hFle⟩
        have hF' := (Finset.mem_filter.mp hFEv).2
        let σ := nextPerm hbip hMsub (le_trans F.2.1 hJsub) hM F.2.2
        have hiter : ∀ r : Fin (j + 1), σ^[r.1] a = τ r := by
          intro r
          rcases r with ⟨m, hm⟩
          induction m with
          | zero => simpa using hτ0.symm
          | succ m ihm =>
            have hprev := ihm (by omega)
            have hedge : F.1.Adj (partnerOf M hM (τ ⟨m, by omega⟩).1) (τ ⟨m + 1, hm⟩).1 := by
              apply hFle
              right
              rw [trailGraph, SimpleGraph.fromEdgeSet_adj]
              refine ⟨⟨⟨m, by omega⟩, rfl⟩, (hadj_τ ⟨m, by omega⟩).ne⟩
            have hstep : σ (τ ⟨m, by omega⟩) = τ ⟨m + 1, hm⟩ := by
              apply Subtype.ext
              exact (partnerOf_eq_iff F.1 F.2.2 _ _).mpr hedge
            rw [Function.iterate_succ_apply', hprev, hstep]
        have hreclen_eq : recLen hbip M F.1 hMsub (le_trans F.2.1 hJsub) hM F.2.2 L_len h_cut (40 * ℓ) a = j := by
          have hbad_a := hF'.2.1 a List.mem_cons_self
          simp only [recLen, hbad_a, ↓reduceDIte]
          apply le_antisymm
          · refine Nat.find_le ⟨?_, ?_⟩
            · have hspec := Nat.find_spec hbad_a
              by_contra hgt
              rcases hspec.2 with ⟨i, hi, hpc⟩
              have hlt_j : Nat.find hbad_a < j := by omega
              rw [hiter ⟨i, by omega⟩, hiter ⟨Nat.find hbad_a, by omega⟩] at hpc
              exact hnostop_τ ⟨i, by omega⟩ ⟨Nat.find hbad_a, by omega⟩ hlt_j hi hpc
            · rcases hstop_τ with ⟨i, hi, hpc⟩
              have hj_iter : σ^[j] a = τ (Fin.last j) := by simpa using hiter (Fin.last j)
              exact ⟨i.1, hi, by rw [hiter i, hj_iter]; exact hpc⟩
          · by_contra hlt
            push Not at hlt
            rcases (Nat.find_spec hbad_a).2 with ⟨i, hi, hpc⟩
            rw [hiter ⟨i, by omega⟩, hiter ⟨Nat.find hbad_a, by omega⟩] at hpc
            exact hnostop_τ ⟨i, by omega⟩ ⟨Nat.find hbad_a, by omega⟩ hlt hi hpc
        have hrec_eq : recordVerts hbip M F.1 hMsub (le_trans F.2.1 hJsub) hM F.2.2 L_len h_cut (40 * ℓ) a =
            trailVerts M hM τ := by
          unfold recordVerts trailVerts
          rw [hreclen_eq]
          ext v
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨t, ht, hv⟩
            exact ⟨⟨t, ht⟩, by rwa [← hiter ⟨t, ht⟩]⟩
          · rintro ⟨r, hv⟩
            exact ⟨r.1, r.2, by rwa [hiter r]⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, hFle, fun x hx => hF'.2.1 x (List.mem_cons_of_mem _ hx), ?_,
          (List.pairwise_cons.mp hF'.2.2.2).2⟩
        intro x hx A hA
        rcases List.mem_cons.mp hA with rfl | hA'
        · rw [← hrec_eq]
          exact setsFar_symm ((List.pairwise_cons.mp hF'.2.2.2).1 x hx)
        · exact hF'.2.2.1 x (List.mem_cons_of_mem _ hx) A hA'
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_ev (fun F _ _ => hμ_nn F)) hih
    have hsingle_j : ∀ j : ℕ, h_cut ≤ j → j ≤ 4 * L_len →
        (∑ τ ∈ ValidRec j, ∑ F ∈ Finset.univ.filter (fun F : ΩM => F₀ ⊔ trailGraph M hM τ ≤ F.1), μ F) ≤
          ((4 * L_len + 1 : ℕ) : ℝ) * (2 * ((3 * d : ℕ) : ℝ) ^ (40 * ℓ)) *
            (C_part / (d : ℝ)) ^ h_cut *
            (∑ F ∈ Finset.univ.filter (fun F : ΩM => F₀ ≤ F.1), μ F) := by
      intro j hj_ge hj_le
      let m := j - h_cut
      have hm_eq : m + h_cut = j := by omega
      let ValidRecAt (i : Fin (m + 1)) : Finset (Fin (j + 1) → LPair L U) :=
        (ValidRec j).filter (fun τ => PairClose H M hM (40 * ℓ) (τ ⟨i.1, by omega⟩) (τ (Fin.last j)))
      have hcov_i : ValidRec j ⊆ Finset.univ.biUnion ValidRecAt := by
        intro τ hτ
        rcases (Finset.mem_filter.mp hτ).2 with ⟨_, _, _, _, _, ⟨i, hi, hpc⟩, _, _⟩
        exact Finset.mem_biUnion.mpr ⟨⟨i.1, by omega⟩, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨hτ, by simpa using hpc⟩⟩
      have hsum_i : ∀ i : Fin (m + 1),
          (∑ τ ∈ ValidRecAt i,
            ∑ F ∈ Finset.univ.filter (fun F : ΩM => F₀ ⊔ trailGraph M hM τ ≤ F.1), μ F) ≤
            (2 * ((3 * d : ℕ) : ℝ) ^ (40 * ℓ)) * (C_part / (d : ℝ)) ^ h_cut *
              (∑ F ∈ Finset.univ.filter (fun F : ΩM => F₀ ≤ F.1), μ F) := by
        intro i
        let prefOf (τ : Fin (j + 1) → LPair L U) : Fin (m + 1) → LPair L U :=
          fun r => τ ⟨r.1, by omega⟩
        let Prefs := (ValidRecAt i).image prefOf
        rw [← Finset.sum_fiberwise_of_maps_to (t := Prefs) (g := prefOf)
          (fun τ hτ => Finset.mem_image_of_mem prefOf hτ)]
        have hper_pref : ∀ π ∈ Prefs,
            (∑ τ ∈ (ValidRecAt i).filter (fun τ => prefOf τ = π),
              ∑ F ∈ Finset.univ.filter (fun F : ΩM => F₀ ⊔ trailGraph M hM τ ≤ F.1), μ F) ≤
              (2 * ((3 * d : ℕ) : ℝ) ^ (40 * ℓ)) * (C_part / (d : ℝ)) ^ h_cut *
                (∑ F ∈ Finset.univ.filter (fun F : ΩM => F₀ ⊔ trailGraph M hM π ≤ F.1), μ F) := by
          intro π _
          let Fiber := (ValidRecAt i).filter (fun τ => prefOf τ = π)
          have hinj_end : Set.InjOn (fun τ : Fin (j + 1) → LPair L U => τ (Fin.last j)) Fiber := by
            intro τ₁ h₁ τ₂ h₂ hend
            have h₁' := Finset.mem_filter.mp h₁
            have h₂' := Finset.mem_filter.mp h₂
            have hV1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁'.1).1).2
            have hV2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂'.1).1).2
            have hpref_eq : prefOf τ₁ = prefOf τ₂ := h₁'.2.trans h₂'.2.symm
            let s₁ : Fin (h_cut + 1) → LPair L U := fun r => τ₁ ⟨m + r.1, by omega⟩
            let s₂ : Fin (h_cut + 1) → LPair L U := fun r => τ₂ ⟨m + r.1, by omega⟩
            have hs0 : s₁ 0 = s₂ 0 := by
              have := congrFun hpref_eq (Fin.last m)
              simpa [s₁, s₂, prefOf] using this
            have hslast : s₁ (Fin.last h_cut) = s₂ (Fin.last h_cut) := by
              have hidx : (⟨m + h_cut, by omega⟩ : Fin (j + 1)) = Fin.last j := Fin.ext (by simp; omega)
              simpa [s₁, s₂, hidx] using hend
            have hs_eq : s₁ = s₂ := unique_trail_of_high_girth hMsub hJsub hdisj hM hgirth
              (fun r => by
                have h := hV1.2.2.1 ⟨m + r.1, by omega⟩
                have hc : (⟨m + r.1, by omega⟩ : Fin j).castSucc = ⟨m + r.1, by omega⟩ := rfl
                have hs : (⟨m + r.1, by omega⟩ : Fin j).succ = ⟨m + (r.1 + 1), by omega⟩ :=
                  Fin.ext (by simp [Nat.add_assoc])
                rwa [hc, hs] at h)
              (fun r => by
                have h := hV2.2.2.1 ⟨m + r.1, by omega⟩
                have hc : (⟨m + r.1, by omega⟩ : Fin j).castSucc = ⟨m + r.1, by omega⟩ := rfl
                have hs : (⟨m + r.1, by omega⟩ : Fin j).succ = ⟨m + (r.1 + 1), by omega⟩ :=
                  Fin.ext (by simp [Nat.add_assoc])
                rwa [hc, hs] at h)
              hs0 hslast
            funext r
            have hr_lt : r.1 < j + 1 := r.isLt
            by_cases hr : r.1 ≤ m
            · have := congrFun hpref_eq ⟨r.1, by omega⟩
              simpa [prefOf] using this
            · have := congrFun hs_eq ⟨r.1 - m, by omega⟩
              have hidx : (⟨m + (r.1 - m), by omega⟩ : Fin (j + 1)) = r :=
                Fin.ext (by dsimp; omega)
              simpa [s₁, s₂, hidx] using this
          have hFiber_card : Fiber.card ≤ 2 * (3 * d) ^ (40 * ℓ) := by
            let B1 := Spec.ballFinset H (π i).1.1 (40 * ℓ)
            let B2 := Spec.ballFinset H (partnerOf M hM (π i).1).1 (40 * ℓ)
            let B12 := B1 ∪ B2
            let Cand := (B12.attach.filter (fun v => v.1 ∈ U)).image
              (fun v => if hv : v.1 ∈ U then pairOf hbip hMsub hM ⟨v.1, hv⟩ else a)
            have himg_sub : Fiber.image (fun τ => τ (Fin.last j)) ⊆ Cand := by
              intro q hq
              rcases Finset.mem_image.mp hq with ⟨τ, hτF, rfl⟩
              have hτF' := Finset.mem_filter.mp hτF
              have hpc := (Finset.mem_filter.mp hτF'.1).2
              have hπi : τ ⟨i.1, by omega⟩ = π i := congrFun hτF'.2 i
              rw [hπi] at hpc
              rcases hpc with ⟨x, hx, y, hy, hcl⟩
              have hyU : y ∈ U := by
                unfold pairVerts at hy
                simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                rcases hy with rfl | rfl <;> exact Subtype.coe_prop _
              have hyB : y ∈ B12 := by
                unfold pairVerts at hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl
                · exact Finset.mem_union_left _ (l62_mem_ballFinset_iff.mpr hcl)
                · exact Finset.mem_union_right _ (l62_mem_ballFinset_iff.mpr hcl)
              have hpq : pairOf hbip hMsub hM ⟨y, hyU⟩ = τ (Fin.last j) :=
                pairOf_eq_of_mem_pairVerts hbip hMsub hM (x := ⟨y, hyU⟩) hy
              simp only [Cand, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
              exact ⟨⟨y, hyB⟩, hyU, by simp [hyU, hpq]⟩
            have hB1_le : B1.card ≤ (3 * d) ^ (40 * ℓ) :=
              le_trans (card_ballFinset_le H hdegH _ _) (Nat.pow_le_pow_left (by omega) _)
            have hB2_le : B2.card ≤ (3 * d) ^ (40 * ℓ) :=
              le_trans (card_ballFinset_le H hdegH _ _) (Nat.pow_le_pow_left (by omega) _)
            calc
              Fiber.card = (Fiber.image (fun τ => τ (Fin.last j))).card :=
                (Finset.card_image_of_injOn hinj_end).symm
              _ ≤ Cand.card := Finset.card_le_card himg_sub
              _ ≤ (B12.attach.filter (fun v => v.1 ∈ U)).card := Finset.card_image_le
              _ ≤ B12.attach.card := Finset.card_le_card (Finset.filter_subset _ _)
              _ = B12.card := Finset.card_attach
              _ ≤ B1.card + B2.card := Finset.card_union_le _ _
              _ ≤ 2 * (3 * d) ^ (40 * ℓ) := by omega
          have hchain_τ : ∀ τ ∈ Fiber,
              (∑ F ∈ Finset.univ.filter (fun F : ΩM => F₀ ⊔ trailGraph M hM τ ≤ F.1), μ F) ≤
                (C_part / (d : ℝ)) ^ h_cut *
                  (∑ F ∈ Finset.univ.filter (fun F : ΩM => F₀ ⊔ trailGraph M hM π ≤ F.1), μ F) := by
            intro τ hτF
            have hτF' := Finset.mem_filter.mp hτF
            have hV := (Finset.mem_filter.mp (Finset.mem_filter.mp hτF'.1).1).2
            rcases hV with ⟨_, _, hadj_τ, hinj_c, hinj_s, _, hnostop_τ, hfar_Recs⟩
            let prefτ (t : ℕ) (ht : t ≤ h_cut) : Fin (m + t + 1) → LPair L U :=
              fun r => τ ⟨r.1, by omega⟩
            let G_step (t : ℕ) (ht : t ≤ h_cut) : SimpleGraph U :=
              F₀ ⊔ trailGraph M hM (prefτ t ht)
            have hstep_le : ∀ t (ht : t ≤ h_cut),
                (∑ F ∈ Finset.univ.filter (fun F : ΩM => G_step t ht ≤ F.1), μ F) ≤
                  (C_part / (d : ℝ)) ^ t *
                    (∑ F ∈ Finset.univ.filter (fun F : ΩM => G_step 0 (Nat.zero_le _) ≤ F.1), μ F) := by
              intro t
              induction t with
              | zero =>
                intro _; simp
              | succ t iht =>
                intro ht
                have ht' : t ≤ h_cut := Nat.le_of_succ_le ht
                let Gt := G_step t ht'
                let e_u : U := partnerOf M hM (τ ⟨m + t, by omega⟩).1
                let e_v : U := (τ ⟨m + t + 1, by omega⟩).1
                have he_adj : J.Adj e_u e_v := hadj_τ ⟨m + t, by omega⟩
                have hGt_succ : ∀ F : ΩM, G_step (t + 1) ht ≤ F.1 ↔ Gt ≤ F.1 ∧ F.1.Adj e_u e_v := by
                  intro F
                  constructor
                  · intro hle
                    refine ⟨?_, ?_⟩
                    · refine sup_le (le_trans le_sup_left hle) ?_
                      intro x y hxy
                      apply hle; right
                      rw [trailGraph, SimpleGraph.fromEdgeSet_adj] at hxy ⊢
                      rcases hxy.1 with ⟨r, hr⟩
                      exact ⟨⟨⟨r.1, by omega⟩, hr⟩, hxy.2⟩
                    · apply hle; right
                      rw [trailGraph, SimpleGraph.fromEdgeSet_adj]
                      exact ⟨⟨⟨m + t, by omega⟩, rfl⟩, he_adj.ne⟩
                  · rintro ⟨hle, hFuv⟩
                    refine sup_le (le_trans le_sup_left hle) ?_
                    intro x y hxy
                    rw [trailGraph, SimpleGraph.fromEdgeSet_adj] at hxy
                    rcases hxy.1 with ⟨r, hr⟩
                    by_cases hlast : r.1 < m + t
                    · apply hle; right
                      rw [trailGraph, SimpleGraph.fromEdgeSet_adj]
                      exact ⟨⟨⟨r.1, hlast⟩, hr⟩, hxy.2⟩
                    · have hr_eq : r.1 = m + t := by omega
                      have hsym : s(x, y) = s(e_u, e_v) := by simpa [prefτ, e_u, e_v, hr_eq] using hr
                      rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                      · exact hFuv
                      · exact hFuv.symm
                have hfilt_eq : Finset.univ.filter (fun F : ΩM => G_step (t + 1) ht ≤ F.1) =
                    Finset.univ.filter (fun F : ΩM => Gt ≤ F.1 ∧ F.1.Adj e_u e_v) := by
                  ext F; simp [hGt_succ]
                rw [hfilt_eq]
                by_cases hext : ∃ F : ΩM, Gt ≤ F.1
                · have hGt_le : Gt ≤ J := sup_le hF₀_le
                    (trailGraph_le hM (fun r => hadj_τ ⟨r.1, by omega⟩))
                  have hdisj_V : ∀ x : U, F₀.degree x = 1 → x.1 ∉ trailVerts M hM τ := by
                    intro x hx hmem
                    rcases hRec_cov x hx with ⟨A, hA, hxA⟩
                    exact hfar_Recs A hA x.1 hmem x.1 hxA ⟨SimpleGraph.Reachable.refl _, by simp⟩
                  have htr_sub : ∀ {x y : U}, (trailGraph M hM (prefτ t ht')).Adj x y →
                      x.1 ∈ trailVerts M hM τ := by
                    intro x y hxy
                    have hx := mem_trailVerts_of_trailGraph_adj hM hxy
                    rcases Finset.mem_biUnion.mp hx with ⟨r, _, hxr⟩
                    exact Finset.mem_biUnion.mpr ⟨⟨r.1, by omega⟩, Finset.mem_univ _, hxr⟩
                  have hinj_pc : Function.Injective (fun r : Fin (m + t) => prefτ t ht' r.castSucc) := by
                    intro r₁ r₂ heq
                    have h := hinj_c (show τ (⟨r₁.1, by omega⟩ : Fin j).castSucc =
                      τ (⟨r₂.1, by omega⟩ : Fin j).castSucc from heq)
                    have hv : r₁.1 = r₂.1 := congrArg (fun x : Fin j => x.1) h
                    exact Fin.ext hv
                  have hinj_ps : Function.Injective (fun r : Fin (m + t) => prefτ t ht' r.succ) := by
                    intro r₁ r₂ heq
                    have h := hinj_s (show τ (⟨r₁.1, by omega⟩ : Fin j).succ =
                      τ (⟨r₂.1, by omega⟩ : Fin j).succ from heq)
                    have hv : r₁.1 = r₂.1 := congrArg (fun x : Fin j => x.1) h
                    exact Fin.ext hv
                  have hGt_deg : ∀ x : U, Gt.degree x ≤ 1 :=
                    sup_degree_le_one_of_disjoint hF₀_deg
                      (trailGraph_degree_le_one hbip hMsub hM hinj_pc hinj_ps)
                      (fun x _ hx1 hTr => hdisj_V x hx1 (htr_sub hTr))
                  have hGt_sp : ∀ (x : V) (l : ℕ), 1 ≤ l → l ≤ u →
                      (((Finset.univ.filter (fun z : U => Gt.degree z = 1)).map
                          ⟨Subtype.val, Subtype.val_injective⟩) ∩
                        Spec.ballFinset H x l).card ≤ 10 * (2 * l + 1) := by
                    intro x l hl1 hlu
                    refine sparse_union_ball_bound (Recs := trailVerts M hM τ :: Recs) ?_ ?_ ?_ x l hl1 hlu
                    · intro v hv
                      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                        Function.Embedding.coeFn_mk] at hv
                      rcases hv with ⟨z, hz, rfl⟩
                      have hne : (Gt.neighborFinset z).Nonempty :=
                        Finset.card_pos.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree, hz]; norm_num)
                      rcases hne with ⟨y, hy⟩
                      rcases (SimpleGraph.mem_neighborFinset _ _ _).mp hy with hF0 | hTr
                      · have h1 : F₀.degree z = 1 := by
                          have := hF₀_deg z
                          have : 0 < F₀.degree z := by
                            rw [← SimpleGraph.card_neighborFinset_eq_degree]
                            exact Finset.card_pos.mpr ⟨y, (SimpleGraph.mem_neighborFinset _ _ _).mpr hF0⟩
                          omega
                        rcases hRec_cov z h1 with ⟨A, hA, hzA⟩
                        exact ⟨A, List.mem_cons_of_mem _ hA, hzA⟩
                      · exact ⟨trailVerts M hM τ, List.mem_cons_self, htr_sub hTr⟩
                    · intro A hA
                      rcases List.mem_cons.mp hA with rfl | hA'
                      · exact trailVerts_recordSparse hMsub hJsub hdisj hM h2u hu_hcut hgirth hadj_τ hnostop_τ
                      · exact hRec_sp A hA'
                    · exact List.Pairwise.cons hfar_Recs hRec_far
                  have heu_deg0 : Gt.degree e_u = 0 := by
                    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
                      Finset.eq_empty_iff_forall_notMem]
                    intro y hy
                    rcases (SimpleGraph.mem_neighborFinset _ _ _).mp hy with hF0 | hTr
                    · have h1 : F₀.degree e_u = 1 := by
                        have := hF₀_deg e_u
                        have : 0 < F₀.degree e_u := by
                          rw [← SimpleGraph.card_neighborFinset_eq_degree]
                          exact Finset.card_pos.mpr ⟨y, (SimpleGraph.mem_neighborFinset _ _ _).mpr hF0⟩
                        omega
                      exact hdisj_V e_u h1 (Finset.mem_biUnion.mpr
                        ⟨⟨m + t, by omega⟩, Finset.mem_univ _, by simp [e_u, pairVerts]⟩)
                    · rw [trailGraph, SimpleGraph.fromEdgeSet_adj] at hTr
                      rcases hTr.1 with ⟨r, hr⟩
                      rcases Sym2.eq_iff.mp hr with ⟨h1, _⟩ | ⟨h1, _⟩
                      · have hr_eq : (⟨m + t, by omega⟩ : Fin j) = ⟨r.1, by omega⟩ :=
                          hinj_c (Subtype.ext (partnerOf_injective M hM (by simpa [e_u, prefτ] using h1)))
                        have : m + t = r.1 := congrArg Fin.val hr_eq
                        omega
                      · have hnotL := partnerOf_not_mem_left hbip hMsub hM (τ ⟨m + t, by omega⟩).2
                        dsimp only [e_u, prefτ] at h1
                        exact hnotL (by rw [h1]; exact (τ ⟨r.1 + 1, by omega⟩).2)
                  have hev_deg0 : Gt.degree e_v = 0 := by
                    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
                      Finset.eq_empty_iff_forall_notMem]
                    intro y hy
                    rcases (SimpleGraph.mem_neighborFinset _ _ _).mp hy with hF0 | hTr
                    · have h1 : F₀.degree e_v = 1 := by
                        have := hF₀_deg e_v
                        have : 0 < F₀.degree e_v := by
                          rw [← SimpleGraph.card_neighborFinset_eq_degree]
                          exact Finset.card_pos.mpr ⟨y, (SimpleGraph.mem_neighborFinset _ _ _).mpr hF0⟩
                        omega
                      exact hdisj_V e_v h1 (Finset.mem_biUnion.mpr
                        ⟨⟨m + t + 1, by omega⟩, Finset.mem_univ _, by simp [e_v, pairVerts]⟩)
                    · rw [trailGraph, SimpleGraph.fromEdgeSet_adj] at hTr
                      rcases hTr.1 with ⟨r, hr⟩
                      rcases Sym2.eq_iff.mp hr with ⟨h1, _⟩ | ⟨h1, _⟩
                      · have hL := (τ ⟨m + t + 1, by omega⟩).2
                        simp only [e_v, prefτ, Fin.val_castSucc] at h1
                        exact partnerOf_not_mem_left hbip hMsub hM (τ ⟨r.1, by omega⟩).2
                          (by rw [← h1]; exact hL)
                      · have hr_eq : (⟨m + t, by omega⟩ : Fin j) = ⟨r.1, by omega⟩ :=
                          hinj_s (Subtype.ext (by simpa [e_v, prefτ] using h1))
                        have : m + t = r.1 := congrArg Fin.val hr_eq
                        omega
                  have h1step := h61_cond Gt hGt_le hGt_deg hext hGt_sp e_u e_v he_adj heu_deg0 hev_deg0
                  have hCd_nn : 0 ≤ C_part / (d : ℝ) := div_nonneg (le_of_lt hC_pos) (Nat.cast_nonneg d)
                  calc
                    ∑ F ∈ Finset.univ.filter (fun F : ΩM => Gt ≤ F.1 ∧ F.1.Adj e_u e_v), μ F
                        ≤ (C_part / (d : ℝ)) * (∑ F ∈ Finset.univ.filter (fun F : ΩM => Gt ≤ F.1), μ F) :=
                          h1step
                    _ ≤ (C_part / (d : ℝ)) * ((C_part / (d : ℝ)) ^ t *
                          (∑ F ∈ Finset.univ.filter (fun F : ΩM => G_step 0 (Nat.zero_le _) ≤ F.1), μ F)) :=
                          mul_le_mul_of_nonneg_left (iht ht') hCd_nn
                    _ = (C_part / (d : ℝ)) ^ (t + 1) *
                          (∑ F ∈ Finset.univ.filter (fun F : ΩM => G_step 0 (Nat.zero_le _) ≤ F.1), μ F) := by
                          rw [pow_succ', mul_assoc]
                · have hemp : Finset.univ.filter (fun F : ΩM => Gt ≤ F.1 ∧ F.1.Adj e_u e_v) = ∅ := by
                    rw [Finset.filter_eq_empty_iff]
                    intro F _ ⟨hle, _⟩
                    exact hext ⟨F, hle⟩
                  rw [hemp, Finset.sum_empty]
                  exact mul_nonneg (pow_nonneg (div_nonneg (le_of_lt hC_pos) (Nat.cast_nonneg d)) _)
                    (Finset.sum_nonneg (fun F _ => hμ_nn F))
            have hfinal := hstep_le h_cut le_rfl
            have hG_top : G_step h_cut le_rfl = F₀ ⊔ trailGraph M hM τ := by
              dsimp only [G_step]
              congr 1
              ext x y
              simp only [trailGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
              constructor
              · rintro ⟨⟨r, hr⟩, hne⟩
                exact ⟨⟨⟨r.1, by omega⟩, hr⟩, hne⟩
              · rintro ⟨⟨r, hr⟩, hne⟩
                exact ⟨⟨⟨r.1, by omega⟩, hr⟩, hne⟩
            have hG_bot : G_step 0 (Nat.zero_le _) = F₀ ⊔ trailGraph M hM π := by
              dsimp only [G_step]
              congr 1
              ext x y
              simp only [trailGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
              have hpref_eq : ∀ r : Fin (m + 1), prefτ 0 (Nat.zero_le _) r = π r := by
                intro r
                exact congrFun hτF'.2 r
              constructor
              · rintro ⟨⟨r, hr⟩, hne⟩
                refine ⟨⟨r, ?_⟩, hne⟩
                rwa [hpref_eq r.castSucc, hpref_eq r.succ] at hr
              · rintro ⟨⟨r, hr⟩, hne⟩
                refine ⟨⟨r, ?_⟩, hne⟩
                rwa [hpref_eq r.castSucc, hpref_eq r.succ]
            rwa [hG_top, hG_bot] at hfinal
          calc
            ∑ τ ∈ Fiber, ∑ F ∈ Finset.univ.filter (fun F : ΩM => F₀ ⊔ trailGraph M hM τ ≤ F.1), μ F
                ≤ ∑ _τ ∈ Fiber, (C_part / (d : ℝ)) ^ h_cut *
                    (∑ F ∈ Finset.univ.filter (fun F : ΩM => F₀ ⊔ trailGraph M hM π ≤ F.1), μ F) :=
                  Finset.sum_le_sum hchain_τ
            _ = (Fiber.card : ℝ) * ((C_part / (d : ℝ)) ^ h_cut *
                  (∑ F ∈ Finset.univ.filter (fun F : ΩM => F₀ ⊔ trailGraph M hM π ≤ F.1), μ F)) := by
                  simp
            _ ≤ (2 * ((3 * d : ℕ) : ℝ) ^ (40 * ℓ)) * ((C_part / (d : ℝ)) ^ h_cut *
                  (∑ F ∈ Finset.univ.filter (fun F : ΩM => F₀ ⊔ trailGraph M hM π ≤ F.1), μ F)) := by
                  refine mul_le_mul_of_nonneg_right ?_
                    (mul_nonneg (pow_nonneg (div_nonneg (le_of_lt hC_pos) (Nat.cast_nonneg d)) _)
                      (Finset.sum_nonneg (fun F _ => hμ_nn F)))
                  exact_mod_cast hFiber_card
            _ = (2 * ((3 * d : ℕ) : ℝ) ^ (40 * ℓ)) * (C_part / (d : ℝ)) ^ h_cut *
                  (∑ F ∈ Finset.univ.filter (fun F : ΩM => F₀ ⊔ trailGraph M hM π ≤ F.1), μ F) := by
                  ring
        have hdisj_pref : (Prefs : Set (Fin (m + 1) → LPair L U)).PairwiseDisjoint
            (fun π => Finset.univ.filter (fun F : ΩM => F₀ ⊔ trailGraph M hM π ≤ F.1)) := by
          intro π₁ hπ₁ π₂ hπ₂ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro F hF₁ hF₂
          apply hne
          have h1 := (Finset.mem_filter.mp hF₁).2
          have h2 := (Finset.mem_filter.mp hF₂).2
          rcases Finset.mem_image.mp hπ₁ with ⟨τ₁, hτ₁, rfl⟩
          rcases Finset.mem_image.mp hπ₂ with ⟨τ₂, hτ₂, rfl⟩
          have hV1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hτ₁).1).2
          have hV2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hτ₂).1).2
          funext r
          rcases r with ⟨k, hk⟩
          induction k with
          | zero =>
            simp only [prefOf]
            exact hV1.2.1.trans hV2.2.1.symm
          | succ k ihk =>
            have hprev := ihk (by omega)
            have he1 : F.1.Adj (partnerOf M hM (prefOf τ₁ ⟨k, by omega⟩).1) (prefOf τ₁ ⟨k + 1, hk⟩).1 := by
              apply h1; right
              rw [trailGraph, SimpleGraph.fromEdgeSet_adj]
              have hJ1 : J.Adj (partnerOf M hM (prefOf τ₁ ⟨k, by omega⟩).1) (prefOf τ₁ ⟨k + 1, hk⟩).1 :=
                hV1.2.2.1 ⟨k, by omega⟩
              exact ⟨⟨⟨k, by omega⟩, rfl⟩, hJ1.ne⟩
            have he2 : F.1.Adj (partnerOf M hM (prefOf τ₂ ⟨k, by omega⟩).1) (prefOf τ₂ ⟨k + 1, hk⟩).1 := by
              apply h2; right
              rw [trailGraph, SimpleGraph.fromEdgeSet_adj]
              have hJ2 : J.Adj (partnerOf M hM (prefOf τ₂ ⟨k, by omega⟩).1) (prefOf τ₂ ⟨k + 1, hk⟩).1 :=
                hV2.2.2.1 ⟨k, by omega⟩
              exact ⟨⟨⟨k, by omega⟩, rfl⟩, hJ2.ne⟩
            rw [← hprev] at he2
            exact Subtype.ext (((partnerOf_eq_iff F.1 F.2.2 _ _).mpr he1).symm.trans
              ((partnerOf_eq_iff F.1 F.2.2 _ _).mpr he2))
        have hsum_pref : (∑ π ∈ Prefs,
            ∑ F ∈ Finset.univ.filter (fun F : ΩM => F₀ ⊔ trailGraph M hM π ≤ F.1), μ F) ≤
            ∑ F ∈ Finset.univ.filter (fun F : ΩM => F₀ ≤ F.1), μ F := by
          rw [← Finset.sum_biUnion hdisj_pref]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun F _ _ => hμ_nn F)
          intro F hF
          rcases Finset.mem_biUnion.mp hF with ⟨π, _, hFπ⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans le_sup_left (Finset.mem_filter.mp hFπ).2⟩
        calc
          ∑ π ∈ Prefs, ∑ τ ∈ (ValidRecAt i).filter (fun τ => prefOf τ = π),
              ∑ F ∈ Finset.univ.filter (fun F : ΩM => F₀ ⊔ trailGraph M hM τ ≤ F.1), μ F
              ≤ ∑ π ∈ Prefs, (2 * ((3 * d : ℕ) : ℝ) ^ (40 * ℓ)) * (C_part / (d : ℝ)) ^ h_cut *
                  (∑ F ∈ Finset.univ.filter (fun F : ΩM => F₀ ⊔ trailGraph M hM π ≤ F.1), μ F) :=
                Finset.sum_le_sum hper_pref
          _ = (2 * ((3 * d : ℕ) : ℝ) ^ (40 * ℓ)) * (C_part / (d : ℝ)) ^ h_cut *
                ∑ π ∈ Prefs, ∑ F ∈ Finset.univ.filter (fun F : ΩM => F₀ ⊔ trailGraph M hM π ≤ F.1), μ F :=
                (Finset.mul_sum _ _ _).symm
          _ ≤ (2 * ((3 * d : ℕ) : ℝ) ^ (40 * ℓ)) * (C_part / (d : ℝ)) ^ h_cut *
                ∑ F ∈ Finset.univ.filter (fun F : ΩM => F₀ ≤ F.1), μ F :=
                mul_le_mul_of_nonneg_left hsum_pref (by positivity)
      calc
        ∑ τ ∈ ValidRec j, ∑ F ∈ Finset.univ.filter (fun F : ΩM => F₀ ⊔ trailGraph M hM τ ≤ F.1), μ F
            ≤ ∑ τ ∈ Finset.univ.biUnion ValidRecAt,
                ∑ F ∈ Finset.univ.filter (fun F : ΩM => F₀ ⊔ trailGraph M hM τ ≤ F.1), μ F :=
              Finset.sum_le_sum_of_subset_of_nonneg hcov_i
                (fun _ _ _ => Finset.sum_nonneg (fun F _ => hμ_nn F))
        _ ≤ ∑ i : Fin (m + 1), ∑ τ ∈ ValidRecAt i,
                ∑ F ∈ Finset.univ.filter (fun F : ΩM => F₀ ⊔ trailGraph M hM τ ≤ F.1), μ F :=
              sum_biUnion_le_sum
                (fun _ => Finset.sum_nonneg (fun F _ => hμ_nn F))
        _ ≤ ∑ _i : Fin (m + 1), (2 * ((3 * d : ℕ) : ℝ) ^ (40 * ℓ)) * (C_part / (d : ℝ)) ^ h_cut *
                ∑ F ∈ Finset.univ.filter (fun F : ΩM => F₀ ≤ F.1), μ F :=
              Finset.sum_le_sum (fun i _ => hsum_i i)
        _ = ((m + 1 : ℕ) : ℝ) * ((2 * ((3 * d : ℕ) : ℝ) ^ (40 * ℓ)) * (C_part / (d : ℝ)) ^ h_cut *
                ∑ F ∈ Finset.univ.filter (fun F : ΩM => F₀ ≤ F.1), μ F) := by simp
        _ ≤ ((4 * L_len + 1 : ℕ) : ℝ) * (2 * ((3 * d : ℕ) : ℝ) ^ (40 * ℓ)) *
                (C_part / (d : ℝ)) ^ h_cut *
                ∑ F ∈ Finset.univ.filter (fun F : ΩM => F₀ ≤ F.1), μ F := by
              have hm_le : ((m + 1 : ℕ) : ℝ) ≤ ((4 * L_len + 1 : ℕ) : ℝ) := by
                exact_mod_cast (show m + 1 ≤ 4 * L_len + 1 by omega)
              have hnn : 0 ≤ (2 * ((3 * d : ℕ) : ℝ) ^ (40 * ℓ)) * (C_part / (d : ℝ)) ^ h_cut *
                  ∑ F ∈ Finset.univ.filter (fun F : ΩM => F₀ ≤ F.1), μ F :=
                mul_nonneg (by positivity) (Finset.sum_nonneg (fun F _ => hμ_nn F))
              have hmul := mul_le_mul_of_nonneg_right hm_le hnn
              linarith [show ((4 * L_len + 1 : ℕ) : ℝ) *
                ((2 * ((3 * d : ℕ) : ℝ) ^ (40 * ℓ)) * (C_part / (d : ℝ)) ^ h_cut *
                  ∑ F ∈ Finset.univ.filter (fun F : ΩM => F₀ ≤ F.1), μ F) =
                ((4 * L_len + 1 : ℕ) : ℝ) * (2 * ((3 * d : ℕ) : ℝ) ^ (40 * ℓ)) *
                  (C_part / (d : ℝ)) ^ h_cut *
                  ∑ F ∈ Finset.univ.filter (fun F : ΩM => F₀ ≤ F.1), μ F by ring]
    have hcov_Ev : Ev ⊆ (Finset.range (4 * L_len + 1)).biUnion (fun j =>
        (ValidRec j).biUnion (fun τ => Ev.filter (fun F => F₀ ⊔ trailGraph M hM τ ≤ F.1))) := by
      intro F hF
      have hv := hmem_valid F hF
      let j_ev := recLen hbip M F.1 hMsub (le_trans F.2.1 hJsub) hM F.2.2 L_len h_cut (40 * ℓ) a
      have hj_le : j_ev ≤ 4 * L_len := hv.1
      refine Finset.mem_biUnion.mpr ⟨j_ev, Finset.mem_range.mpr (by omega), ?_⟩
      exact Finset.mem_biUnion.mpr ⟨_, hv.2.1, Finset.mem_filter.mpr ⟨hF, hv.2.2.1⟩⟩
    have hsum_Ev : (∑ F ∈ Ev, μ F) ≤
        ∑ j ∈ Finset.range (4 * L_len + 1),
          ∑ τ ∈ ValidRec j, ∑ F ∈ Ev.filter (fun F => F₀ ⊔ trailGraph M hM τ ≤ F.1), μ F := by
      calc
        ∑ F ∈ Ev, μ F
            ≤ ∑ F ∈ (Finset.range (4 * L_len + 1)).biUnion (fun j =>
                (ValidRec j).biUnion (fun τ => Ev.filter (fun F => F₀ ⊔ trailGraph M hM τ ≤ F.1))),
                μ F :=
              Finset.sum_le_sum_of_subset_of_nonneg hcov_Ev (fun F _ _ => hμ_nn F)
        _ ≤ ∑ j ∈ Finset.range (4 * L_len + 1),
              ∑ F ∈ (ValidRec j).biUnion (fun τ => Ev.filter (fun F => F₀ ⊔ trailGraph M hM τ ≤ F.1)),
                μ F :=
              sum_biUnion_le_sum hμ_nn
        _ ≤ ∑ j ∈ Finset.range (4 * L_len + 1),
              ∑ τ ∈ ValidRec j, ∑ F ∈ Ev.filter (fun F => F₀ ⊔ trailGraph M hM τ ≤ F.1), μ F :=
              Finset.sum_le_sum (fun j _ => sum_biUnion_le_sum hμ_nn)
    calc
      ∑ F ∈ Ev, μ F
          ≤ ∑ j ∈ Finset.range (4 * L_len + 1),
              ∑ τ ∈ ValidRec j, ∑ F ∈ Ev.filter (fun F => F₀ ⊔ trailGraph M hM τ ≤ F.1), μ F :=
            hsum_Ev
      _ ≤ ∑ j ∈ Finset.range (4 * L_len + 1),
            ∑ τ ∈ ValidRec j, q_rec ^ rest.length *
              ∑ F ∈ Finset.univ.filter (fun F : ΩM => F₀ ⊔ trailGraph M hM τ ≤ F.1), μ F :=
            Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun τ hτ => hstep_ih j τ hτ))
      _ = q_rec ^ rest.length * ∑ j ∈ Finset.range (4 * L_len + 1),
            ∑ τ ∈ ValidRec j,
              ∑ F ∈ Finset.univ.filter (fun F : ΩM => F₀ ⊔ trailGraph M hM τ ≤ F.1), μ F := by
            simp_rw [← Finset.mul_sum]
      _ ≤ q_rec ^ rest.length * ∑ _j ∈ Finset.range (4 * L_len + 1),
            ((4 * L_len + 1 : ℕ) : ℝ) * (2 * ((3 * d : ℕ) : ℝ) ^ (40 * ℓ)) *
              (C_part / (d : ℝ)) ^ h_cut *
              (∑ F ∈ Finset.univ.filter (fun F : ΩM => F₀ ≤ F.1), μ F) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j hj => ?_)) (by positivity)
            by_cases hj_ge : h_cut ≤ j
            · exact hsingle_j j hj_ge (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
            · have hemp : ValidRec j = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro τ _ hτ
                exact hj_ge hτ.1
              rw [hemp, Finset.sum_empty]
              exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun F _ => hμ_nn F))
      _ = q_rec ^ (a :: rest).length * (∑ F ∈ Finset.univ.filter (fun F : ΩM => F₀ ≤ F.1), μ F) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, List.length_cons,
              pow_succ', q_rec]
            ring

/-- Abstract inductive lower bound on the sum of product weights over pairwise `Far` `s`-tuples. -/
private lemma sum_separated_tuples_ge {α : Type*} [Fintype α] [DecidableEq α]
    (Bad : Finset α) (wt : α → ℝ) (Far : α → α → Prop) [DecidableRel Far]
    (hwt_nn : ∀ x, 0 ≤ wt x) (hFar_symm : ∀ x y, Far x y → Far y x)
    {s : ℕ} {B_excl M_rem : ℝ} (hB_nn : 0 ≤ B_excl) (hM_nn : 0 ≤ M_rem)
    (hstep : ∀ p : α, ∑ q ∈ Bad.filter (fun q => ¬ Far q p), wt q ≤ B_excl)
    (htot : (s : ℝ) * B_excl + M_rem ≤ ∑ q ∈ Bad, wt q) :
    M_rem ^ s ≤
      ∑ a : Fin s → α,
        if (∀ r : Fin s, a r ∈ Bad) ∧ (∀ r₁ r₂ : Fin s, r₁ ≠ r₂ → Far (a r₁) (a r₂))
        then ∏ r : Fin s, wt (a r) else 0 := by
  have hind : ∀ k ≤ s,
      M_rem ^ k ≤
        ∑ a : Fin k → α,
          if (∀ r : Fin k, a r ∈ Bad) ∧ (∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → Far (a r₁) (a r₂))
          then ∏ r : Fin k, wt (a r) else 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ihk =>
      intro hk
      let GoodK (a : Fin k → α) : Prop :=
        (∀ r : Fin k, a r ∈ Bad) ∧ (∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → Far (a r₁) (a r₂))
      let GoodK1 (b : Fin (k + 1) → α) : Prop :=
        (∀ r : Fin (k + 1), b r ∈ Bad) ∧ (∀ r₁ r₂ : Fin (k + 1), r₁ ≠ r₂ → Far (b r₁) (b r₂))
      have hsplit :
          (∑ b : Fin (k + 1) → α, if GoodK1 b then ∏ r : Fin (k + 1), wt (b r) else 0) =
          ∑ a : Fin k → α,
            if GoodK a then
              (∏ r : Fin k, wt (a r)) *
              (∑ q ∈ Bad.filter (fun q => ∀ r : Fin k, Far q (a r)), wt q)
            else 0 := by
        let e0 : (α × (Fin k → α)) ≃ (Fin (k + 1) → α) := Fin.consEquiv (fun _ : Fin (k + 1) => α)
        rw [← Fintype.sum_equiv e0
          (fun p => if GoodK1 (e0 p) then ∏ r : Fin (k + 1), wt (e0 p r) else 0)
          (fun b => if GoodK1 b then ∏ r : Fin (k + 1), wt (b r) else 0)
          (fun _ => rfl)]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        have hcons_iff : ∀ q : α,
            GoodK1 (Fin.cons q a) ↔ GoodK a ∧ q ∈ Bad ∧ ∀ r : Fin k, Far q (a r) := by
          intro q
          constructor
          · rintro ⟨hb, hf⟩
            refine ⟨⟨fun r => hb r.succ, fun r₁ r₂ hne =>
              hf r₁.succ r₂.succ (fun h => hne (Fin.succ_injective _ h))⟩,
              hb 0, fun r => hf 0 r.succ (Fin.succ_ne_zero r).symm⟩
          · rintro ⟨⟨hb, hf⟩, hqB, hqf⟩
            refine ⟨fun r => Fin.cases hqB hb r, ?_⟩
            intro r₁ r₂
            refine Fin.cases ?_ (fun m₁ => ?_) r₁
            · refine Fin.cases (fun h => (h rfl).elim) (fun m₂ _ => hqf m₂) r₂
            · refine Fin.cases (fun _ => hFar_symm _ _ (hqf m₁))
                (fun m₂ h => hf m₁ m₂ (fun hm => h (by rw [hm]))) r₂
        by_cases ha : GoodK a
        · simp only [ha, ↓reduceIte]
          have hbad_sum : ∑ q ∈ Bad.filter (fun q => ∀ r : Fin k, Far q (a r)), wt q =
              ∑ q : α, if q ∈ Bad ∧ ∀ r : Fin k, Far q (a r) then wt q else 0 := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext q; simp
          rw [hbad_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun q _ => ?_)
          have hgood_q : GoodK1 (e0 (q, a)) ↔ q ∈ Bad ∧ ∀ r : Fin k, Far q (a r) := by
            change GoodK1 (Fin.cons q a) ↔ _
            rw [hcons_iff q]
            exact ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩
          by_cases hq : q ∈ Bad ∧ ∀ r : Fin k, Far q (a r)
          · have hgq : GoodK1 (e0 (q, a)) := hgood_q.mpr hq
            have hite1 : (if GoodK1 (e0 (q, a)) then ∏ r : Fin (k + 1), wt (e0 (q, a) r) else 0) =
                ∏ r : Fin (k + 1), wt (e0 (q, a) r) := by simp [hgq]
            have hite2 : (if q ∈ Bad ∧ ∀ r : Fin k, Far q (a r) then wt q else 0) = wt q := by
              simp [hq]
            rw [hite1, hite2]
            change ∏ r : Fin (k + 1), wt (Fin.cons (α := fun _ => α) q a r) = _
            rw [Fin.prod_univ_succ, mul_comm]
            simp [Fin.cons_zero, Fin.cons_succ]
          · have hgq : ¬ GoodK1 (e0 (q, a)) := mt hgood_q.mp hq
            have hite1 : (if GoodK1 (e0 (q, a)) then ∏ r : Fin (k + 1), wt (e0 (q, a) r) else 0) =
                0 := by simp [hgq]
            have hite2 : (if q ∈ Bad ∧ ∀ r : Fin k, Far q (a r) then wt q else 0) = 0 := by
              simp [hq]
            rw [hite1, hite2, mul_zero]
        · simp only [ha, ↓reduceIte]
          refine Finset.sum_eq_zero (fun q _ => ?_)
          have hnot : ¬ GoodK1 (e0 (q, a)) := by
            change ¬ GoodK1 (Fin.cons q a)
            rw [hcons_iff q]
            exact fun h => ha h.1
          simp only [hnot, ↓reduceIte]
      have havail : ∀ a : Fin k → α,
          M_rem ≤ ∑ q ∈ Bad.filter (fun q => ∀ r : Fin k, Far q (a r)), wt q := by
        intro a
        let Excl := Bad.filter (fun q => ¬ ∀ r : Fin k, Far q (a r))
        let Avail := Bad.filter (fun q => ∀ r : Fin k, Far q (a r))
        have hpart : ∑ q ∈ Avail, wt q + ∑ q ∈ Excl, wt q = ∑ q ∈ Bad, wt q :=
          Finset.sum_filter_add_sum_filter_not Bad _ _
        have hExcl_sub : Excl ⊆ (Finset.univ : Finset (Fin k)).biUnion
            (fun r => Bad.filter (fun q => ¬ Far q (a r))) := by
          intro q hq
          rcases Finset.mem_filter.mp hq with ⟨hqB, hnot⟩
          push Not at hnot
          rcases hnot with ⟨r, hr⟩
          exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hqB, hr⟩⟩
        have hExcl_wt : ∑ q ∈ Excl, wt q ≤ (s : ℝ) * B_excl := by
          calc
            ∑ q ∈ Excl, wt q
                ≤ ∑ q ∈ (Finset.univ : Finset (Fin k)).biUnion
                    (fun r => Bad.filter (fun q => ¬ Far q (a r))), wt q :=
                  Finset.sum_le_sum_of_subset_of_nonneg hExcl_sub (fun q _ _ => hwt_nn q)
            _ ≤ ∑ r : Fin k, ∑ q ∈ Bad.filter (fun q => ¬ Far q (a r)), wt q :=
                  sum_biUnion_le_sum hwt_nn
            _ ≤ ∑ _r : Fin k, B_excl := Finset.sum_le_sum (fun r _ => hstep (a r))
            _ = (k : ℝ) * B_excl := by simp
            _ ≤ (s : ℝ) * B_excl :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_of_succ_le hk)) hB_nn
        linarith
      rw [hsplit]
      calc
        M_rem ^ (k + 1) = M_rem ^ k * M_rem := pow_succ _ k
        _ ≤ (∑ a : Fin k → α, if GoodK a then ∏ r : Fin k, wt (a r) else 0) * M_rem :=
              mul_le_mul_of_nonneg_right (ihk (Nat.le_of_succ_le hk)) hM_nn
        _ = ∑ a : Fin k → α, if GoodK a then (∏ r : Fin k, wt (a r)) * M_rem else 0 := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl (fun a _ => by split_ifs <;> ring)
        _ ≤ ∑ a : Fin k → α,
              if GoodK a then
                (∏ r : Fin k, wt (a r)) *
                (∑ q ∈ Bad.filter (fun q => ∀ r : Fin k, Far q (a r)), wt q)
              else 0 := by
              refine Finset.sum_le_sum (fun a _ => ?_)
              split_ifs
              · exact mul_le_mul_of_nonneg_left (havail a)
                  (Finset.prod_nonneg (fun r _ => hwt_nn (a r)))
              · exact le_rfl
  exact hind s le_rfl

open Classical in
/-- Forced-end simultaneous weight bound (6.5):
given a family of nonnegative weight functions `ω_ι` (with L1 and Linf bounds `W1_ι`,
`Winf_ι`), there exists a perfect matching `F ≤ J` whose bad pairs simultaneously satisfy
`∑ p ∈ Bad(F), pairWeight ω_ι p ≤ exclBound * Winf_ι + p_quarter * W1_ι` for every `ι`. -/
theorem exists_matching_forced_bound {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {L R : Set V} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    (hbip : BipartiteParts H L R)
    {U : Finset V} (M J : SimpleGraph U) [DecidableRel M.Adj] [DecidableRel J.Adj]
    (hMsub : M ≤ Spec.induceFinset H U) (hJsub : J ≤ Spec.induceFinset H U)
    (hdisj : Spec.EdgeDisjoint M J) (hM : Spec.IsPerfectMatching M)
    {d u ℓ L_len h_cut s : ℕ} {C_part p_half p_quarter exclBound : ℝ}
    (hd_pos : 1 ≤ d) (hC_pos : 0 < C_part) (hdegH : ∀ v : V, H.degree v ≤ 2 * d)
    (h2u : 2 * u ≤ 40 * ℓ) (hu_hcut : u + 1 ≤ h_cut) (hgirth : Spec.girthGt H (4 * h_cut))
    (hp_q_pos : 0 < p_quarter)
    (hq_rec_le : ((4 * L_len + 1 : ℕ) : ℝ) ^ 2 * (2 * ((3 * d : ℕ) : ℝ) ^ (40 * ℓ)) *
        (C_part / (d : ℝ)) ^ h_cut ≤ p_half)
    (hp_rel : p_half ≤ p_quarter ^ 2)
    (hexcl : (2 * s * (4 * L_len + 1) ^ 2 * (3 * d) ^ (2 * u) * (4 * d + 2) : ℝ) ≤ exclBound)
    (μ : {F : SimpleGraph U // F ≤ J ∧ Spec.IsPerfectMatching F} → ℝ)
    (hμ_nn : ∀ F, 0 ≤ μ F) (hμ_sum : ∑ F, μ F = 1)
    (h61_cond : ∀ (F₀ : SimpleGraph U) [DecidableRel F₀.Adj],
      F₀ ≤ J →
      (∀ x : U, F₀.degree x ≤ 1) →
      (∃ F : {F : SimpleGraph U // F ≤ J ∧ Spec.IsPerfectMatching F}, F₀ ≤ F.1) →
      (∀ (x : V) (l : ℕ), 1 ≤ l → l ≤ u →
        (((Finset.univ.filter (fun z : U => F₀.degree z = 1)).map
            ⟨Subtype.val, Subtype.val_injective⟩) ∩
          Spec.ballFinset H x l).card ≤ 10 * (2 * l + 1)) →
      ∀ (a b : U), J.Adj a b → F₀.degree a = 0 → F₀.degree b = 0 →
        (∑ F ∈ Finset.univ.filter (fun F => F₀ ≤ F.1 ∧ F.1.Adj a b), μ F) ≤
          (C_part / (d : ℝ)) *
            (∑ F ∈ Finset.univ.filter (fun F => F₀ ≤ F.1), μ F))
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (ω : ι → V → ℝ) (W1 Winf : ι → ℝ)
    (hω_nn : ∀ i v, 0 ≤ ω i v)
    (hW1 : ∀ i, ∑ v : V, ω i v ≤ W1 i)
    (hWinf_nn : ∀ i, 0 ≤ Winf i)
    (hWinf : ∀ i v, ω i v ≤ Winf i)
    (hunion : (Fintype.card ι : ℝ) * (((2 * d + 1 : ℕ) : ℝ) * p_quarter) ^ s < 1) :
    ∃ F : {F : SimpleGraph U // F ≤ J ∧ Spec.IsPerfectMatching F},
      ∀ i : ι,
        ∑ p ∈ Finset.univ.filter (fun p =>
          isBadPair hbip M F.1 hMsub (le_trans F.2.1 hJsub) hM F.2.2 L_len h_cut (40 * ℓ) p),
          pairWeight H M hM (ω i) p ≤
          exclBound * Winf i + p_quarter * W1 i := by
  let ΩM := {F : SimpleGraph U // F ≤ J ∧ Spec.IsPerfectMatching F}
  let P : FinProbSpace ΩM := ⟨μ, hμ_nn, hμ_sum⟩
  let BadF (F : ΩM) : Finset (LPair L U) :=
    Finset.univ.filter (fun p =>
      isBadPair hbip M F.1 hMsub (le_trans F.2.1 hJsub) hM F.2.2 L_len h_cut (40 * ℓ) p)
  let Fail (i : ι) : Finset ΩM :=
    Finset.univ.filter (fun F =>
      exclBound * Winf i + p_quarter * W1 i < ∑ p ∈ BadF F, pairWeight H M hM (ω i) p)
  have hFail_le : ∀ i : ι, P.prob (Fail i) ≤ (((2 * d + 1 : ℕ) : ℝ) * p_quarter) ^ s := by
    intro i
    have hW1_nn : 0 ≤ W1 i :=
      le_trans (Finset.sum_nonneg (fun v _ => hω_nn i v)) (hW1 i)
    rcases eq_or_lt_of_le hW1_nn with hW1_zero | hW1_pos
    · have hω0 : ∀ v, ω i v = 0 := fun v =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => hω_nn i w)).mp
          (le_antisymm (hW1_zero ▸ hW1 i) (Finset.sum_nonneg (fun w _ => hω_nn i w)))
          v (Finset.mem_univ v)
      have hemp : Fail i = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro F _
        have hsum0 : ∑ p ∈ BadF F, pairWeight H M hM (ω i) p = 0 :=
          Finset.sum_eq_zero (fun p _ => Finset.sum_eq_zero (fun v _ => hω0 v))
        rw [hsum0, not_lt]
        exact add_nonneg (mul_nonneg (le_trans (by positivity) hexcl) (hWinf_nn i))
          (mul_nonneg (le_of_lt hp_q_pos) hW1_nn)
      rw [hemp, P.prob_empty]
      positivity
    · let GoodTuple (F : ΩM) (a : Fin s → LPair L U) : Prop :=
        (∀ k : Fin s, a k ∈ BadF F) ∧
        (∀ k₁ k₂ : Fin s, k₁ ≠ k₂ →
          SetsFar H (2 * u)
            (recordVerts hbip M F.1 hMsub (le_trans F.2.1 hJsub) hM F.2.2 L_len h_cut (40 * ℓ) (a k₁))
            (recordVerts hbip M F.1 hMsub (le_trans F.2.1 hJsub) hM F.2.2 L_len h_cut (40 * ℓ) (a k₂)))
      let Z : ΩM → ℝ := fun F =>
        ∑ a : Fin s → LPair L U, if GoodTuple F a then ∏ k : Fin s, pairWeight H M hM (ω i) (a k) else 0
      have hZ_nn : ∀ F, 0 ≤ Z F := fun F =>
        Finset.sum_nonneg (fun a _ => by
          split_ifs
          · exact Finset.prod_nonneg (fun k _ => pairWeight_nonneg H M hM (hω_nn i) (a k))
          · exact le_rfl)
      have hEZ_le : P.expect Z ≤ (((2 * d + 1 : ℕ) : ℝ) * p_half * W1 i) ^ s := by
        have hswap : P.expect Z =
            ∑ a : Fin s → LPair L U,
              (∏ k : Fin s, pairWeight H M hM (ω i) (a k)) *
              (∑ F ∈ Finset.univ.filter (fun F : ΩM => GoodTuple F a), μ F) := by
          unfold FinProbSpace.expect P Z
          simp only
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl (fun F _ => ?_)
          split_ifs <;> ring
        rw [hswap]
        have htuple_prob : ∀ a : Fin s → LPair L U,
            (∑ F ∈ Finset.univ.filter (fun F : ΩM => GoodTuple F a), μ F) ≤ p_half ^ s := by
          intro a
          have hpr := prob_separated_records_le H hbip M J hMsub hJsub hdisj hM
            (L_len := L_len) hd_pos hC_pos hdegH h2u hu_hcut hgirth μ hμ_nn h61_cond
            (List.ofFn a) ⊥ [] bot_le (fun x => by simp)
            (fun x hx => by simp at hx) (fun _ h => by simp at h) List.Pairwise.nil
          have hsub : Finset.univ.filter (fun F : ΩM => GoodTuple F a) ⊆
              Finset.univ.filter (fun F : ΩM =>
                ⊥ ≤ F.1 ∧
                (∀ x ∈ List.ofFn a, isBadPair hbip M F.1 hMsub (le_trans F.2.1 hJsub) hM F.2.2 L_len h_cut (40 * ℓ) x) ∧
                (∀ x ∈ List.ofFn a, ∀ A ∈ ([] : List (Finset V)),
                  SetsFar H (2 * u) (recordVerts hbip M F.1 hMsub (le_trans F.2.1 hJsub) hM F.2.2 L_len h_cut (40 * ℓ) x) A) ∧
                ((List.ofFn a).Pairwise (fun x y =>
                  SetsFar H (2 * u)
                    (recordVerts hbip M F.1 hMsub (le_trans F.2.1 hJsub) hM F.2.2 L_len h_cut (40 * ℓ) x)
                    (recordVerts hbip M F.1 hMsub (le_trans F.2.1 hJsub) hM F.2.2 L_len h_cut (40 * ℓ) y)))) := by
            intro F hF
            rcases (Finset.mem_filter.mp hF).2 with ⟨hbad, hfar⟩
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, bot_le, ?_, by simp, ?_⟩
            · intro x hx
              rcases List.mem_ofFn.mp hx with ⟨k, rfl⟩
              exact (Finset.mem_filter.mp (hbad k)).2
            · rw [List.pairwise_iff_getElem]
              intro k₁ k₂ hk₁ hk₂ hlt
              simp only [List.length_ofFn] at hk₁ hk₂
              simp only [List.getElem_ofFn]
              exact hfar ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ (fun h => by
                have heq : k₁ = k₂ := congrArg Fin.val h; omega)
          have hsum_bot : ∑ F ∈ Finset.univ.filter (fun F : ΩM => (⊥ : SimpleGraph U) ≤ F.1), μ F = 1 := by
            have hall : Finset.univ.filter (fun F : ΩM => (⊥ : SimpleGraph U) ≤ F.1) = Finset.univ := by
              ext F; simp
            rw [hall, hμ_sum]
          have hlen : (List.ofFn a).length = s := List.length_ofFn
          dsimp only at hpr
          rw [hlen, hsum_bot, mul_one] at hpr
          calc
            ∑ F ∈ Finset.univ.filter (fun F : ΩM => GoodTuple F a), μ F
                ≤ (((4 * L_len + 1 : ℕ) : ℝ) ^ 2 * (2 * ((3 * d : ℕ) : ℝ) ^ (40 * ℓ)) *
                    (C_part / (d : ℝ)) ^ h_cut) ^ s :=
                  le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun F _ _ => hμ_nn F)) hpr
            _ ≤ p_half ^ s := pow_le_pow_left₀ (by positivity) hq_rec_le s
        have hsum_prod : ∑ a : Fin s → LPair L U, ∏ k : Fin s, pairWeight H M hM (ω i) (a k) =
            (∑ p : LPair L U, pairWeight H M hM (ω i) p) ^ s := by
          rw [← Fintype.prod_sum (fun (_ : Fin s) (p : LPair L U) => pairWeight H M hM (ω i) p)]
          simp
        have htot_le : ∑ p : LPair L U, pairWeight H M hM (ω i) p ≤
            ((2 * d + 1 : ℕ) : ℝ) * W1 i :=
          le_trans (sum_pairWeight_le H hbip M hMsub hM hdegH (hω_nn i))
            (mul_le_mul_of_nonneg_left (hW1 i) (by positivity))
        calc
          ∑ a : Fin s → LPair L U,
              (∏ k : Fin s, pairWeight H M hM (ω i) (a k)) *
              (∑ F ∈ Finset.univ.filter (fun F : ΩM => GoodTuple F a), μ F)
              ≤ ∑ a : Fin s → LPair L U,
                  (∏ k : Fin s, pairWeight H M hM (ω i) (a k)) * p_half ^ s :=
                Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (htuple_prob a)
                  (Finset.prod_nonneg (fun k _ => pairWeight_nonneg H M hM (hω_nn i) (a k))))
          _ = (∑ p : LPair L U, pairWeight H M hM (ω i) p) ^ s * p_half ^ s := by
                rw [← Finset.sum_mul, hsum_prod]
          _ ≤ (((2 * d + 1 : ℕ) : ℝ) * W1 i) ^ s * p_half ^ s :=
                mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (Finset.sum_nonneg (fun p _ => pairWeight_nonneg H M hM (hω_nn i) p))
                    htot_le s)
                  (pow_nonneg (le_trans (by positivity) hq_rec_le) s)
          _ = (((2 * d + 1 : ℕ) : ℝ) * p_half * W1 i) ^ s := by
                rw [← mul_pow]; congr 1; ring
      have hZ_ge : ∀ F ∈ Fail i, (p_quarter * W1 i) ^ s ≤ Z F := by
        intro F hF
        have hgt : exclBound * Winf i + p_quarter * W1 i <
            ∑ p ∈ BadF F, pairWeight H M hM (ω i) p := (Finset.mem_filter.mp hF).2
        let RecF (p : LPair L U) : Finset V :=
          recordVerts hbip M F.1 hMsub (le_trans F.2.1 hJsub) hM F.2.2 L_len h_cut (40 * ℓ) p
        have hexcl_one : ∀ p : LPair L U,
            ((BadF F).filter (fun q => ¬ SetsFar H (2 * u) (RecF q) (RecF p))).card ≤
              2 * (4 * L_len + 1) ^ 2 * (3 * d) ^ (2 * u) := by
          intro p
          let σ := nextPerm hbip hMsub (le_trans F.2.1 hJsub) hM F.2.2
          have hrec_card : (RecF p).card ≤ 2 * (4 * L_len + 1) := by
            have hj_le : recLen hbip M F.1 hMsub (le_trans F.2.1 hJsub) hM F.2.2 L_len h_cut (40 * ℓ) p ≤
                4 * L_len := by
              unfold recLen
              split_ifs with hbad
              · exact (Nat.find_spec hbad).1
              · exact Nat.zero_le _
            unfold RecF recordVerts
            calc
              ((Finset.range (recLen hbip M F.1 hMsub (le_trans F.2.1 hJsub) hM F.2.2 L_len h_cut (40 * ℓ) p + 1)).biUnion
                  (fun t => pairVerts M hM (σ^[t] p))).card
                  ≤ ∑ _t ∈ Finset.range (recLen hbip M F.1 hMsub (le_trans F.2.1 hJsub) hM F.2.2 L_len h_cut (40 * ℓ) p + 1),
                      2 := le_trans Finset.card_biUnion_le
                        (Finset.sum_le_sum (fun _ _ => Finset.card_le_two))
              _ = (recLen hbip M F.1 hMsub (le_trans F.2.1 hJsub) hM F.2.2 L_len h_cut (40 * ℓ) p + 1) * 2 := by simp
              _ ≤ 2 * (4 * L_len + 1) := by omega
          let NearV : Finset V := (RecF p).biUnion (fun x => Spec.ballFinset H x (2 * u))
          have hNearV_card : NearV.card ≤ 2 * (4 * L_len + 1) * (3 * d) ^ (2 * u) := by
            calc
              NearV.card ≤ ∑ x ∈ RecF p, (Spec.ballFinset H x (2 * u)).card := Finset.card_biUnion_le
              _ ≤ ∑ _x ∈ RecF p, (3 * d) ^ (2 * u) := Finset.sum_le_sum (fun x _ =>
                    le_trans (card_ballFinset_le H hdegH x (2 * u))
                      (Nat.pow_le_pow_left (by omega) _))
              _ = (RecF p).card * (3 * d) ^ (2 * u) := by simp
              _ ≤ 2 * (4 * L_len + 1) * (3 * d) ^ (2 * u) := Nat.mul_le_mul_right _ hrec_card
          let Cand : Finset (LPair L U) :=
            (NearV.attach.filter (fun y => y.1 ∈ U)).biUnion (fun y =>
              (Finset.range (4 * L_len + 1)).image (fun t =>
                if hy : y.1 ∈ U then (σ.symm)^[t] (pairOf hbip hMsub hM ⟨y.1, hy⟩) else p))
          have hsub_cand : (BadF F).filter (fun q => ¬ SetsFar H (2 * u) (RecF q) (RecF p)) ⊆ Cand := by
            intro q hq
            rcases Finset.mem_filter.mp hq with ⟨hqBad, hnotfar⟩
            unfold SetsFar at hnotfar
            push Not at hnotfar
            rcases hnotfar with ⟨y, hyq, x, hxp, hcl⟩
            have hyNear : y ∈ NearV :=
              Finset.mem_biUnion.mpr ⟨x, hxp, l62_mem_ballFinset_iff.mpr (vertsClose_symm hcl)⟩
            unfold RecF recordVerts at hyq
            rcases Finset.mem_biUnion.mp hyq with ⟨t, ht, hy_pair⟩
            have hj_le : recLen hbip M F.1 hMsub (le_trans F.2.1 hJsub) hM F.2.2 L_len h_cut (40 * ℓ) q ≤
                4 * L_len := by
              have hbad := (Finset.mem_filter.mp hqBad).2
              simp only [recLen, hbad, ↓reduceDIte]
              exact (Nat.find_spec hbad).1
            have ht_le : t < 4 * L_len + 1 := by
              have := Finset.mem_range.mp ht; omega
            have hyU : y ∈ U := by
              unfold pairVerts at hy_pair
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy_pair
              rcases hy_pair with rfl | rfl <;> exact Subtype.coe_prop _
            have hp_eq : pairOf hbip hMsub hM ⟨y, hyU⟩ = σ^[t] q :=
              pairOf_eq_of_mem_pairVerts hbip hMsub hM (x := ⟨y, hyU⟩) hy_pair
            have hq_inv : (σ.symm)^[t] (pairOf hbip hMsub hM ⟨y, hyU⟩) = q := by
              rw [hp_eq]
              have hinv_iter : ∀ n (z : LPair L U), (σ.symm)^[n] (σ^[n] z) = z := by
                intro n
                induction n with
                | zero => intro z; rfl
                | succ n ihn =>
                  intro z
                  rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
                    σ.symm_apply_apply, ihn]
              exact hinv_iter t q
            refine Finset.mem_biUnion.mpr ⟨⟨y, hyNear⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hyU⟩, ?_⟩
            exact Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht_le, by simp [hyU, hq_inv]⟩
          calc
            ((BadF F).filter (fun q => ¬ SetsFar H (2 * u) (RecF q) (RecF p))).card
                ≤ Cand.card := Finset.card_le_card hsub_cand
            _ ≤ ∑ _y ∈ NearV.attach.filter (fun y => y.1 ∈ U), (4 * L_len + 1) :=
                  le_trans Finset.card_biUnion_le
                    (Finset.sum_le_sum (fun _ _ => le_trans Finset.card_image_le (by simp)))
            _ = (NearV.attach.filter (fun y => y.1 ∈ U)).card * (4 * L_len + 1) := by simp
            _ ≤ NearV.card * (4 * L_len + 1) := by
                  refine Nat.mul_le_mul_right _ ?_
                  exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)
            _ ≤ 2 * (4 * L_len + 1) * (3 * d) ^ (2 * u) * (4 * L_len + 1) :=
                  Nat.mul_le_mul_right _ hNearV_card
            _ = 2 * (4 * L_len + 1) ^ 2 * (3 * d) ^ (2 * u) := by ring
        have hstep_wt : ∀ p : LPair L U,
            ∑ q ∈ (BadF F).filter (fun q => ¬ SetsFar H (2 * u) (RecF q) (RecF p)),
              pairWeight H M hM (ω i) q ≤
            (2 * (4 * L_len + 1) ^ 2 * (3 * d) ^ (2 * u) * (4 * d + 2) : ℝ) * Winf i := by
          intro p
          calc
            ∑ q ∈ (BadF F).filter (fun q => ¬ SetsFar H (2 * u) (RecF q) (RecF p)),
                pairWeight H M hM (ω i) q
                ≤ ∑ _q ∈ (BadF F).filter (fun q => ¬ SetsFar H (2 * u) (RecF q) (RecF p)),
                    ((2 * (2 * d) + 2 : ℕ) : ℝ) * Winf i :=
                  Finset.sum_le_sum (fun q _ => pairWeight_le H M hM hdegH (hWinf_nn i) (hWinf i) q)
            _ = (((BadF F).filter (fun q => ¬ SetsFar H (2 * u) (RecF q) (RecF p))).card : ℝ) *
                  (((4 * d + 2 : ℕ) : ℝ) * Winf i) := by
                  simp [show 2 * (2 * d) + 2 = 4 * d + 2 by ring]
            _ ≤ ((2 * (4 * L_len + 1) ^ 2 * (3 * d) ^ (2 * u) : ℕ) : ℝ) *
                  (((4 * d + 2 : ℕ) : ℝ) * Winf i) := by
                  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) (hWinf_nn i))
                  exact_mod_cast hexcl_one p
            _ = (2 * (4 * L_len + 1) ^ 2 * (3 * d) ^ (2 * u) * (4 * d + 2) : ℝ) * Winf i := by
                  push_cast; ring
        have htot_ge :
            (s : ℝ) * ((2 * (4 * L_len + 1) ^ 2 * (3 * d) ^ (2 * u) * (4 * d + 2) : ℝ) * Winf i) +
              p_quarter * W1 i ≤ ∑ q ∈ BadF F, pairWeight H M hM (ω i) q := by
          have h1 : (s : ℝ) * ((2 * (4 * L_len + 1) ^ 2 * (3 * d) ^ (2 * u) * (4 * d + 2) : ℝ) * Winf i) =
              (2 * s * (4 * L_len + 1) ^ 2 * (3 * d) ^ (2 * u) * (4 * d + 2) : ℝ) * Winf i := by ring
          have h2 : (2 * s * (4 * L_len + 1) ^ 2 * (3 * d) ^ (2 * u) * (4 * d + 2) : ℝ) * Winf i ≤
              exclBound * Winf i := mul_le_mul_of_nonneg_right hexcl (hWinf_nn i)
          linarith
        exact sum_separated_tuples_ge (BadF F) (pairWeight H M hM (ω i))
          (fun p q => SetsFar H (2 * u) (RecF p) (RecF q))
          (pairWeight_nonneg H M hM (hω_nn i))
          (fun _ _ h => setsFar_symm h)
          (mul_nonneg (by positivity) (hWinf_nn i))
          (mul_nonneg (le_of_lt hp_q_pos) (le_of_lt hW1_pos))
          hstep_wt htot_ge
      have hthresh_pos : 0 < (p_quarter * W1 i) ^ s := pow_pos (mul_pos hp_q_pos hW1_pos) s
      have hmark := P.markov_ineq hZ_nn hthresh_pos
      have hsub : Fail i ⊆ Finset.univ.filter (fun F => (p_quarter * W1 i) ^ s ≤ Z F) := by
        intro F hF
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZ_ge F hF⟩
      have hp_half_nn : 0 ≤ p_half := le_trans (by positivity) hq_rec_le
      have hdiv_le : (((2 * d + 1 : ℕ) : ℝ) * p_half * W1 i) ^ s / (p_quarter * W1 i) ^ s ≤
          (((2 * d + 1 : ℕ) : ℝ) * p_quarter) ^ s := by
        rw [← div_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ s
        rw [div_le_iff₀ (mul_pos hp_q_pos hW1_pos)]
        have h1 : p_half * W1 i ≤ p_quarter ^ 2 * W1 i :=
          mul_le_mul_of_nonneg_right hp_rel (le_of_lt hW1_pos)
        have h2 : ((2 * d + 1 : ℕ) : ℝ) * (p_half * W1 i) ≤
            ((2 * d + 1 : ℕ) : ℝ) * (p_quarter ^ 2 * W1 i) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        linarith [show ((2 * d + 1 : ℕ) : ℝ) * p_half * W1 i =
          ((2 * d + 1 : ℕ) : ℝ) * (p_half * W1 i) by ring,
          show ((2 * d + 1 : ℕ) : ℝ) * p_quarter * (p_quarter * W1 i) =
          ((2 * d + 1 : ℕ) : ℝ) * (p_quarter ^ 2 * W1 i) by ring]
      calc
        P.prob (Fail i) ≤ P.prob (Finset.univ.filter (fun F => (p_quarter * W1 i) ^ s ≤ Z F)) :=
          P.prob_mono hsub
        _ ≤ P.expect Z / (p_quarter * W1 i) ^ s := hmark
        _ ≤ (((2 * d + 1 : ℕ) : ℝ) * p_half * W1 i) ^ s / (p_quarter * W1 i) ^ s :=
          div_le_div_of_nonneg_right hEZ_le (le_of_lt hthresh_pos)
        _ ≤ (((2 * d + 1 : ℕ) : ℝ) * p_quarter) ^ s := hdiv_le
  have hunion_prob : P.prob (Finset.univ.biUnion Fail) < 1 := by
    calc
      P.prob (Finset.univ.biUnion Fail)
          ≤ ∑ i : ι, P.prob (Fail i) := P.prob_biUnion_le Finset.univ Fail
      _ ≤ ∑ _i : ι, (((2 * d + 1 : ℕ) : ℝ) * p_quarter) ^ s := Finset.sum_le_sum (fun i _ => hFail_le i)
      _ = (Fintype.card ι : ℝ) * (((2 * d + 1 : ℕ) : ℝ) * p_quarter) ^ s := by simp
      _ < 1 := hunion
  have hcomp_pos : 0 < P.prob (Finset.univ \ Finset.univ.biUnion Fail) := by
    rw [P.prob_compl]
    linarith
  obtain ⟨F, hF_mem, _⟩ := P.exists_pos_of_prob_pos hcomp_pos
  refine ⟨F, fun i => ?_⟩
  have hnot_fail : F ∉ Fail i := by
    intro hFi
    exact (Finset.mem_sdiff.mp hF_mem).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hFi⟩)
  simp only [Fail, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot_fail
  exact hnot_fail

end Conjectures.Erdos.P585
