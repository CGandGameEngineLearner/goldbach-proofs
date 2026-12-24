import Mathlib

namespace Conjectures.Erdos.P585

open Finset

/-!
# Section 3 Extremal Graph Regularization Primitives

This file formalizes five core extremal graph regularization primitives used in Section 3
of Wang and Yu (Erdos Problem 585):
1. `exists_bipartite_half_edges`: Max-Cut bipartite subgraph with at least half the edges.
2. `exists_subgraph_min_degree`: Minimum-degree cleaning lemma preserving average degree.
3. `dyadic_bucket_pigeonhole`: Dyadic degree bucketing with average weight preservation.
4. `surviving_label_avg_deg`: Section 3 surviving-label average-degree monotonicity bound.
5. `kovari_sos_turan_k44`: Kovari-Sos-Turan theorem for K_{4,4}-free graphs.
-/

section MaxCut

/-- The bipartite subgraph of `G` retaining only edges with one endpoint in `A` and the other
outside `A`. -/
def cutSubgraph {V : Type*} (G : SimpleGraph V) (A : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ((u ∈ A ∧ v ∉ A) ∨ (u ∉ A ∧ v ∈ A))
  symm := ⟨fun _ _ h => ⟨(G.adj_comm _ _).mp h.1,
    h.2.elim (fun h1 => Or.inr ⟨h1.2, h1.1⟩) (fun h1 => Or.inl ⟨h1.2, h1.1⟩)⟩⟩
  loopless := ⟨fun _ h => G.ne_of_adj h.1 rfl⟩

instance cutSubgraph_decidableRel {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) : DecidableRel (cutSubgraph G A).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u v ∧ ((u ∈ A ∧ v ∉ A) ∨ (u ∉ A ∧ v ∈ A))))

lemma cutSubgraph_le {V : Type*} (G : SimpleGraph V) (A : Finset V) :
    cutSubgraph G A ≤ G :=
  fun _ _ h => h.1

lemma cutSubgraph_bipartite {V : Type*} (G : SimpleGraph V) (A : Finset V) {u v : V}
    (h : (cutSubgraph G A).Adj u v) : (u ∈ A ∧ v ∉ A) ∨ (u ∉ A ∧ v ∈ A) :=
  h.2

private lemma card_edgeFinset_filter_mem_eq_degree {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) :
    (H.edgeFinset.filter (fun e => v ∈ e)).card = H.degree v := by
  rw [← SimpleGraph.card_incidenceFinset_eq_degree]
  congr 1
  ext e
  simp [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet, SimpleGraph.mem_edgeFinset,
    and_comm]

private lemma flipVertex_mem_self {V : Type*} [DecidableEq V] (A : Finset V) (v : V) :
    v ∈ (if v ∈ A then A.erase v else insert v A) ↔ v ∉ A := by
  by_cases hv : v ∈ A <;> simp [hv]

private lemma flipVertex_mem_of_ne {V : Type*} [DecidableEq V] (A : Finset V) {u v : V}
    (huv : u ≠ v) :
    u ∈ (if v ∈ A then A.erase v else insert v A) ↔ u ∈ A := by
  by_cases hv : v ∈ A <;> simp [hv, huv]

private lemma cutSubgraph_adj {V : Type*} (G : SimpleGraph V) (A : Finset V) (x y : V) :
    (cutSubgraph G A).Adj x y ↔ G.Adj x y ∧ ((x ∈ A ∧ y ∉ A) ∨ (x ∉ A ∧ y ∈ A)) :=
  Iff.rfl

private lemma cutSubgraph_filter_not_mem_flip {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (v : V) :
    (cutSubgraph G (if v ∈ A then A.erase v else insert v A)).edgeFinset.filter (fun e => v ∉ e) =
      (cutSubgraph G A).edgeFinset.filter (fun e => v ∉ e) := by
  ext e
  refine Sym2.ind (fun x y => ?_) e
  simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
    cutSubgraph_adj, Sym2.mem_iff, not_or]
  constructor
  · rintro ⟨⟨hadj, hcut⟩, hvx, hvy⟩
    refine ⟨⟨hadj, ?_⟩, hvx, hvy⟩
    have hx := flipVertex_mem_of_ne A (Ne.symm hvx)
    have hy := flipVertex_mem_of_ne A (Ne.symm hvy)
    tauto
  · rintro ⟨⟨hadj, hcut⟩, hvx, hvy⟩
    refine ⟨⟨hadj, ?_⟩, hvx, hvy⟩
    have hx := flipVertex_mem_of_ne A (Ne.symm hvx)
    have hy := flipVertex_mem_of_ne A (Ne.symm hvy)
    tauto

private lemma cutSubgraph_filter_mem_disjoint_flip {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (v : V) :
    Disjoint
      ((cutSubgraph G A).edgeFinset.filter (fun e => v ∈ e))
      ((cutSubgraph G (if v ∈ A then A.erase v else insert v A)).edgeFinset.filter
        (fun e => v ∈ e)) := by
  rw [Finset.disjoint_left]
  intro e
  refine Sym2.ind (fun x y => ?_) e
  simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
    cutSubgraph_adj, Sym2.mem_iff]
  rintro ⟨⟨hadj, hcut⟩, hmem⟩ ⟨⟨_, hcut'⟩, _⟩
  have hxy : x ≠ y := G.ne_of_adj hadj
  rcases hmem with rfl | rfl
  · have hx := flipVertex_mem_self A v
    have hy := flipVertex_mem_of_ne A (Ne.symm hxy)
    tauto
  · have hx := flipVertex_mem_of_ne A hxy
    have hy := flipVertex_mem_self A v
    tauto

private lemma cutSubgraph_filter_mem_union_flip {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (v : V) :
    ((cutSubgraph G A).edgeFinset.filter (fun e => v ∈ e)) ∪
      ((cutSubgraph G (if v ∈ A then A.erase v else insert v A)).edgeFinset.filter
        (fun e => v ∈ e)) =
      G.edgeFinset.filter (fun e => v ∈ e) := by
  ext e
  refine Sym2.ind (fun x y => ?_) e
  simp only [Finset.mem_union, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
    SimpleGraph.mem_edgeSet, cutSubgraph_adj, Sym2.mem_iff]
  constructor
  · rintro (⟨⟨hadj, _⟩, hmem⟩ | ⟨⟨hadj, _⟩, hmem⟩) <;> exact ⟨hadj, hmem⟩
  · rintro ⟨hadj, hmem⟩
    have hxy : x ≠ y := G.ne_of_adj hadj
    rcases hmem with rfl | rfl
    · have hx := flipVertex_mem_self A v
      have hy := flipVertex_mem_of_ne A (Ne.symm hxy)
      tauto
    · have hx := flipVertex_mem_of_ne A hxy
      have hy := flipVertex_mem_self A v
      tauto

/-- Every finite simple graph has a bipartition `(A, Aᶜ)` whose cut subgraph retains at least
half of the edges. -/
theorem exists_bipartite_half_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ A : Finset V, G.edgeFinset.card ≤ 2 * (cutSubgraph G A).edgeFinset.card := by
  obtain ⟨A, -, hAmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Finset V))
      (fun B => (cutSubgraph G B).edgeFinset.card) Finset.univ_nonempty
  refine ⟨A, ?_⟩
  have hdeg : ∀ v : V, G.degree v ≤ 2 * (cutSubgraph G A).degree v := by
    intro v
    set A' : Finset V := if v ∈ A then A.erase v else insert v A
    have hmax : (cutSubgraph G A').edgeFinset.card ≤ (cutSubgraph G A).edgeFinset.card :=
      hAmax A' (Finset.mem_univ A')
    have hsplitA :=
      Finset.card_filter_add_card_filter_not (s := (cutSubgraph G A).edgeFinset) (p := fun e => v ∈ e)
    have hsplitA' :=
      Finset.card_filter_add_card_filter_not (s := (cutSubgraph G A').edgeFinset) (p := fun e => v ∈ e)
    have hnot :
        ((cutSubgraph G A').edgeFinset.filter (fun e => v ∉ e)).card =
          ((cutSubgraph G A).edgeFinset.filter (fun e => v ∉ e)).card := by
      rw [cutSubgraph_filter_not_mem_flip G A v]
    have hle_deg : (cutSubgraph G A').degree v ≤ (cutSubgraph G A).degree v := by
      rw [← card_edgeFinset_filter_mem_eq_degree (cutSubgraph G A') v,
        ← card_edgeFinset_filter_mem_eq_degree (cutSubgraph G A) v]
      omega
    have hsum_deg :
        (cutSubgraph G A).degree v + (cutSubgraph G A').degree v = G.degree v := by
      rw [← card_edgeFinset_filter_mem_eq_degree (cutSubgraph G A) v,
        ← card_edgeFinset_filter_mem_eq_degree (cutSubgraph G A') v,
        ← card_edgeFinset_filter_mem_eq_degree G v,
        ← Finset.card_union_of_disjoint (cutSubgraph_filter_mem_disjoint_flip G A v),
        cutSubgraph_filter_mem_union_flip G A v]
    omega
  have hsum : ∑ v : V, G.degree v ≤ ∑ v : V, 2 * (cutSubgraph G A).degree v :=
    Finset.sum_le_sum (fun v _ => hdeg v)
  rw [← Finset.mul_sum, SimpleGraph.sum_degrees_eq_twice_card_edges,
    SimpleGraph.sum_degrees_eq_twice_card_edges] at hsum
  omega

end MaxCut

section MinDegreeCleaning

private def edgeInSet {V : Type*} [DecidableEq V] (S : Finset V) : Sym2 V → Bool :=
  Sym2.lift ⟨fun u v => decide (u ∈ S ∧ v ∈ S), fun u v => by simp [and_comm]⟩

/-- The finset of edges of `G` with both endpoints in `S`. -/
def inducedEdgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => edgeInSet S e = true)

private lemma mem_inducedEdgeFinset_mk {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (u v : V) :
    s(u, v) ∈ inducedEdgeFinset G S ↔ G.Adj u v ∧ u ∈ S ∧ v ∈ S := by
  simp [inducedEdgeFinset, edgeInSet, SimpleGraph.mem_edgeFinset]

private lemma inducedEdgeFinset_univ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    inducedEdgeFinset G Finset.univ = G.edgeFinset := by
  ext e
  refine Sym2.ind (fun u v => ?_) e
  simp [mem_inducedEdgeFinset_mk, SimpleGraph.mem_edgeFinset]

private lemma card_induce_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (G.induce (S : Set V)).edgeFinset.card = (inducedEdgeFinset G S).card := by
  refine Finset.card_bij (fun e _ => e.map Subtype.val) ?_ ?_ ?_
  · intro e he
    refine Sym2.ind (fun u v => ?_) e he
    intro huv
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      SimpleGraph.induce_adj] at huv
    change s(u.1, v.1) ∈ inducedEdgeFinset G S
    rw [mem_inducedEdgeFinset_mk]
    exact ⟨huv, u.2, v.2⟩
  · intro e₁ _ e₂ _ h
    exact Sym2.map.injective Subtype.val_injective h
  · intro e he
    refine Sym2.ind (fun u v => ?_) e he
    intro huv
    rw [mem_inducedEdgeFinset_mk] at huv
    refine ⟨s(⟨u, huv.2.1⟩, ⟨v, huv.2.2⟩), ?_, rfl⟩
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj]
    exact huv.1

private lemma card_inducedEdgeFinset_eq_zero_of_card_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (hS : S.card ≤ 1) :
    (inducedEdgeFinset G S).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e
  refine Sym2.ind (fun u v => ?_) e
  rw [mem_inducedEdgeFinset_mk]
  rintro ⟨hadj, hu, hv⟩
  exact G.ne_of_adj hadj (Finset.card_le_one.mp hS u hu v hv)

private lemma card_inducedEdgeFinset_erase {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {v : V} (hv : v ∈ S) :
    (inducedEdgeFinset G S).card =
      (inducedEdgeFinset G (S.erase v)).card + ((G.neighborFinset v) ∩ S).card := by
  have hsplit :=
    Finset.card_filter_add_card_filter_not (s := inducedEdgeFinset G S) (p := fun e => v ∈ e)
  have hnot :
      (inducedEdgeFinset G S).filter (fun e => v ∉ e) = inducedEdgeFinset G (S.erase v) := by
    ext e
    refine Sym2.ind (fun x y => ?_) e
    simp only [Finset.mem_filter, mem_inducedEdgeFinset_mk, Sym2.mem_iff, not_or,
      Finset.mem_erase]
    constructor
    · rintro ⟨⟨hadj, hx, hy⟩, hvx, hvy⟩
      exact ⟨hadj, ⟨Ne.symm hvx, hx⟩, ⟨Ne.symm hvy, hy⟩⟩
    · rintro ⟨hadj, ⟨hxv, hx⟩, ⟨hyv, hy⟩⟩
      exact ⟨⟨hadj, hx, hy⟩, Ne.symm hxv, Ne.symm hyv⟩
  have hinc :
      ((inducedEdgeFinset G S).filter (fun e => v ∈ e)).card =
        ((G.neighborFinset v) ∩ S).card := by
    symm
    refine Finset.card_bij (fun u _ => s(v, u)) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hu
      simp only [Finset.mem_filter, mem_inducedEdgeFinset_mk, Sym2.mem_iff]
      exact ⟨⟨hu.1, hv, hu.2⟩, Or.inl trivial⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hu₁ hu₂
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact absurd h.symm (G.ne_of_adj hu₁.1)
    · intro e he
      refine Sym2.ind (fun x y => ?_) e he
      intro hxy
      simp only [Finset.mem_filter, mem_inducedEdgeFinset_mk, Sym2.mem_iff] at hxy
      rcases hxy with ⟨⟨hadj, hx, hy⟩, rfl | rfl⟩
      · refine ⟨y, ?_, rfl⟩
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
        exact ⟨hadj, hy⟩
      · refine ⟨x, ?_, Sym2.eq_swap⟩
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
        exact ⟨(G.adj_comm _ _).mp hadj, hx⟩
  rw [hnot, hinc] at hsplit
  omega

/-- Minimum-degree cleaning lemma: any finite graph with positive edge count and average degree
at least `d` contains a nonempty induced subgraph of average degree at least `d` and minimum
degree strictly greater than `d / 2`. -/
theorem exists_subgraph_min_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℝ)
    (hE : 0 < G.edgeFinset.card)
    (havg : d * (Fintype.card V : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ)) :
    ∃ S : Finset V, S.Nonempty ∧
      (∀ v ∈ S, d / 2 < (((G.neighborFinset v) ∩ S).card : ℝ)) ∧
      d * (S.card : ℝ) ≤ 2 * ((G.induce (S : Set V)).edgeFinset.card : ℝ) := by
  have hVne : (Finset.univ : Finset V).Nonempty := by
    obtain ⟨e, he⟩ := Finset.card_pos.mp hE
    refine Sym2.ind (fun u _ => ?_) e he
    intro _
    exact ⟨u, Finset.mem_univ u⟩
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hVne
  let nonemptySubsets : Finset (Finset V) := Finset.univ.filter Finset.Nonempty
  have huniv_mem : (Finset.univ : Finset V) ∈ nonemptySubsets := by
    simp [nonemptySubsets, hVne]
  let density : Finset V → ℝ :=
    fun T => ((inducedEdgeFinset G T).card : ℝ) / (T.card : ℝ)
  obtain ⟨S₀, hS₀mem, hS₀max⟩ :=
    Finset.exists_max_image nonemptySubsets density ⟨Finset.univ, huniv_mem⟩
  let μ : ℝ := density S₀
  let maximizers : Finset (Finset V) := nonemptySubsets.filter (fun T => density T = μ)
  have hS₀max_mem : S₀ ∈ maximizers := by
    simp [maximizers, hS₀mem, μ]
  obtain ⟨S, hSmem, hSmin⟩ :=
    Finset.exists_min_image maximizers Finset.card ⟨S₀, hS₀max_mem⟩
  have hSne : S.Nonempty := (Finset.mem_filter.mp (Finset.mem_filter.mp hSmem).1).2
  have hSdens : density S = μ := (Finset.mem_filter.mp hSmem).2
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hSne
  have hμ_ge_univ : density Finset.univ ≤ μ := hS₀max Finset.univ huniv_mem
  have huniv_dens : density Finset.univ = (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) := by
    simp [density, inducedEdgeFinset_univ]
  have hd_le_μ : d / 2 ≤ μ := by
    have h1 : d / 2 ≤ (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hVpos]
      linarith
    linarith
  have hμ_pos : 0 < μ := by
    have hEpos : (0 : ℝ) < (G.edgeFinset.card : ℝ) := by exact_mod_cast hE
    have h1 : 0 < density Finset.univ := by
      rw [huniv_dens]
      exact div_pos hEpos hVpos
    linarith
  have hSavg : d * (S.card : ℝ) ≤ 2 * ((inducedEdgeFinset G S).card : ℝ) := by
    have h1 : d / 2 ≤ ((inducedEdgeFinset G S).card : ℝ) / (S.card : ℝ) := by
      rw [← hSdens] at hd_le_μ
      exact hd_le_μ
    rw [div_le_div_iff₀ (by norm_num) hSpos] at h1
    linarith
  refine ⟨S, hSne, ?_, ?_⟩
  · intro v hv
    have hScard_gt_one : 1 < S.card := by
      by_contra hle
      push Not at hle
      have hzero := card_inducedEdgeFinset_eq_zero_of_card_le_one G hle
      have hdens0 : density S = 0 := by simp [density, hzero]
      linarith
    have hErase_card : (S.erase v).card = S.card - 1 := Finset.card_erase_of_mem hv
    have hErase_ne : (S.erase v).Nonempty := by
      rw [← Finset.card_pos]
      omega
    have hErase_mem : S.erase v ∈ nonemptySubsets := by
      simp [nonemptySubsets, hErase_ne]
    have hErase_lt : density (S.erase v) < μ := by
      have hle : density (S.erase v) ≤ μ := hS₀max (S.erase v) hErase_mem
      refine lt_of_le_of_ne hle ?_
      intro heq
      have hmem_max : S.erase v ∈ maximizers := by
        simp [maximizers, hErase_mem, heq]
      have hcard_le : S.card ≤ (S.erase v).card := hSmin (S.erase v) hmem_max
      omega
    rw [← hSdens] at hErase_lt
    have hErase_pos : (0 : ℝ) < ((S.erase v).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hErase_ne
    have hErase_cast : ((S.erase v).card : ℝ) = (S.card : ℝ) - 1 := by
      rw [hErase_card, Nat.cast_sub (by omega), Nat.cast_one]
    have hEdge_cast :
        ((inducedEdgeFinset G S).card : ℝ) =
          ((inducedEdgeFinset G (S.erase v)).card : ℝ) + (((G.neighborFinset v) ∩ S).card : ℝ) := by
      exact_mod_cast card_inducedEdgeFinset_erase G hv
    change ((inducedEdgeFinset G (S.erase v)).card : ℝ) / ((S.erase v).card : ℝ) <
      ((inducedEdgeFinset G S).card : ℝ) / (S.card : ℝ) at hErase_lt
    rw [div_lt_div_iff₀ hErase_pos hSpos, hErase_cast] at hErase_lt
    nlinarith
  · rw [card_induce_edgeFinset]
    exact hSavg

end MinDegreeCleaning

section DyadicBucketing

/-- Dyadic degree bucketing pigeonhole lemma: partitioning positive vertex weights in `[A, B]`
into `p = ⌈log(B/A) / log q⌉ + 1` geometric buckets `[A * q^k, A * q^(k+1))` yields a bucket
with weight at least `(total weight) / p` and pairwise weight ratio at most `q`. -/
theorem dyadic_bucket_pigeonhole {V : Type*} [Fintype V]
    (deg : V → ℝ) (A B q : ℝ)
    (hA : 0 < A) (hAB : A ≤ B) (hq : 1 < q)
    (hdeg : ∀ v : V, A ≤ deg v ∧ deg v ≤ B) :
    let p : ℕ := Nat.ceil (Real.log (B / A) / Real.log q) + 1
    ∃ k < p, ∃ Vk : Finset V,
      (∀ v, v ∈ Vk ↔ A * q ^ k ≤ deg v ∧ deg v < A * q ^ (k + 1)) ∧
      (∑ v : V, deg v) / (p : ℝ) ≤ ∑ v ∈ Vk, deg v ∧
      (∀ u ∈ Vk, ∀ v ∈ Vk, deg u ≤ q * deg v) := by
  classical
  intro p
  have _ : 0 < B := lt_of_lt_of_le hA hAB
  set m : ℕ := Nat.ceil (Real.log (B / A) / Real.log q)
  have hp_eq : p = m + 1 := rfl
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    exact_mod_cast Nat.succ_pos m
  have hq_pos : 0 < q := by linarith
  have hlogq : 0 < Real.log q := Real.log_pos hq
  let bucket : ℕ → Finset V :=
    fun k => Finset.univ.filter (fun v => A * q ^ k ≤ deg v ∧ deg v < A * q ^ (k + 1))
  have hcover : ∀ v : V, ∃ k ∈ Finset.range p, v ∈ bucket k := by
    intro v
    have hdv_pos : 0 < deg v := lt_of_lt_of_le hA (hdeg v).1
    have hdiv_ge_one : 1 ≤ deg v / A := (one_le_div hA).mpr (hdeg v).1
    have hdiv_pos : 0 < deg v / A := div_pos hdv_pos hA
    have hlog_nonneg : 0 ≤ Real.log (deg v / A) := Real.log_nonneg hdiv_ge_one
    have hratio_nonneg : 0 ≤ Real.log (deg v / A) / Real.log q :=
      div_nonneg hlog_nonneg (le_of_lt hlogq)
    set k : ℕ := Nat.floor (Real.log (deg v / A) / Real.log q)
    have hk_le : (k : ℝ) ≤ Real.log (deg v / A) / Real.log q := Nat.floor_le hratio_nonneg
    have hk_lt : Real.log (deg v / A) / Real.log q < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlower : A * q ^ k ≤ deg v := by
      have h1 : (k : ℝ) * Real.log q ≤ Real.log (deg v / A) :=
        (le_div_iff₀ hlogq).mp hk_le
      have h2 : Real.exp ((k : ℝ) * Real.log q) ≤ Real.exp (Real.log (deg v / A)) :=
        Real.exp_le_exp.mpr h1
      rw [← Real.log_pow, Real.exp_log (pow_pos hq_pos k), Real.exp_log hdiv_pos] at h2
      exact (le_div_iff₀ hA).mp h2 |> fun h => by linarith
    have hupper : deg v < A * q ^ (k + 1) := by
      have h1 : Real.log (deg v / A) < ((k + 1 : ℕ) : ℝ) * Real.log q := by
        rw [Nat.cast_add, Nat.cast_one]
        exact (div_lt_iff₀ hlogq).mp hk_lt
      have h2 : Real.exp (Real.log (deg v / A)) < Real.exp (((k + 1 : ℕ) : ℝ) * Real.log q) :=
        Real.exp_lt_exp.mpr h1
      rw [← Real.log_pow, Real.exp_log (pow_pos hq_pos (k + 1)), Real.exp_log hdiv_pos] at h2
      exact (div_lt_iff₀ hA).mp h2 |> fun h => by linarith
    have hk_lt_p : k < p := by
      have hdiv_le : deg v / A ≤ B / A := div_le_div_of_nonneg_right (hdeg v).2 (le_of_lt hA)
      have hlog_le : Real.log (deg v / A) ≤ Real.log (B / A) := Real.log_le_log hdiv_pos hdiv_le
      have hratio_le : Real.log (deg v / A) / Real.log q ≤ Real.log (B / A) / Real.log q :=
        div_le_div_of_nonneg_right hlog_le (le_of_lt hlogq)
      have hratio_le_m : Real.log (deg v / A) / Real.log q ≤ (m : ℝ) :=
        le_trans hratio_le (Nat.le_ceil _)
      have hk_le_m : k ≤ m := Nat.floor_le_of_le hratio_le_m
      omega
    refine ⟨k, Finset.mem_range.mpr hk_lt_p, ?_⟩
    simp [bucket, hlower, hupper]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range p) : Set ℕ) bucket := by
    intro k₁ _ k₂ _ hne
    change Disjoint (bucket k₁) (bucket k₂)
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [bucket, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : q ^ (k₁ + 1) ≤ q ^ k₂ := pow_le_pow_right₀ (le_of_lt hq) hlt
      have hmul : A * q ^ (k₁ + 1) ≤ A * q ^ k₂ := mul_le_mul_of_nonneg_left hpow (le_of_lt hA)
      linarith
    · have hpow : q ^ (k₂ + 1) ≤ q ^ k₁ := pow_le_pow_right₀ (le_of_lt hq) hgt
      have hmul : A * q ^ (k₂ + 1) ≤ A * q ^ k₁ := mul_le_mul_of_nonneg_left hpow (le_of_lt hA)
      linarith
  have hunion : (Finset.range p).biUnion bucket = Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    exact hcover v
  have hsum_eq : ∑ v : V, deg v = ∑ k ∈ Finset.range p, ∑ v ∈ bucket k, deg v := by
    rw [← hunion, Finset.sum_biUnion hdisj]
  have hrange_ne : (Finset.range p).Nonempty := Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero m)
  obtain ⟨k, hk_mem, hk_max⟩ :=
    Finset.exists_max_image (Finset.range p) (fun j => ∑ v ∈ bucket j, deg v) hrange_ne
  refine ⟨k, Finset.mem_range.mp hk_mem, bucket k, ?_, ?_, ?_⟩
  · intro v
    simp [bucket]
  · have hsum_le : ∑ v : V, deg v ≤ (p : ℝ) * ∑ v ∈ bucket k, deg v := by
      rw [hsum_eq]
      calc
        ∑ j ∈ Finset.range p, ∑ v ∈ bucket j, deg v
            ≤ ∑ _j ∈ Finset.range p, ∑ v ∈ bucket k, deg v :=
          Finset.sum_le_sum (fun j hj => hk_max j hj)
        _ = (p : ℝ) * ∑ v ∈ bucket k, deg v := by
          simp
    exact (div_le_iff₀ hp_pos).mpr (by linarith)
  · intro u hu v hv
    simp only [bucket, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    have hmul : q * (A * q ^ k) ≤ q * deg v := mul_le_mul_of_nonneg_left hv.1 (le_of_lt hq_pos)
    have hpow : A * q ^ (k + 1) = q * (A * q ^ k) := by
      rw [pow_succ]
      ring
    linarith

end DyadicBucketing

section SurvivingLabels

/-- Monotonicity of the surviving-label average degree `2 h M / (N + M)` in `M`. -/
theorem surviving_label_avg_deg_mono (N M₁ M₂ h : ℕ) (hN : 0 < N) (hM : M₁ ≤ M₂) :
    (2 * (h : ℝ) * (M₁ : ℝ)) / ((N : ℝ) + (M₁ : ℝ)) ≤
      (2 * (h : ℝ) * (M₂ : ℝ)) / ((N : ℝ) + (M₂ : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hM₁_nonneg : (0 : ℝ) ≤ (M₁ : ℝ) := Nat.cast_nonneg M₁
  have hM₂_nonneg : (0 : ℝ) ≤ (M₂ : ℝ) := Nat.cast_nonneg M₂
  have hh_nonneg : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
  have hMle : (M₁ : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast hM
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg hh_nonneg (le_of_lt hNpos)]

/-- Section 3 p. 4 surviving-label average-degree lower bound: when `0 < N`, `N ≤ 2 * M'`, and
`0 < h`, the average degree `2 h M' / (N + M')` is at least `2 h / 3`. -/
theorem surviving_label_avg_deg (N M' h : ℕ) (hN : 0 < N) (hNM : N ≤ 2 * M') (hh : 0 < h) :
    (2 * (h : ℝ)) / 3 ≤ (2 * (h : ℝ) * (M' : ℝ)) / ((N : ℝ) + (M' : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hMnonneg : (0 : ℝ) ≤ (M' : ℝ) := Nat.cast_nonneg M'
  have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hNM_real : (N : ℝ) ≤ 2 * (M' : ℝ) := by exact_mod_cast hNM
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]
  nlinarith

end SurvivingLabels

section KovariSosTuranK44

/-- A simple graph `G` is `K_{4,4}`-free if no two 4-element vertex sets are completely joined
by edges (equivalently, no 4-element set has 4 or more common neighbors). -/
def IsK44Free {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ S : Finset V, S.card = 4 →
    ∀ T : Finset V, T.card = 4 → ¬ (∀ u ∈ S, ∀ v ∈ T, G.Adj u v)

/-- Double-counting 4-stars in a `K_{4,4}`-free graph: `∑_v C(deg(v), 4) ≤ 3 * C(n, 4)`. -/
theorem sum_choose_four_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : IsK44Free G) :
    ∑ v : V, (G.degree v).choose 4 ≤ 3 * (Fintype.card V).choose 4 := by
  let F4 : Finset (Finset V) := (Finset.univ : Finset V).powersetCard 4
  have hleft :
      ∑ v : V, ∑ S ∈ F4, (if ∀ u ∈ S, G.Adj v u then (1 : ℕ) else 0) =
        ∑ v : V, (G.degree v).choose 4 := by
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.sum_boole, Nat.cast_id]
    have hfilt : F4.filter (fun S => ∀ u ∈ S, G.Adj v u) = (G.neighborFinset v).powersetCard 4 := by
      ext S
      simp only [F4, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff,
        Finset.mem_univ, implies_true, SimpleGraph.mem_neighborFinset]
      tauto
    rw [hfilt, Finset.card_powersetCard, SimpleGraph.card_neighborFinset_eq_degree]
  have hright :
      ∑ S ∈ F4, ∑ v : V, (if ∀ u ∈ S, G.Adj v u then (1 : ℕ) else 0) ≤
        3 * (Fintype.card V).choose 4 := by
    have hle : ∀ S ∈ F4,
        ∑ v : V, (if ∀ u ∈ S, G.Adj v u then (1 : ℕ) else 0) ≤ 3 := by
      intro S hS
      rw [Finset.sum_boole, Nat.cast_id]
      have hScard : S.card = 4 := (Finset.mem_powersetCard.mp hS).2
      by_contra hgt
      push Not at hgt
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hgt
      refine hfree S hScard T hTcard ?_
      intro u hu v hv
      have hv_filt := hTsub hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv_filt
      exact (G.adj_comm _ _).mp (hv_filt u hu)
    calc
      ∑ S ∈ F4, ∑ v : V, (if ∀ u ∈ S, G.Adj v u then (1 : ℕ) else 0)
          ≤ ∑ _S ∈ F4, 3 := Finset.sum_le_sum hle
      _ = F4.card * 3 := by simp
      _ = 3 * (Fintype.card V).choose 4 := by
        rw [Finset.card_powersetCard, Finset.card_univ, mul_comm]
  rw [← hleft, Finset.sum_comm]
  exact hright

private lemma choose_four_mul_24 (k : ℕ) :
    24 * (k.choose 4 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) := by
  by_cases hk : k < 4
  · interval_cases k <;> norm_num [Nat.choose]
  · push Not at hk
    have hnat : 24 * k.choose 4 = k * (k - 1) * (k - 2) * (k - 3) := by
      have h1 := Nat.descFactorial_eq_factorial_mul_choose k 4
      have hfact : Nat.factorial 4 = 24 := by decide
      rw [hfact] at h1
      rw [← h1]
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
      ring
    have hcast : (24 : ℝ) * (k.choose 4 : ℝ) = ((k * (k - 1) * (k - 2) * (k - 3) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [hcast]
    push_cast [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 2 ≤ k),
      Nat.cast_sub (by omega : 3 ≤ k)]
    ring

private lemma max_sub_three_pow_four_le (k : ℕ) :
    (max ((k : ℝ) - 3) 0) ^ 4 ≤ 24 * (k.choose 4 : ℝ) := by
  by_cases hk : k ≤ 3
  · have hle : (k : ℝ) - 3 ≤ 0 := by
      have : (k : ℝ) ≤ 3 := by exact_mod_cast hk
      linarith
    rw [max_eq_right hle, zero_pow (by norm_num)]
    positivity
  · push Not at hk
    have hge : 0 ≤ (k : ℝ) - 3 := by
      have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    rw [max_eq_left hge, choose_four_mul_24]
    have h1 : (k : ℝ) - 3 ≤ (k : ℝ) - 2 := by linarith
    have h2 : (k : ℝ) - 3 ≤ (k : ℝ) - 1 := by linarith
    have h3 : (k : ℝ) - 3 ≤ (k : ℝ) := by linarith
    nlinarith [sq_nonneg ((k : ℝ) - 3), mul_nonneg hge hge]

private lemma choose_four_mul_24_le_pow_four (n : ℕ) :
    24 * (n.choose 4 : ℝ) ≤ (n : ℝ) ^ 4 := by
  by_cases hn : n ≤ 3
  · have hzero : n.choose 4 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hzero]
    simp only [Nat.cast_zero, mul_zero]
    positivity
  · push Not at hn
    rw [choose_four_mul_24]
    have h0 : 0 ≤ (n : ℝ) - 3 := by
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h1 : (n : ℝ) - 3 ≤ (n : ℝ) := by linarith
    have h2 : (n : ℝ) - 2 ≤ (n : ℝ) := by linarith
    have h3 : (n : ℝ) - 1 ≤ (n : ℝ) := by linarith
    nlinarith [sq_nonneg (n : ℝ), mul_nonneg h0 (by linarith : 0 ≤ (n : ℝ) - 2)]

private lemma sq_sum_le_card_mul_sum_sq_real {V : Type*} [Fintype V] (f : V → ℝ) :
    (∑ v : V, f v) ^ 2 ≤ (Fintype.card V : ℝ) * ∑ v : V, (f v) ^ 2 := by
  have hnonneg : 0 ≤ ∑ u : V, ∑ v : V, (f u - f v) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hexpand :
      ∑ u : V, ∑ v : V, (f u - f v) ^ 2 =
        2 * (Fintype.card V : ℝ) * ∑ u : V, (f u) ^ 2 - 2 * (∑ u : V, f u) ^ 2 := by
    have hstep : ∀ u : V,
        ∑ v : V, (f u - f v) ^ 2 =
          (Fintype.card V : ℝ) * (f u) ^ 2 - 2 * f u * (∑ v : V, f v) + ∑ v : V, (f v) ^ 2 := by
      intro u
      calc
        ∑ v : V, (f u - f v) ^ 2
            = ∑ v : V, ((f u) ^ 2 - 2 * f u * f v + (f v) ^ 2) := by
          refine Finset.sum_congr rfl (fun v _ => by ring)
        _ = (∑ _v : V, (f u) ^ 2) - (∑ v : V, 2 * f u * f v) + ∑ v : V, (f v) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (Fintype.card V : ℝ) * (f u) ^ 2 - 2 * f u * (∑ v : V, f v) + ∑ v : V, (f v) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  linarith

private lemma pow_four_sum_le_card_cube_mul_sum_pow_four {V : Type*} [Fintype V]
    (a : V → ℝ) :
    (∑ v : V, a v) ^ 4 ≤ (Fintype.card V : ℝ) ^ 3 * ∑ v : V, (a v) ^ 4 := by
  have h1 := sq_sum_le_card_mul_sum_sq_real a
  have h2 := sq_sum_le_card_mul_sum_sq_real (fun v => (a v) ^ 2)
  have hsq1 : ((∑ v : V, a v) ^ 2) ^ 2 ≤ ((Fintype.card V : ℝ) * ∑ v : V, (a v) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) h1 2
  have h4 : ∑ v : V, ((a v) ^ 2) ^ 2 = ∑ v : V, (a v) ^ 4 :=
    Finset.sum_congr rfl (fun v _ => by ring)
  rw [h4] at h2
  have hn2 : 0 ≤ (Fintype.card V : ℝ) ^ 2 := sq_nonneg _
  have hmul : (Fintype.card V : ℝ) ^ 2 * (∑ v : V, (a v) ^ 2) ^ 2 ≤
      (Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) * ∑ v : V, (a v) ^ 4) :=
    mul_le_mul_of_nonneg_left h2 hn2
  calc
    (∑ v : V, a v) ^ 4 = ((∑ v : V, a v) ^ 2) ^ 2 := by ring
    _ ≤ ((Fintype.card V : ℝ) * ∑ v : V, (a v) ^ 2) ^ 2 := hsq1
    _ = (Fintype.card V : ℝ) ^ 2 * (∑ v : V, (a v) ^ 2) ^ 2 := by ring
    _ ≤ (Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) * ∑ v : V, (a v) ^ 4) := hmul
    _ = (Fintype.card V : ℝ) ^ 3 * ∑ v : V, (a v) ^ 4 := by ring

/-- Polynomial form of Kovari-Sos-Turan for `K_{4,4}`-free graphs:
`(max (2|E| - 3n) 0)^4 ≤ 3 * n^7`. -/
theorem kovari_sos_turan_k44_poly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : IsK44Free G) :
    (max (2 * (G.edgeFinset.card : ℝ) - 3 * (Fintype.card V : ℝ)) 0) ^ 4 ≤
      3 * (Fintype.card V : ℝ) ^ 7 := by
  let a : V → ℝ := fun v => max ((G.degree v : ℝ) - 3) 0
  have ha_nonneg : ∀ v : V, 0 ≤ a v := fun v => le_max_right _ _
  have hsum_a_nonneg : 0 ≤ ∑ v : V, a v := Finset.sum_nonneg (fun v _ => ha_nonneg v)
  have hdeg_sum : (∑ v : V, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast SimpleGraph.sum_degrees_eq_twice_card_edges G
  have hM_le_sum :
      max (2 * (G.edgeFinset.card : ℝ) - 3 * (Fintype.card V : ℝ)) 0 ≤ ∑ v : V, a v := by
    refine max_le ?_ hsum_a_nonneg
    have hsub :
        2 * (G.edgeFinset.card : ℝ) - 3 * (Fintype.card V : ℝ) =
          ∑ v : V, ((G.degree v : ℝ) - 3) := by
      rw [Finset.sum_sub_distrib, hdeg_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    rw [hsub]
    exact Finset.sum_le_sum (fun v _ => le_max_left _ _)
  have hM_pow :
      (max (2 * (G.edgeFinset.card : ℝ) - 3 * (Fintype.card V : ℝ)) 0) ^ 4 ≤
        (∑ v : V, a v) ^ 4 :=
    pow_le_pow_left₀ (le_max_right _ _) hM_le_sum 4
  have hsum4 : ∑ v : V, (a v) ^ 4 ≤ 3 * (Fintype.card V : ℝ) ^ 4 := by
    have hstep1 : ∑ v : V, (a v) ^ 4 ≤ ∑ v : V, 24 * ((G.degree v).choose 4 : ℝ) :=
      Finset.sum_le_sum (fun v _ => max_sub_three_pow_four_le (G.degree v))
    have hstep2 :
        (∑ v : V, ((G.degree v).choose 4 : ℝ)) ≤ 3 * ((Fintype.card V).choose 4 : ℝ) := by
      exact_mod_cast sum_choose_four_le G hfree
    have hstep3 := choose_four_mul_24_le_pow_four (Fintype.card V)
    rw [← Finset.mul_sum] at hstep1
    linarith
  have hjensen := pow_four_sum_le_card_cube_mul_sum_pow_four a
  have hn3 : 0 ≤ (Fintype.card V : ℝ) ^ 3 := pow_nonneg (Nat.cast_nonneg _) 3
  calc
    (max (2 * (G.edgeFinset.card : ℝ) - 3 * (Fintype.card V : ℝ)) 0) ^ 4
        ≤ (∑ v : V, a v) ^ 4 := hM_pow
    _ ≤ (Fintype.card V : ℝ) ^ 3 * ∑ v : V, (a v) ^ 4 := hjensen
    _ ≤ (Fintype.card V : ℝ) ^ 3 * (3 * (Fintype.card V : ℝ) ^ 4) :=
      mul_le_mul_of_nonneg_left hsum4 hn3
    _ = 3 * (Fintype.card V : ℝ) ^ 7 := by ring

/-- Sharp Kovari-Sos-Turan bound for `K_{4,4}`-free graphs:
`2 * |E(G)| ≤ 3^(1/4) * n^(7/4) + 3 * n`. -/
theorem kovari_sos_turan_k44_sharp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : IsK44Free G) :
    2 * (G.edgeFinset.card : ℝ) ≤
      (3 : ℝ) ^ ((1 : ℝ) / 4) * (Fintype.card V : ℝ) ^ ((7 : ℝ) / 4) +
        3 * (Fintype.card V : ℝ) := by
  set M : ℝ := max (2 * (G.edgeFinset.card : ℝ) - 3 * (Fintype.card V : ℝ)) 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hpoly : M ^ 4 ≤ 3 * (Fintype.card V : ℝ) ^ 7 := kovari_sos_turan_k44_poly G hfree
  have hrpow :
      (M ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) ≤ (3 * (Fintype.card V : ℝ) ^ (7 : ℕ)) ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow (pow_nonneg hM_nonneg 4) hpoly (by norm_num)
  have hlhs : (M ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = M := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM_nonneg]
    norm_num
  have hrhs :
      (3 * (Fintype.card V : ℝ) ^ (7 : ℕ)) ^ ((1 : ℝ) / 4) =
        (3 : ℝ) ^ ((1 : ℝ) / 4) * (Fintype.card V : ℝ) ^ ((7 : ℝ) / 4) := by
    rw [Real.mul_rpow (by norm_num) (pow_nonneg (Nat.cast_nonneg _) 7),
      ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  rw [hlhs, hrhs] at hrpow
  have hleM : 2 * (G.edgeFinset.card : ℝ) - 3 * (Fintype.card V : ℝ) ≤ M := le_max_left _ _
  linarith

/-- Kovari-Sos-Turan theorem for `K_{4,4}`-free graphs:
`|E(G)| ≤ (3 / 2) * n^(7/4) + 2 * n`. -/
theorem kovari_sos_turan_k44 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : IsK44Free G) :
    (G.edgeFinset.card : ℝ) ≤
      (3 / 2 : ℝ) * (Fintype.card V : ℝ) ^ ((7 : ℝ) / 4) + 2 * (Fintype.card V : ℝ) := by
  have hsharp := kovari_sos_turan_k44_sharp G hfree
  have h3 : (3 : ℝ) ^ ((1 : ℝ) / 4) ≤ 3 := by
    calc
      (3 : ℝ) ^ ((1 : ℝ) / 4) ≤ (3 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 3 := Real.rpow_one 3
  have hn74 : 0 ≤ (Fintype.card V : ℝ) ^ ((7 : ℝ) / 4) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hn : 0 ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  nlinarith

end KovariSosTuranK44

end Conjectures.Erdos.P585
