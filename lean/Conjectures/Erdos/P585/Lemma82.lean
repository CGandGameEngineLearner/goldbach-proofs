import Mathlib
import Conjectures.Erdos.P585.K44
import Conjectures.Erdos.P585.Spec
import Conjectures.Erdos.P585.ProbFoundations
import Conjectures.Erdos.P585.HoffmanRounding
import Conjectures.Erdos.P585.SpectralProjections
import Conjectures.Erdos.P585.Sec678Engine
import Conjectures.Erdos.P585.Sec6PathCoverHelpers
import Conjectures.Erdos.P585.LoopErasedWalk
import Conjectures.Erdos.P585.Lemma82Walk
import Conjectures.Erdos.P585.Lemma82LLL

/-!
# Section 8 Lemma 8.2 (Alternating Connections Attaching W to U)

Completes the formalization of Lemma 8.2 from Section 8 of `2612.05410v1.pdf`:
1. Graph embedding (`embedGraph`), disjoint-support union (`embedGraph U P_base ⊔ embedGraph W F₁`),
   matching edge deletion (`delEdgeList`), and fresh-right leaf-component edge addition
   (`supEdgeList`) with exact degree accounting and acyclicity (`isAcyclic_supEdgeList`).
2. Full Figure 8.1 alternating bridge exchange and top-level theorem
   `lemma82_of_lemma81 : Spec.Prop_Lemma81 → Spec.Prop_Lemma82`.
-/

namespace Conjectures.Erdos.P585

open scoped BigOperators Classical

/-! ## Section 5: Graph Embedding, Exchange Primitives, and Lemma 8.2 Assembly -/

section ExchangePrimitives

/-- Embed a simple graph `G` on a `Finset S` into the ambient vertex type `V`
with zero edges outside `S`. -/
def embedGraph {V : Type} (S : Finset V) (G : SimpleGraph S) : SimpleGraph V where
  Adj u v := ∃ hu : u ∈ S, ∃ hv : v ∈ S, G.Adj ⟨u, hu⟩ ⟨v, hv⟩
  symm := ⟨fun _ _ ⟨hu, hv, hadj⟩ => ⟨hv, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, hadj⟩ => G.ne_of_adj hadj rfl⟩

lemma embedGraph_le {V : Type} {H : SimpleGraph V} {S : Finset V} {G : SimpleGraph S}
    (hle : G ≤ Spec.induceFinset H S) : embedGraph S G ≤ H := by
  rintro u v ⟨hu, hv, hadj⟩
  exact hle hadj

lemma embedGraph_adj_mem {V : Type} {S : Finset V} {G : SimpleGraph S} {u v : V}
    (h : (embedGraph S G).Adj u v) : u ∈ S ∧ v ∈ S :=
  ⟨h.1, h.2.1⟩

lemma embedGraph_degree_mem {V : Type} [Fintype V] [DecidableEq V]
    {S : Finset V} {G : SimpleGraph S} [DecidableRel G.Adj]
    [DecidableRel (embedGraph S G).Adj] {u : V} (hu : u ∈ S) :
    (embedGraph S G).degree u = G.degree ⟨u, hu⟩ := by
  rw [← (embedGraph S G).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun v hv =>
      ⟨v, ((SimpleGraph.mem_neighborFinset (embedGraph S G) u v).mp hv).2.1⟩)
    ?_ ?_ ?_
  · intro v hv
    have hadj := (SimpleGraph.mem_neighborFinset (embedGraph S G) u v).mp hv
    exact (SimpleGraph.mem_neighborFinset G ⟨u, hu⟩ _).mpr hadj.2.2
  · intro v₁ _ v₂ _ heq
    exact congrArg Subtype.val heq
  · intro w hw
    have hadj := (SimpleGraph.mem_neighborFinset G ⟨u, hu⟩ w).mp hw
    exact ⟨w.1, (SimpleGraph.mem_neighborFinset (embedGraph S G) u w.1).mpr ⟨hu, w.2, hadj⟩, rfl⟩

lemma embedGraph_degree_notMem {V : Type} [Fintype V] [DecidableEq V]
    {S : Finset V} {G : SimpleGraph S} [DecidableRel (embedGraph S G).Adj]
    {u : V} (hu : u ∉ S) :
    (embedGraph S G).degree u = 0 := by
  rw [← (embedGraph S G).card_neighborFinset_eq_degree, Finset.card_eq_zero]
  ext v
  simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
  intro hadj
  exact hu hadj.1

private def pullWalkEmbed {V : Type} {S : Finset V} {G : SimpleGraph S} :
    ∀ {u v : V}, (embedGraph S G).Walk u v → ∀ (hu : u ∈ S) (hv : v ∈ S),
      G.Walk ⟨u, hu⟩ ⟨v, hv⟩
  | _, _, SimpleGraph.Walk.nil, _, _ => SimpleGraph.Walk.nil
  | _, _, SimpleGraph.Walk.cons hadj q, _, hv =>
      SimpleGraph.Walk.cons hadj.2.2 (pullWalkEmbed q hadj.2.1 hv)

private lemma pullWalkEmbed_support {V : Type} {S : Finset V} {G : SimpleGraph S} :
    ∀ {u v : V} (w : (embedGraph S G).Walk u v) (hu : u ∈ S) (hv : v ∈ S),
      (pullWalkEmbed w hu hv).support.map Subtype.val = w.support
  | _, _, SimpleGraph.Walk.nil, _, _ => rfl
  | _, _, SimpleGraph.Walk.cons _ q, _, hv => by
      dsimp only [pullWalkEmbed]
      rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons, List.map_cons,
        pullWalkEmbed_support q _ hv]

private lemma pullWalkEmbed_length {V : Type} {S : Finset V} {G : SimpleGraph S} :
    ∀ {u v : V} (w : (embedGraph S G).Walk u v) (hu : u ∈ S) (hv : v ∈ S),
      (pullWalkEmbed w hu hv).length = w.length
  | _, _, SimpleGraph.Walk.nil, _, _ => rfl
  | _, _, SimpleGraph.Walk.cons _ q, _, hv => by
      dsimp only [pullWalkEmbed]
      rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons, pullWalkEmbed_length q _ hv]

lemma embedGraph_isAcyclic {V : Type} {S : Finset V} {G : SimpleGraph S}
    (hG : G.IsAcyclic) : (embedGraph S G).IsAcyclic := by
  intro u c hc
  cases hc_eq : c with
  | nil => exact hc.ne_nil hc_eq
  | @cons _ _ _ hadj _ =>
    have huS : u ∈ S := hadj.1
    let cG : G.Walk ⟨u, huS⟩ ⟨u, huS⟩ := pullWalkEmbed c huS huS
    have hcG_cyc : cG.IsCycle := by
      have hlen : 3 ≤ cG.length := by
        rw [pullWalkEmbed_length]; exact hc.three_le_length
      have hne_nil : cG ≠ SimpleGraph.Walk.nil := by
        intro hnil; rw [hnil, SimpleGraph.Walk.length_nil] at hlen; omega
      have hsupp_nd : cG.support.tail.Nodup := by
        have hmap : cG.support.tail.map Subtype.val = c.support.tail := by
          rw [List.map_tail, pullWalkEmbed_support]
        exact List.Nodup.of_map Subtype.val (hmap ▸ hc.support_nodup)
      have hedge_nd : cG.edges.Nodup := by
        have hmap : cG.edges.map (Sym2.map Subtype.val) = c.edges := by
          have aux : ∀ {a b : V} (p : (embedGraph S G).Walk a b) (ha : a ∈ S) (hb : b ∈ S),
              (pullWalkEmbed p ha hb).edges.map (Sym2.map Subtype.val) = p.edges := by
            intro a b p
            induction p with
            | nil => intro _ _; rfl
            | cons h' q' ih =>
              intro ha hb
              dsimp only [pullWalkEmbed]
              rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_cons, List.map_cons,
                ih h'.2.1 hb]
              rfl
          exact aux c huS huS
        exact List.Nodup.of_map (Sym2.map Subtype.val) (hmap ▸ hc.edges_nodup)
      exact ⟨⟨⟨hedge_nd⟩, hne_nil⟩, hsupp_nd⟩
    exact hG cG hcG_cyc

lemma embedGraph_reachable_iff {V : Type} {S : Finset V} {G : SimpleGraph S}
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) :
    (embedGraph S G).Reachable u v ↔ G.Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  constructor
  · rintro ⟨w⟩; exact ⟨pullWalkEmbed w hu hv⟩
  · rintro ⟨w⟩
    have push : ∀ {a b : S}, G.Walk a b → (embedGraph S G).Walk a.1 b.1 := by
      intro a b p
      induction p with
      | nil => exact SimpleGraph.Walk.nil
      | @cons x y _ hxy _ ih => exact SimpleGraph.Walk.cons ⟨x.2, y.2, hxy⟩ ih
    exact ⟨push w⟩

/-- Properties of the disjoint union `embedGraph U G₁ ⊔ embedGraph W G₂` for `Disjoint U W`. -/
lemma disjoint_sup_walk_mem_left {V : Type} {U W : Finset V} (hdisj : Disjoint U W)
    {G₁ : SimpleGraph U} {G₂ : SimpleGraph W} :
    ∀ {u v : V}, (embedGraph U G₁ ⊔ embedGraph W G₂).Walk u v → u ∈ U →
      v ∈ U ∧ (embedGraph U G₁).Reachable u v := by
  intro u v p
  induction p with
  | nil => intro hu; exact ⟨hu, SimpleGraph.Reachable.refl _⟩
  | @cons a b _ hab _ ih =>
    intro ha
    rcases hab with h1 | h2
    · obtain ⟨hv, hr⟩ := ih h1.2.1
      exact ⟨hv, h1.reachable.trans hr⟩
    · exact absurd h2.1 (Finset.disjoint_left.mp hdisj ha)

lemma disjoint_sup_walk_mem_right {V : Type} {U W : Finset V} (hdisj : Disjoint U W)
    {G₁ : SimpleGraph U} {G₂ : SimpleGraph W} :
    ∀ {u v : V}, (embedGraph U G₁ ⊔ embedGraph W G₂).Walk u v → u ∈ W →
      v ∈ W ∧ (embedGraph W G₂).Reachable u v := by
  intro u v p
  induction p with
  | nil => intro hu; exact ⟨hu, SimpleGraph.Reachable.refl _⟩
  | @cons a b _ hab _ ih =>
    intro ha
    rcases hab with h1 | h2
    · exact absurd h1.1 (Finset.disjoint_right.mp hdisj ha)
    · obtain ⟨hv, hr⟩ := ih h2.2.1
      exact ⟨hv, h2.reachable.trans hr⟩

lemma disjoint_sup_isAcyclic {V : Type} {U W : Finset V} (hdisj : Disjoint U W)
    {G₁ : SimpleGraph U} {G₂ : SimpleGraph W}
    (h1 : G₁.IsAcyclic) (h2 : G₂.IsAcyclic) :
    (embedGraph U G₁ ⊔ embedGraph W G₂).IsAcyclic := by
  intro u c hc
  cases hc_eq : c with
  | nil => exact hc.ne_nil hc_eq
  | @cons _ w _ hadj q =>
    rcases hadj with hU | hW
    · have edges_in_U : ∀ e ∈ c.edges, e ∈ (embedGraph U G₁).edgeSet := by
        intro e he
        induction e using Sym2.ind with
        | _ a b =>
          have ha_supp : a ∈ c.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges c he
          have haU : a ∈ U := (disjoint_sup_walk_mem_left hdisj (c.takeUntil a ha_supp) hU.1).1
          have hab : (embedGraph U G₁ ⊔ embedGraph W G₂).Adj a b := c.edges_subset_edgeSet he
          rcases hab with h1' | h2'
          · exact h1'
          · exact absurd h2'.1 (Finset.disjoint_left.mp hdisj haU)
      let cU : (embedGraph U G₁).Walk u u := c.transfer (embedGraph U G₁) edges_in_U
      have hcU : cU.IsCycle := by
        refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
        · simpa [cU, SimpleGraph.Walk.edges_transfer] using hc.edges_nodup
        · intro hnil
          have := congrArg SimpleGraph.Walk.length hnil
          simp only [cU, SimpleGraph.Walk.length_transfer, SimpleGraph.Walk.length_nil] at this
          have := hc.three_le_length; omega
        · simpa [cU, SimpleGraph.Walk.support_transfer] using hc.support_nodup
      exact embedGraph_isAcyclic h1 cU hcU
    · have edges_in_W : ∀ e ∈ c.edges, e ∈ (embedGraph W G₂).edgeSet := by
        intro e he
        induction e using Sym2.ind with
        | _ a b =>
          have ha_supp : a ∈ c.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges c he
          have haW : a ∈ W := (disjoint_sup_walk_mem_right hdisj (c.takeUntil a ha_supp) hW.1).1
          have hab : (embedGraph U G₁ ⊔ embedGraph W G₂).Adj a b := c.edges_subset_edgeSet he
          rcases hab with h1' | h2'
          · exact absurd h1'.1 (Finset.disjoint_right.mp hdisj haW)
          · exact h2'
      let cW : (embedGraph W G₂).Walk u u := c.transfer (embedGraph W G₂) edges_in_W
      have hcW : cW.IsCycle := by
        refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
        · simpa [cW, SimpleGraph.Walk.edges_transfer] using hc.edges_nodup
        · intro hnil
          have := congrArg SimpleGraph.Walk.length hnil
          simp only [cW, SimpleGraph.Walk.length_transfer, SimpleGraph.Walk.length_nil] at this
          have := hc.three_le_length; omega
        · simpa [cW, SimpleGraph.Walk.support_transfer] using hc.support_nodup
      exact embedGraph_isAcyclic h2 cW hcW

lemma disjoint_sup_degree_left {V : Type} [Fintype V] [DecidableEq V]
    {U W : Finset V} (hdisj : Disjoint U W)
    {G₁ : SimpleGraph U} {G₂ : SimpleGraph W}
    [DecidableRel G₁.Adj] [DecidableRel (embedGraph U G₁ ⊔ embedGraph W G₂).Adj]
    {u : V} (hu : u ∈ U) :
    (embedGraph U G₁ ⊔ embedGraph W G₂).degree u = G₁.degree ⟨u, hu⟩ := by
  classical
  rw [← embedGraph_degree_mem (G := G₁) hu,
    ← (embedGraph U G₁ ⊔ embedGraph W G₂).card_neighborFinset_eq_degree,
    ← (embedGraph U G₁).card_neighborFinset_eq_degree]
  congr 1
  ext v
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.sup_adj]
  exact ⟨fun h => h.elim id (fun hW => absurd hW.1 (Finset.disjoint_left.mp hdisj hu)), Or.inl⟩

lemma disjoint_sup_degree_right {V : Type} [Fintype V] [DecidableEq V]
    {U W : Finset V} (hdisj : Disjoint U W)
    {G₁ : SimpleGraph U} {G₂ : SimpleGraph W}
    [DecidableRel G₂.Adj] [DecidableRel (embedGraph U G₁ ⊔ embedGraph W G₂).Adj]
    {w : V} (hw : w ∈ W) :
    (embedGraph U G₁ ⊔ embedGraph W G₂).degree w = G₂.degree ⟨w, hw⟩ := by
  classical
  rw [← embedGraph_degree_mem (G := G₂) hw,
    ← (embedGraph U G₁ ⊔ embedGraph W G₂).card_neighborFinset_eq_degree,
    ← (embedGraph W G₂).card_neighborFinset_eq_degree]
  congr 1
  ext v
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.sup_adj]
  exact ⟨fun h => h.elim (fun hU => absurd hU.1 (Finset.disjoint_right.mp hdisj hw)) id, Or.inr⟩

lemma disjoint_sup_degree_other {V : Type} [Fintype V] [DecidableEq V]
    {U W : Finset V} {G₁ : SimpleGraph U} {G₂ : SimpleGraph W}
    [DecidableRel (embedGraph U G₁ ⊔ embedGraph W G₂).Adj]
    {v : V} (hv : v ∉ U ∪ W) :
    (embedGraph U G₁ ⊔ embedGraph W G₂).degree v = 0 := by
  rw [← (embedGraph U G₁ ⊔ embedGraph W G₂).card_neighborFinset_eq_degree, Finset.card_eq_zero]
  ext z
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.sup_adj, Finset.notMem_empty, iff_false]
  rintro (h1 | h2)
  · exact hv (Finset.mem_union_left W h1.1)
  · exact hv (Finset.mem_union_right U h2.1)

/-- Sequential edge deletion from a list of vertex pairs. -/
def delEdgeList {V : Type*} (G : SimpleGraph V) : List (V × V) → SimpleGraph V
  | [] => G
  | p :: D => (delEdgeList G D).deleteEdges {s(p.1, p.2)}

lemma delEdgeList_le {V : Type*} (G : SimpleGraph V) :
    ∀ D : List (V × V), delEdgeList G D ≤ G
  | [] => le_rfl
  | p :: D => le_trans ((delEdgeList G D).deleteEdges_le {s(p.1, p.2)}) (delEdgeList_le G D)

lemma delEdgeList_le_delete_mem {V : Type*} (G : SimpleGraph V) :
    ∀ {D : List (V × V)} {p : V × V}, p ∈ D → delEdgeList G D ≤ G.deleteEdges {s(p.1, p.2)}
  | [], _, hp => nomatch hp
  | q :: D, p, hp => by
      dsimp only [delEdgeList]
      rcases List.mem_cons.mp hp with rfl | hmem
      · intro a b hab
        rw [SimpleGraph.deleteEdges_adj] at hab ⊢
        exact ⟨delEdgeList_le G D hab.1, hab.2⟩
      · exact le_trans ((delEdgeList G D).deleteEdges_le {s(q.1, q.2)})
          (delEdgeList_le_delete_mem G hmem)

lemma delEdgeList_not_reachable_mem {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : List (V × V)} {p : V × V} (hp : p ∈ D) (hadj : G.Adj p.1 p.2) :
    ¬ (delEdgeList G D).Reachable p.1 p.2 := by
  have hbr : G.IsBridge s(p.1, p.2) :=
    SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hG hadj
  have hnr : ¬ (G.deleteEdges {s(p.1, p.2)}).Reachable p.1 p.2 := SimpleGraph.isBridge_iff.mp hbr
  intro hr
  exact hnr (hr.mono (delEdgeList_le_delete_mem G hp))

lemma delEdgeList_adj_iff {V : Type*} (G : SimpleGraph V) :
    ∀ (D : List (V × V)) (a b : V),
      (delEdgeList G D).Adj a b ↔ G.Adj a b ∧ ∀ p ∈ D, s(a, b) ≠ s(p.1, p.2)
  | [], a, b => by simp [delEdgeList]
  | q :: D, a, b => by
      dsimp only [delEdgeList]
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, delEdgeList_adj_iff G D a b]
      simp only [List.mem_cons, forall_eq_or_imp]
      tauto

private lemma degree_inst_eq {V : Type*} (G : SimpleGraph V) (v : V)
    (h₁ h₂ : Fintype (G.neighborSet v)) :
    @SimpleGraph.degree V G v h₁ = @SimpleGraph.degree V G v h₂ := by
  cases Subsingleton.elim h₁ h₂
  rfl

lemma delEdgeList_degree_of_matching {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    ∀ (D : List (V × V)),
      (∀ p ∈ D, G.Adj p.1 p.2) →
      D.Pairwise (fun p q => p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) →
      ∀ v : V,
        (delEdgeList G D).degree v =
          G.degree v - (if ∃ p ∈ D, v = p.1 ∨ v = p.2 then 1 else 0)
  | [], _, _, v => by
      simp only [List.not_mem_nil, false_and, exists_false, ↓reduceIte, Nat.sub_zero]
      rfl
  | p :: D, hadj, hpw, v => by
      rcases List.pairwise_cons.mp hpw with ⟨hp_disj, hpw_D⟩
      have hadj_D : ∀ q ∈ D, G.Adj q.1 q.2 := fun q hq => hadj q (List.mem_cons_of_mem _ hq)
      have ih := delEdgeList_degree_of_matching G D hadj_D hpw_D v
      have hp_in_del : (delEdgeList G D).Adj p.1 p.2 := by
        rw [delEdgeList_adj_iff]
        refine ⟨hadj p (List.mem_cons_self ..), fun q hq heq => ?_⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (hp_disj q hq).1 h1
        · exact (hp_disj q hq).2.1 h1
      by_cases hv1 : v = p.1
      · subst hv1
        have hnotD : ¬ ∃ q ∈ D, p.1 = q.1 ∨ p.1 = q.2 := by
          rintro ⟨q, hq, h1 | h2⟩
          · exact (hp_disj q hq).1 h1
          · exact (hp_disj q hq).2.1 h2
        have hstep : (delEdgeList G (p :: D)).degree p.1 = (delEdgeList G D).degree p.1 - 1 := by
          dsimp only [delEdgeList]
          exact (degree_inst_eq _ _ _ _).trans (degree_deleteEdge_left (delEdgeList G D) hp_in_del)
        rw [hstep, ih]
        simp [hnotD]
      · by_cases hv2 : v = p.2
        · subst hv2
          have hnotD : ¬ ∃ q ∈ D, p.2 = q.1 ∨ p.2 = q.2 := by
            rintro ⟨q, hq, h1 | h2⟩
            · exact (hp_disj q hq).2.2.1 h1
            · exact (hp_disj q hq).2.2.2 h2
          have hstep : (delEdgeList G (p :: D)).degree p.2 = (delEdgeList G D).degree p.2 - 1 := by
            dsimp only [delEdgeList]
            exact (degree_inst_eq _ _ _ _).trans (degree_deleteEdge_right (delEdgeList G D) hp_in_del)
          rw [hstep, ih]
          simp [hnotD]
        · have hstep : (delEdgeList G (p :: D)).degree v = (delEdgeList G D).degree v := by
            dsimp only [delEdgeList]
            exact (degree_inst_eq _ _ _ _).trans (degree_deleteEdge_other (delEdgeList G D) hv1 hv2)
          rw [hstep, ih]
          have hiff : (∃ q ∈ p :: D, v = q.1 ∨ v = q.2) ↔ (∃ q ∈ D, v = q.1 ∨ v = q.2) := by
            simp [hv1, hv2]
          simp only [hiff]

/-- Sequential edge addition from a list of vertex pairs. -/
def supEdgeList {V : Type*} (G : SimpleGraph V) : List (V × V) → SimpleGraph V
  | [] => G
  | p :: E => supEdgeList G E ⊔ SimpleGraph.edge p.1 p.2

lemma supEdgeList_adj_iff {V : Type*} (G : SimpleGraph V) :
    ∀ (E : List (V × V)) (a b : V),
      (supEdgeList G E).Adj a b ↔
        G.Adj a b ∨ ∃ p ∈ E, ((a = p.1 ∧ b = p.2) ∨ (a = p.2 ∧ b = p.1)) ∧ a ≠ b
  | [], a, b => by simp [supEdgeList]
  | q :: E, a, b => by
      dsimp only [supEdgeList]
      rw [sup_edge_adj_iff, supEdgeList_adj_iff G E a b]
      simp only [List.mem_cons]
      constructor
      · rintro ((hG | ⟨p, hp, h⟩) | hq)
        · exact Or.inl hG
        · exact Or.inr ⟨p, Or.inr hp, h⟩
        · exact Or.inr ⟨q, Or.inl rfl, hq⟩
      · rintro (hG | ⟨p, rfl | hp, h⟩)
        · exact Or.inl (Or.inl hG)
        · exact Or.inr h
        · exact Or.inl (Or.inr ⟨p, hp, h⟩)

lemma supEdgeList_le {V : Type*} {G H : SimpleGraph V} (hGH : G ≤ H) :
    ∀ {E : List (V × V)}, (∀ p ∈ E, H.Adj p.1 p.2) → supEdgeList G E ≤ H
  | [], _ => hGH
  | q :: E, hE => by
      intro a b hab
      rw [supEdgeList_adj_iff] at hab
      rcases hab with hG | ⟨p, hp, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩
      · exact hGH hG
      · exact hE p hp
      · exact (hE p hp).symm

lemma supEdgeList_degree_of_matching {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    ∀ (E : List (V × V)),
      (∀ p ∈ E, p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2) →
      E.Pairwise (fun p q => p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) →
      ∀ v : V,
        (supEdgeList G E).degree v =
          G.degree v + (if ∃ p ∈ E, v = p.1 ∨ v = p.2 then 1 else 0)
  | [], _, _, v => by
      simp only [List.not_mem_nil, false_and, exists_false, ↓reduceIte, Nat.add_zero]
      rfl
  | p :: E, hE, hpw, v => by
      rcases List.pairwise_cons.mp hpw with ⟨hp_disj, hpw_E⟩
      have hE_tail : ∀ q ∈ E, q.1 ≠ q.2 ∧ ¬ G.Adj q.1 q.2 :=
        fun q hq => hE q (List.mem_cons_of_mem _ hq)
      have ih := supEdgeList_degree_of_matching G E hE_tail hpw_E v
      have hp_ne : p.1 ≠ p.2 := (hE p (List.mem_cons_self ..)).1
      have hp_nadj : ¬ (supEdgeList G E).Adj p.1 p.2 := by
        rw [supEdgeList_adj_iff]
        rintro (hG | ⟨q, hq, (⟨h1, _⟩ | ⟨h1, _⟩), _⟩)
        · exact (hE p (List.mem_cons_self ..)).2 hG
        · exact (hp_disj q hq).1 h1
        · exact (hp_disj q hq).2.1 h1
      by_cases hv1 : v = p.1
      · subst hv1
        have hnotE : ¬ ∃ q ∈ E, p.1 = q.1 ∨ p.1 = q.2 := by
          rintro ⟨q, hq, h1 | h2⟩
          · exact (hp_disj q hq).1 h1
          · exact (hp_disj q hq).2.1 h2
        have hstep : (supEdgeList G (p :: E)).degree p.1 = (supEdgeList G E).degree p.1 + 1 := by
          dsimp only [supEdgeList]
          exact (degree_inst_eq _ _ _ _).trans (degree_sup_edge_left (supEdgeList G E) hp_ne hp_nadj)
        rw [hstep, ih]
        simp [hnotE]
      · by_cases hv2 : v = p.2
        · subst hv2
          have hnotE : ¬ ∃ q ∈ E, p.2 = q.1 ∨ p.2 = q.2 := by
            rintro ⟨q, hq, h1 | h2⟩
            · exact (hp_disj q hq).2.2.1 h1
            · exact (hp_disj q hq).2.2.2 h2
          have hstep : (supEdgeList G (p :: E)).degree p.2 = (supEdgeList G E).degree p.2 + 1 := by
            dsimp only [supEdgeList]
            exact (degree_inst_eq _ _ _ _).trans (degree_sup_edge_right (supEdgeList G E) hp_ne hp_nadj)
          rw [hstep, ih]
          simp [hnotE]
        · have hstep : (supEdgeList G (p :: E)).degree v = (supEdgeList G E).degree v := by
            dsimp only [supEdgeList]
            exact (degree_inst_eq _ _ _ _).trans (degree_sup_edge_other (supEdgeList G E) hv1 hv2)
          rw [hstep, ih]
          have hiff : (∃ q ∈ p :: E, v = q.1 ∨ v = q.2) ↔ (∃ q ∈ E, v = q.1 ∨ v = q.2) := by
            simp [hv1, hv2]
          simp only [hiff]

/-- **Fresh-Right Leaf-Component Acyclicity Lemma**:
adding a list `E` of edges `(u_i, v_i)` to an acyclic graph `G` preserves acyclicity whenever
every `v_i` lies in a `G`-component disjoint from every `u_j` and pairwise distinct across `i`. -/
theorem isAcyclic_supEdgeList {V : Type*} (G : SimpleGraph V) (hG : G.IsAcyclic) :
    ∀ (E : List (V × V)),
      (∀ p ∈ E, ∀ q ∈ E, ¬ G.Reachable p.1 q.2) →
      E.Pairwise (fun p q => ¬ G.Reachable p.2 q.2) →
      (supEdgeList G E).IsAcyclic
  | [], _, _ => hG
  | p :: E, huv, hvv => by
      rcases List.pairwise_cons.mp hvv with ⟨hp_v, hvv_E⟩
      have huv_E : ∀ a ∈ E, ∀ b ∈ E, ¬ G.Reachable a.1 b.2 :=
        fun a ha b hb => huv a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
      have hE_acyc : (supEdgeList G E).IsAcyclic := isAcyclic_supEdgeList G hG E huv_E hvv_E
      -- In `supEdgeList G E`, the component of `p.2` equals its `G`-component
      have hreach_p2 : ∀ {x : V}, (supEdgeList G E).Reachable p.2 x → G.Reachable p.2 x := by
        rintro x ⟨w⟩
        have aux : ∀ {a b : V} (q : (supEdgeList G E).Walk a b),
            G.Reachable p.2 a → G.Reachable p.2 b := by
          intro a b q
          induction q with
          | nil => exact id
          | @cons y z _ hyz _ ih =>
            intro hy
            apply ih
            rw [supEdgeList_adj_iff] at hyz
            rcases hyz with hGy | ⟨r, hr, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩
            · exact hy.trans hGy.reachable
            · exact absurd hy.symm (huv r (List.mem_cons_of_mem _ hr) p (List.mem_cons_self ..))
            · exact absurd hy (hp_v r hr)
        exact aux w (SimpleGraph.Reachable.refl p.2)
      have hnot : ¬ (supEdgeList G E).Reachable p.1 p.2 := by
        intro hr
        exact huv p (List.mem_cons_self ..) p (List.mem_cons_self ..) (hreach_p2 hr.symm).symm
      dsimp only [supEdgeList]
      exact hE_acyc.sup_edge_of_not_reachable hnot

end ExchangePrimitives

/-! ## Section 6: Parameter Bounds, Figure 8.1 Exchange, and `lemma82_of_lemma81` -/

private lemma lemma82_numeric_bounds {d : ℕ} {T C_tau M_g : ℝ}
    (hd16 : 16 ≤ d) (hC_tau : 4 ≤ C_tau) (hMg : (5 * 10 ^ 8 : ℝ) ≤ M_g)
    (hT1000 : 1000 ≤ T) (hT_quad : 96 * (3 * C_tau + 4) ^ 2 ≤ T) :
    let ℓ := Spec.sec6_ell d T
    let K := Spec.sec6_K d T
    let τ := Nat.ceil (C_tau * T ^ 3)
    1 ≤ ℓ ∧ 1 ≤ K ∧ ℓ ≤ τ ∧
    40 * ℓ + 2 ≤ Nat.ceil (M_g * Real.log T) ∧
    12 * ((3 * τ + 1 : ℕ) : ℝ) ^ 2 * ((K ^ 9 : ℕ) : ℝ) * (K : ℝ) ^ (-90 : ℤ) ≤ 1 / 8 := by
  intro ℓ K τ
  have hT2 : (2 : ℝ) ≤ T := by linarith only [hT1000]
  have hT3 : (3 : ℝ) ≤ T := by linarith only [hT1000]
  have hT_pos : (0 : ℝ) < T := by linarith only [hT1000]
  have hu_pos : 1 ≤ Spec.sec6_u d T := sec6_u_pos hd16 hT2
  have hℓ_pos : 1 ≤ ℓ := by simp only [ℓ, Spec.sec6_ell]; omega
  have hK_pos : 1 ≤ K := Nat.one_le_pow _ d (by omega)
  have hK_ge_T : T ^ (10000 : ℕ) ≤ (K : ℝ) := sec6_K_ge_pow_T hd16 hT2
  have hlogT_ge1 : (1 : ℝ) ≤ Real.log T :=
    le_of_lt (lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) hT3))
  have hℓ_le_log : (ℓ : ℝ) ≤ 500100 * Real.log T := sec6_ell_le_log hd16 hT3
  have hℓ_le_τ : ℓ ≤ τ := by
    have hlogT_le : Real.log T ≤ T := by
      have := Real.log_le_sub_one_of_pos hT_pos
      linarith only [this]
    have h1 : (ℓ : ℝ) ≤ 500100 * T := by linarith only [hℓ_le_log, hlogT_le]
    have hT2_ge : (1000000 : ℝ) ≤ T ^ 2 := by nlinarith only [hT1000]
    have h2 : 500100 * T ≤ C_tau * T ^ 3 := by
      have hT3_ge : 1000000 * T ≤ T ^ 3 := by
        have := mul_le_mul_of_nonneg_right hT2_ge (le_of_lt hT_pos)
        linarith only [this]
      have h4 : 4 * (1000000 * T) ≤ C_tau * T ^ 3 := by
        have ha : 4 * (1000000 * T) ≤ 4 * T ^ 3 := by linarith only [hT3_ge]
        have hb : 4 * T ^ 3 ≤ C_tau * T ^ 3 :=
          mul_le_mul_of_nonneg_right hC_tau (pow_nonneg (le_of_lt hT_pos) 3)
        linarith only [ha, hb]
      linarith only [h4, hT_pos]
    have h3 : C_tau * T ^ 3 ≤ (τ : ℝ) := Nat.le_ceil _
    exact_mod_cast le_trans h1 (le_trans h2 h3)
  have hg40 : 40 * ℓ + 2 ≤ Nat.ceil (M_g * Real.log T) := by
    have h1 : ((40 * ℓ + 2 : ℕ) : ℝ) ≤ M_g * Real.log T := by
      push_cast
      have hmul : (5 * 10 ^ 8 : ℝ) * Real.log T ≤ M_g * Real.log T :=
        mul_le_mul_of_nonneg_right hMg (by linarith only [hlogT_ge1])
      linarith only [hℓ_le_log, hlogT_ge1, hmul]
    exact_mod_cast le_trans h1 (Nat.le_ceil _)
  have hnum_lll : 12 * ((3 * τ + 1 : ℕ) : ℝ) ^ 2 * ((K ^ 9 : ℕ) : ℝ) * (K : ℝ) ^ (-90 : ℤ) ≤ 1 / 8 := by
    have hK_rpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have hK_ne : (K : ℝ) ≠ 0 := ne_of_gt hK_rpos
    have hK_pow : ((K ^ 9 : ℕ) : ℝ) * (K : ℝ) ^ (-90 : ℤ) = (((K ^ 81 : ℕ) : ℝ))⁻¹ := by
      rw [Nat.cast_pow, ← zpow_natCast (K : ℝ) 9, ← zpow_add₀ hK_ne,
        show ((9 : ℕ) : ℤ) + (-90 : ℤ) = -((81 : ℕ) : ℤ) by decide,
        zpow_neg, zpow_natCast, ← Nat.cast_pow]
    have hK81_pos : (0 : ℝ) < ((K ^ 81 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by omega))
    have hT3_ge : (1 : ℝ) ≤ T ^ 3 := one_le_pow₀ (by linarith only [hT2])
    have hτ_le : (τ : ℝ) ≤ (C_tau + 1) * T ^ 3 := by
      have h1 : (τ : ℝ) < C_tau * T ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith only [h1, hT3_ge]
    have h3τ1 : ((3 * τ + 1 : ℕ) : ℝ) ≤ (3 * C_tau + 4) * T ^ 3 := by
      push_cast
      linarith only [hτ_le, hT3_ge]
    have hsq : ((3 * τ + 1 : ℕ) : ℝ) ^ 2 ≤ (3 * C_tau + 4) ^ 2 * T ^ 6 := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) h3τ1 2
      have h2 : ((3 * C_tau + 4) * T ^ 3) ^ 2 = (3 * C_tau + 4) ^ 2 * T ^ 6 := by ring
      linarith only [h1, h2]
    have hT7_le : T ^ (7 : ℕ) ≤ ((K ^ 81 : ℕ) : ℝ) := by
      have hT1 : (1 : ℝ) ≤ T := by linarith only [hT2]
      have hK_le_K81 : K ≤ K ^ 81 := by
        calc
          K = K ^ 1 := (pow_one K).symm
          _ ≤ K ^ 81 := Nat.pow_le_pow_right (by omega) (by decide)
      calc
        T ^ (7 : ℕ) ≤ T ^ (10000 : ℕ) := pow_le_pow_right₀ hT1 (by omega)
        _ ≤ (K : ℝ) := hK_ge_T
        _ ≤ ((K ^ 81 : ℕ) : ℝ) := by exact_mod_cast hK_le_K81
    have hT6_nn : (0 : ℝ) ≤ T ^ 6 := pow_nonneg (le_of_lt hT_pos) 6
    have h12 : 12 * ((3 * τ + 1 : ℕ) : ℝ) ^ 2 ≤ (1 / 8 : ℝ) * ((K ^ 81 : ℕ) : ℝ) := by
      have hmul : 96 * (3 * C_tau + 4) ^ 2 * T ^ 6 ≤ T * T ^ 6 :=
        mul_le_mul_of_nonneg_right hT_quad hT6_nn
      have hT7 : T * T ^ 6 = T ^ (7 : ℕ) := by ring
      linarith only [hsq, hmul, hT7, hT7_le]
    calc
      12 * ((3 * τ + 1 : ℕ) : ℝ) ^ 2 * ((K ^ 9 : ℕ) : ℝ) * (K : ℝ) ^ (-90 : ℤ)
          = 12 * ((3 * τ + 1 : ℕ) : ℝ) ^ 2 * (((K ^ 9 : ℕ) : ℝ) * (K : ℝ) ^ (-90 : ℤ)) :=
            mul_assoc _ _ _
      _ = 12 * ((3 * τ + 1 : ℕ) : ℝ) ^ 2 * (((K ^ 81 : ℕ) : ℝ))⁻¹ := by rw [hK_pow]
      _ ≤ ((1 / 8 : ℝ) * ((K ^ 81 : ℕ) : ℝ)) * (((K ^ 81 : ℕ) : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_right h12 (inv_nonneg.mpr (le_of_lt hK81_pos))
      _ = 1 / 8 := by rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt hK81_pos), mul_one]
  exact ⟨hℓ_pos, hK_pos, hℓ_le_τ, hg40, hnum_lll⟩

/-- Figure 8.1 Exchange construction: given color-disjoint `3τ`-step `Q`-bridges `ω`,
deletes the visited matching edges from `P_base` and inserts the entry, `J`-step, and exit edges
to produce the final spanning linear forest on `U ∪ W` with exact end set `P₀`. -/
private theorem lemma82_exchange {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {L R : Set V} [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    {U W : Finset V} {M P_base J : SimpleGraph U} {F₁ : SimpleGraph W}
    [DecidableRel M.Adj] [DecidableRel P_base.Adj] [DecidableRel J.Adj] [DecidableRel F₁.Adj]
    (hbip : BipartiteParts H L R) (hdisjUW : Disjoint U W)
    (hMP : M ≤ P_base) (hP_sub : P_base ≤ Spec.induceFinset H U)
    (hJ_sub : J ≤ Spec.induceFinset H U) (hdisjPJ : Spec.EdgeDisjoint P_base J)
    (hM_perf : Spec.IsPerfectMatching M) (hP_lin : Spec.IsLinearForest P_base)
    (hF₁_sub : F₁ ≤ Spec.induceFinset H W) (hF₁_lin : Spec.IsLinearForest F₁)
    (hF₁_deg0 : ∀ w : W, F₁.degree w ≠ 0)
    (partner : {u : U // u.1 ∈ L} ≃ {v : U // v.1 ∈ R})
    (hpart : ∀ u : {u : U // u.1 ∈ L}, M.Adj u.1 (partner u).1)
    {m τ : ℕ} (hτ_pos : 1 ≤ τ)
    (xPair : Fin m ≃ (Spec.endSet F₁).filter (fun w : W => w.1 ∈ R))
    (yPair : Fin m ≃ (Spec.endSet F₁).filter (fun w : W => w.1 ∈ L))
    (a b : Fin m → {u : U // u.1 ∈ L})
    (hxa : ∀ k, H.Adj (xPair k).1.1 (a k).1.1)
    (hyb : ∀ k, H.Adj (yPair k).1.1 (partner (b k)).1.1)
    (ω : Fin m → Fin (3 * τ + 1) → {u : U // u.1 ∈ L})
    (hω_ends : ∀ k, ω k 0 = a k ∧ ω k (Fin.last (3 * τ)) = b k)
    (hω_adj : ∀ k (t : Fin (3 * τ)), J.Adj (partner (ω k t.castSucc)).1 (ω k t.succ).1)
    (hω_col : ∀ k₁ k₂ t₁ t₂, (k₁, t₁) ≠ (k₂, t₂) → ¬ P_base.Reachable (ω k₁ t₁).1 (ω k₂ t₂).1) :
    ∃ (F : SimpleGraph V) (_ : DecidableRel F.Adj),
      F ≤ H ∧
      (∀ u v : V, F.Adj u v → u ∈ U ∪ W ∧ v ∈ U ∪ W) ∧
      (∀ u ∈ (Spec.endSet P_base).map ⟨Subtype.val, Subtype.val_injective⟩, F.degree u = 1) ∧
      (∀ u ∈ (U ∪ W) \ ((Spec.endSet P_base).map ⟨Subtype.val, Subtype.val_injective⟩),
        F.degree u = 2) ∧
      (∀ u ∉ U ∪ W, F.degree u = 0) ∧
      F.IsAcyclic := by
  let EL : Finset W := (Spec.endSet F₁).filter (fun w : W => w.1 ∈ L)
  let ER : Finset W := (Spec.endSet F₁).filter (fun w : W => w.1 ∈ R)
  let xEnd : Fin m → V := fun k => (xPair k).1.1
  let yEnd : Fin m → V := fun k => (yPair k).1.1
  have hx_props : ∀ k : Fin m, (xPair k).1.1 ∈ R ∧ F₁.degree (xPair k).1 = 1 := by
    intro k
    have h := (xPair k).2
    simp only [Spec.endSet, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact ⟨h.2, h.1⟩
  have hy_props : ∀ k : Fin m, (yPair k).1.1 ∈ L ∧ F₁.degree (yPair k).1 = 1 := by
    intro k
    have h := (yPair k).2
    simp only [Spec.endSet, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact ⟨h.2, h.1⟩
  let F_init : SimpleGraph V := embedGraph U P_base ⊔ embedGraph W F₁
  have hF_init_acyc : F_init.IsAcyclic := disjoint_sup_isAcyclic hdisjUW hP_lin.1 hF₁_lin.1
  have hF_init_le : F_init ≤ H := sup_le (embedGraph_le hP_sub) (embedGraph_le hF₁_sub)
  let pairsAll : List (Fin m × Fin (3 * τ + 1)) :=
    (List.finRange m).flatMap (fun k => (List.finRange (3 * τ + 1)).map (fun t => (k, t)))
  let pairsStep : List (Fin m × Fin (3 * τ)) :=
    (List.finRange m).flatMap (fun k => (List.finRange (3 * τ)).map (fun t => (k, t)))
  have hmem_pairsAll : ∀ kt : Fin m × Fin (3 * τ + 1), kt ∈ pairsAll := by
    rintro ⟨k, t⟩
    simp only [pairsAll, List.mem_flatMap, List.mem_map]
    exact ⟨k, List.mem_finRange k, t, List.mem_finRange t, rfl⟩
  have hnodup_pairsAll : pairsAll.Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun k _ => (List.nodup_finRange _).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
    exact (List.nodup_finRange m).imp (fun {k₁ k₂} hne => by
      intro x hx1 hx2
      rcases List.mem_map.mp hx1 with ⟨t₁, _, rfl⟩
      rcases List.mem_map.mp hx2 with ⟨t₂, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm)
  have hmem_pairsStep : ∀ kt : Fin m × Fin (3 * τ), kt ∈ pairsStep := by
    rintro ⟨k, t⟩
    simp only [pairsStep, List.mem_flatMap, List.mem_map]
    exact ⟨k, List.mem_finRange k, t, List.mem_finRange t, rfl⟩
  have hnodup_pairsStep : pairsStep.Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun k _ => (List.nodup_finRange _).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
    exact (List.nodup_finRange m).imp (fun {k₁ k₂} hne => by
      intro x hx1 hx2
      rcases List.mem_map.mp hx1 with ⟨t₁, _, rfl⟩
      rcases List.mem_map.mp hx2 with ⟨t₂, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm)
  let Lv : Fin m × Fin (3 * τ + 1) → V := fun kt => (ω kt.1 kt.2).1.1
  let Rv : Fin m × Fin (3 * τ + 1) → V := fun kt => (partner (ω kt.1 kt.2)).1.1
  have hLv_mem : ∀ kt, Lv kt ∈ U ∧ Lv kt ∈ L := fun kt => ⟨(ω kt.1 kt.2).1.2, (ω kt.1 kt.2).2⟩
  have hRv_mem : ∀ kt, Rv kt ∈ U ∧ Rv kt ∈ R := fun kt => ⟨(partner (ω kt.1 kt.2)).1.2, (partner (ω kt.1 kt.2)).2⟩
  have hLv_inj : Function.Injective Lv := by
    intro p₁ p₂ heq
    by_contra hne
    have hU : (ω p₁.1 p₁.2).1 = (ω p₂.1 p₂.2).1 := Subtype.ext heq
    exact hω_col p₁.1 p₂.1 p₁.2 p₂.2 hne (hU ▸ SimpleGraph.Reachable.refl _)
  have hRv_inj : Function.Injective Rv := by
    intro p₁ p₂ heq
    by_contra hne
    have hR_eq : partner (ω p₁.1 p₁.2) = partner (ω p₂.1 p₂.2) := Subtype.ext (Subtype.ext heq)
    have hω_eq : ω p₁.1 p₁.2 = ω p₂.1 p₂.2 := partner.injective hR_eq
    exact hω_col p₁.1 p₂.1 p₁.2 p₂.2 hne (hω_eq ▸ SimpleGraph.Reachable.refl _)
  have hLv_ne_Rv : ∀ p q, Lv p ≠ Rv q := fun p q h =>
    hbip.not_mem_right_of_mem_left (hLv_mem p).2 (h ▸ (hRv_mem q).2)
  let DelList : List (V × V) := pairsAll.map (fun kt => (Lv kt, Rv kt))
  let Add1 : List (V × V) := (List.finRange m).map (fun k => (xEnd k, Lv (k, 0)))
  let Add2 : List (V × V) := (List.finRange m).map (fun k => (yEnd k, Rv (k, Fin.last (3 * τ))))
  let Add3 : List (V × V) := pairsStep.map (fun kt => (Rv (kt.1, kt.2.castSucc), Lv (kt.1, kt.2.succ)))
  let AddList : List (V × V) := Add1 ++ Add2 ++ Add3
  let F_del : SimpleGraph V := delEdgeList F_init DelList
  let F : SimpleGraph V := supEdgeList F_del AddList
  have hDel_adj : ∀ p ∈ DelList, F_init.Adj p.1 p.2 := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨kt, _, rfl⟩
    exact Or.inl ⟨(ω kt.1 kt.2).1.2, (partner (ω kt.1 kt.2)).1.2, hMP (hpart (ω kt.1 kt.2))⟩
  have hDel_pw : DelList.Pairwise (fun p q => p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) := by
    refine List.pairwise_map.mpr (hnodup_pairsAll.imp fun {p q} hne => ?_)
    exact ⟨fun h => hne (hLv_inj h), hLv_ne_Rv p q, (hLv_ne_Rv q p).symm, fun h => hne (hRv_inj h)⟩
  have hF_del_acyc : F_del.IsAcyclic := hF_init_acyc.anti (delEdgeList_le F_init DelList)
  have hF_del_no_UW : ∀ u ∈ U, ∀ w ∈ W, ¬ F_del.Reachable u w := by
    intro u hu w hw hr
    rcases hr.mono (delEdgeList_le F_init DelList) with ⟨p⟩
    have hwU := (disjoint_sup_walk_mem_left hdisjUW p hu).1
    exact Finset.disjoint_left.mp hdisjUW hwU hw
  have hF_del_no_diff : ∀ p q : Fin m × Fin (3 * τ + 1), p ≠ q →
      ¬ F_del.Reachable (Lv p) (Lv q) ∧ ¬ F_del.Reachable (Rv p) (Lv q) ∧
      ¬ F_del.Reachable (Lv p) (Rv q) ∧ ¬ F_del.Reachable (Rv p) (Rv q) := by
    intro p q hne
    have hreach_U : ∀ (a b : U), F_del.Reachable a.1 b.1 → P_base.Reachable a b := by
      intro a b hr
      rcases hr.mono (delEdgeList_le F_init DelList) with ⟨w⟩
      exact (embedGraph_reachable_iff a.2 b.2).mp (disjoint_sup_walk_mem_left hdisjUW w a.2).2
    have hML : ∀ kt : Fin m × Fin (3 * τ + 1),
        P_base.Reachable (ω kt.1 kt.2).1 (partner (ω kt.1 kt.2)).1 :=
      fun kt => (hMP (hpart (ω kt.1 kt.2))).reachable
    refine ⟨fun h => hω_col p.1 q.1 p.2 q.2 hne (hreach_U _ _ h),
            fun h => hω_col p.1 q.1 p.2 q.2 hne ((hML p).trans (hreach_U _ _ h)),
            fun h => hω_col p.1 q.1 p.2 q.2 hne ((hreach_U _ _ h).trans (hML q).symm),
            fun h => hω_col p.1 q.1 p.2 q.2 hne ((hML p).trans ((hreach_U _ _ h).trans (hML q).symm))⟩
  have hF_del_no_same : ∀ kt : Fin m × Fin (3 * τ + 1), ¬ F_del.Reachable (Lv kt) (Rv kt) := by
    intro kt
    have hmem : (Lv kt, Rv kt) ∈ DelList := List.mem_map.mpr ⟨kt, hmem_pairsAll kt, rfl⟩
    exact delEdgeList_not_reachable_mem hF_init_acyc hmem (hDel_adj _ hmem)
  have hAdd_H : ∀ p ∈ AddList, H.Adj p.1 p.2 ∧ p.1 ∈ U ∪ W ∧ p.2 ∈ U ∪ W ∧ ¬ F_del.Adj p.1 p.2 := by
    intro p hp
    simp only [AddList, List.mem_append] at hp
    rcases hp with (h1 | h2) | h3
    · rcases List.mem_map.mp h1 with ⟨k, _, rfl⟩
      refine ⟨by dsimp only [Lv]; rw [(hω_ends k).1]; exact hxa k,
        Finset.mem_union_right U (xPair k).1.2,
        Finset.mem_union_left W (hLv_mem (k, 0)).1, fun hadj => ?_⟩
      exact hF_del_no_UW (Lv (k, 0)) (hLv_mem (k, 0)).1 (xEnd k) (xPair k).1.2 hadj.symm.reachable
    · rcases List.mem_map.mp h2 with ⟨k, _, rfl⟩
      refine ⟨by dsimp only [Rv]; rw [(hω_ends k).2]; exact hyb k,
        Finset.mem_union_right U (yPair k).1.2,
        Finset.mem_union_left W (hRv_mem (k, Fin.last (3 * τ))).1, fun hadj => ?_⟩
      exact hF_del_no_UW (Rv (k, Fin.last (3 * τ))) (hRv_mem _).1 (yEnd k) (yPair k).1.2 hadj.symm.reachable
    · rcases List.mem_map.mp h3 with ⟨kt, _, rfl⟩
      have hJ_adj : J.Adj (partner (ω kt.1 kt.2.castSucc)).1 (ω kt.1 kt.2.succ).1 := hω_adj kt.1 kt.2
      refine ⟨hJ_sub hJ_adj, Finset.mem_union_left W (hRv_mem _).1,
        Finset.mem_union_left W (hLv_mem _).1, fun hadj => ?_⟩
      have hinit : F_init.Adj (Rv (kt.1, kt.2.castSucc)) (Lv (kt.1, kt.2.succ)) :=
        delEdgeList_le F_init DelList hadj
      rcases hinit with hU | hW
      · exact hdisjPJ _ _ ⟨hU.2.2, hJ_adj⟩
      · exact Finset.disjoint_left.mp hdisjUW (hRv_mem _).1 hW.1
  have hAdd_uv : ∀ p ∈ AddList, ∀ q ∈ AddList, ¬ F_del.Reachable p.1 q.2 := by
    intro p hp q hq
    simp only [AddList, List.mem_append] at hp hq
    have hq_in_U : q.2 ∈ U := by
      rcases hq with (h1 | h2) | h3
      · rcases List.mem_map.mp h1 with ⟨k, _, rfl⟩; exact (hLv_mem _).1
      · rcases List.mem_map.mp h2 with ⟨k, _, rfl⟩; exact (hRv_mem _).1
      · rcases List.mem_map.mp h3 with ⟨kt, _, rfl⟩; exact (hLv_mem _).1
    rcases hp with (h1 | h2) | h3
    · rcases List.mem_map.mp h1 with ⟨k, _, rfl⟩
      intro hr; exact hF_del_no_UW q.2 hq_in_U (xEnd k) (xPair k).1.2 hr.symm
    · rcases List.mem_map.mp h2 with ⟨k, _, rfl⟩
      intro hr; exact hF_del_no_UW q.2 hq_in_U (yEnd k) (yPair k).1.2 hr.symm
    · rcases List.mem_map.mp h3 with ⟨kt₁, _, rfl⟩
      rcases hq with (h1 | h2) | h3
      · rcases List.mem_map.mp h1 with ⟨k₂, _, rfl⟩
        by_cases heq : (kt₁.1, kt₁.2.castSucc) = (k₂, 0)
        · rw [heq]; intro hr; exact hF_del_no_same (k₂, 0) hr.symm
        · exact (hF_del_no_diff _ _ heq).2.1
      · rcases List.mem_map.mp h2 with ⟨k₂, _, rfl⟩
        have hne : (kt₁.1, kt₁.2.castSucc) ≠ (k₂, Fin.last (3 * τ)) := by
          intro h
          have h2 := congrArg (fun z : Fin m × Fin (3 * τ + 1) => z.2.1) h
          dsimp only [Fin.val_castSucc, Fin.val_last] at h2
          have := kt₁.2.2; omega
        exact (hF_del_no_diff _ _ hne).2.2.2
      · rcases List.mem_map.mp h3 with ⟨kt₂, _, rfl⟩
        by_cases heq : (kt₁.1, kt₁.2.castSucc) = (kt₂.1, kt₂.2.succ)
        · rw [heq]; intro hr; exact hF_del_no_same _ hr.symm
        · exact (hF_del_no_diff _ _ heq).2.1
  have hAdd_vv : AddList.Pairwise (fun p q => ¬ F_del.Reachable p.2 q.2) := by
    have h1 : Add1.Pairwise (fun p q => ¬ F_del.Reachable p.2 q.2) :=
      List.pairwise_map.mpr ((List.nodup_finRange m).imp fun {k₁ k₂} hne =>
        (hF_del_no_diff (k₁, 0) (k₂, 0) (fun h => hne (Prod.mk.inj h).1)).1)
    have h2 : Add2.Pairwise (fun p q => ¬ F_del.Reachable p.2 q.2) :=
      List.pairwise_map.mpr ((List.nodup_finRange m).imp fun {k₁ k₂} hne =>
        (hF_del_no_diff (k₁, Fin.last (3 * τ)) (k₂, Fin.last (3 * τ)) (fun h => hne (Prod.mk.inj h).1)).2.2.2)
    have h3 : Add3.Pairwise (fun p q => ¬ F_del.Reachable p.2 q.2) :=
      List.pairwise_map.mpr (hnodup_pairsStep.imp fun {p q} hne =>
        (hF_del_no_diff (p.1, p.2.succ) (q.1, q.2.succ) (fun h =>
          hne (Prod.ext (Prod.mk.inj h).1 (Fin.succ_injective _ (Prod.mk.inj h).2)))).1)
    have h12 : ∀ p ∈ Add1, ∀ q ∈ Add2, ¬ F_del.Reachable p.2 q.2 := by
      intro p hp q hq
      rcases List.mem_map.mp hp with ⟨k₁, _, rfl⟩
      rcases List.mem_map.mp hq with ⟨k₂, _, rfl⟩
      have hne : (k₁, (0 : Fin (3 * τ + 1))) ≠ (k₂, Fin.last (3 * τ)) := by
        intro h
        have hv := congrArg (fun z : Fin m × Fin (3 * τ + 1) => z.2.1) h
        dsimp only [Fin.val_zero, Fin.val_last] at hv
        omega
      exact (hF_del_no_diff _ _ hne).2.2.1
    have h13 : ∀ p ∈ Add1, ∀ q ∈ Add3, ¬ F_del.Reachable p.2 q.2 := by
      intro p hp q hq
      rcases List.mem_map.mp hp with ⟨k₁, _, rfl⟩
      rcases List.mem_map.mp hq with ⟨kt₂, _, rfl⟩
      have hne : (k₁, (0 : Fin (3 * τ + 1))) ≠ (kt₂.1, kt₂.2.succ) := by
        intro h
        have hv := congrArg (fun z : Fin m × Fin (3 * τ + 1) => z.2.1) h
        dsimp only [Fin.val_zero, Fin.val_succ] at hv
        omega
      exact (hF_del_no_diff _ _ hne).1
    have h23 : ∀ p ∈ Add2, ∀ q ∈ Add3, ¬ F_del.Reachable p.2 q.2 := by
      intro p hp q hq
      rcases List.mem_map.mp hp with ⟨k₁, _, rfl⟩
      rcases List.mem_map.mp hq with ⟨kt₂, _, rfl⟩
      by_cases heq : (k₁, Fin.last (3 * τ)) = (kt₂.1, kt₂.2.succ)
      · rw [heq]; intro hr; exact hF_del_no_same _ hr.symm
      · exact (hF_del_no_diff _ _ heq).2.1
    refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨h1, h2, h12⟩, h3, ?_⟩
    intro p hp q hq
    rcases List.mem_append.mp hp with hp1 | hp2
    · exact h13 p hp1 q hq
    · exact h23 p hp2 q hq
  have hAdd_pw : AddList.Pairwise (fun p q => p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) := by
    have h11 : Add1.Pairwise (fun p q => p.1 ≠ q.1) :=
      List.pairwise_map.mpr ((List.nodup_finRange m).imp fun {k₁ k₂} hne h =>
        hne (xPair.injective (Subtype.ext (Subtype.ext h))))
    have h22 : Add2.Pairwise (fun p q => p.1 ≠ q.1) :=
      List.pairwise_map.mpr ((List.nodup_finRange m).imp fun {k₁ k₂} hne h =>
        hne (yPair.injective (Subtype.ext (Subtype.ext h))))
    have h33 : Add3.Pairwise (fun p q => p.1 ≠ q.1) :=
      List.pairwise_map.mpr (hnodup_pairsStep.imp fun {p q} hne h =>
        hne (Prod.ext (Prod.mk.inj (hRv_inj h)).1 (Fin.castSucc_injective _ (Prod.mk.inj (hRv_inj h)).2)))
    have h12_1 : ∀ p ∈ Add1, ∀ q ∈ Add2, p.1 ≠ q.1 := by
      intro p hp q hq heq
      rcases List.mem_map.mp hp with ⟨k₁, _, rfl⟩
      rcases List.mem_map.mp hq with ⟨k₂, _, rfl⟩
      dsimp only [xEnd, yEnd] at heq
      exact hbip.not_mem_left_of_mem_right (hx_props k₁).1 (heq ▸ (hy_props k₂).1)
    have h13_1 : ∀ p ∈ Add1, ∀ q ∈ Add3, p.1 ≠ q.1 := by
      intro p hp q hq heq
      rcases List.mem_map.mp hp with ⟨k₁, _, rfl⟩
      rcases List.mem_map.mp hq with ⟨kt₂, _, rfl⟩
      dsimp only [xEnd] at heq
      exact Finset.disjoint_right.mp hdisjUW (xPair k₁).1.2 (heq ▸ (hRv_mem _).1)
    have h23_1 : ∀ p ∈ Add2, ∀ q ∈ Add3, p.1 ≠ q.1 := by
      intro p hp q hq heq
      rcases List.mem_map.mp hp with ⟨k₁, _, rfl⟩
      rcases List.mem_map.mp hq with ⟨kt₂, _, rfl⟩
      dsimp only [yEnd] at heq
      exact Finset.disjoint_right.mp hdisjUW (yPair k₁).1.2 (heq ▸ (hRv_mem _).1)
    have hp1 : AddList.Pairwise (fun p q => p.1 ≠ q.1) := by
      refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨h11, h22, h12_1⟩, h33, ?_⟩
      intro p hp q hq
      rcases List.mem_append.mp hp with hp1 | hp2
      · exact h13_1 p hp1 q hq
      · exact h23_1 p hp2 q hq
    have hp_all : AddList.Pairwise (fun p q =>
        p.1 ≠ q.1 ∧ ¬ F_del.Reachable p.2 q.2) := hp1.and hAdd_vv
    refine List.Pairwise.imp_of_mem (fun {p q} hp hq h => ?_) hp_all
    refine ⟨h.1, ?_, ?_, fun heq => h.2 (heq ▸ SimpleGraph.Reachable.refl _)⟩
    · intro heq; exact hAdd_uv p hp q hq (heq ▸ SimpleGraph.Reachable.refl _)
    · intro heq; exact hAdd_uv q hq p hp (heq.symm ▸ SimpleGraph.Reachable.refl _)
  have hDel_inc : ∀ v : V, (∃ p ∈ DelList, v = p.1 ∨ v = p.2) ↔
      (∃ kt : Fin m × Fin (3 * τ + 1), v = Lv kt ∨ v = Rv kt) := by
    intro v
    constructor
    · rintro ⟨p, hp, hv⟩
      rcases List.mem_map.mp hp with ⟨kt, _, rfl⟩
      exact ⟨kt, hv⟩
    · rintro ⟨kt, hv⟩
      exact ⟨(Lv kt, Rv kt), List.mem_map.mpr ⟨kt, hmem_pairsAll kt, rfl⟩, hv⟩
  have hAdd_inc : ∀ v : V, (∃ p ∈ AddList, v = p.1 ∨ v = p.2) ↔
      (∃ kt : Fin m × Fin (3 * τ + 1), v = Lv kt ∨ v = Rv kt) ∨
      (∃ w : W, F₁.degree w = 1 ∧ v = w.1) := by
    intro v
    constructor
    · rintro ⟨p, hp, hv⟩
      simp only [AddList, List.mem_append] at hp
      rcases hp with (h1 | h2) | h3
      · rcases List.mem_map.mp h1 with ⟨k, _, rfl⟩
        rcases hv with rfl | rfl
        · exact Or.inr ⟨(xPair k).1, (hx_props k).2, rfl⟩
        · exact Or.inl ⟨(k, 0), Or.inl rfl⟩
      · rcases List.mem_map.mp h2 with ⟨k, _, rfl⟩
        rcases hv with rfl | rfl
        · exact Or.inr ⟨(yPair k).1, (hy_props k).2, rfl⟩
        · exact Or.inl ⟨(k, Fin.last (3 * τ)), Or.inr rfl⟩
      · rcases List.mem_map.mp h3 with ⟨kt, _, rfl⟩
        rcases hv with rfl | rfl
        · exact Or.inl ⟨(kt.1, kt.2.castSucc), Or.inr rfl⟩
        · exact Or.inl ⟨(kt.1, kt.2.succ), Or.inl rfl⟩
    · rintro (⟨⟨k, t⟩, rfl | rfl⟩ | ⟨w, hw1, rfl⟩)
      · refine Fin.cases ?_ ?_ t
        · exact ⟨(xEnd k, Lv (k, 0)),
            List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)),
            Or.inr rfl⟩
        · intro s
          exact ⟨(Rv (k, s.castSucc), Lv (k, s.succ)),
            List.mem_append_right _ (List.mem_map.mpr ⟨(k, s), hmem_pairsStep (k, s), rfl⟩),
            Or.inr rfl⟩
      · refine Fin.lastCases ?_ ?_ t
        · exact ⟨(yEnd k, Rv (k, Fin.last (3 * τ))),
            List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)),
            Or.inr rfl⟩
        · intro s
          exact ⟨(Rv (k, s.castSucc), Lv (k, s.succ)),
            List.mem_append_right _ (List.mem_map.mpr ⟨(k, s), hmem_pairsStep (k, s), rfl⟩),
            Or.inl rfl⟩
      · rcases hbip.mem_left_or_right w.1 with hwL | hwR
        · have hwEL : w ∈ EL := Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1⟩, hwL⟩
          let k := yPair.symm ⟨w, hwEL⟩
          have hk : yEnd k = w.1 := congrArg (fun z : EL => z.1.1) (yPair.apply_symm_apply ⟨w, hwEL⟩)
          exact ⟨(yEnd k, Rv (k, Fin.last (3 * τ))),
            List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)),
            Or.inl hk.symm⟩
        · have hwER : w ∈ ER := Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1⟩, hwR⟩
          let k := xPair.symm ⟨w, hwER⟩
          have hk : xEnd k = w.1 := congrArg (fun z : ER => z.1.1) (xPair.apply_symm_apply ⟨w, hwER⟩)
          exact ⟨(xEnd k, Lv (k, 0)),
            List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)),
            Or.inl hk.symm⟩
  have hdeg_F : ∀ v : V,
      F.degree v =
        F_init.degree v - (if ∃ p ∈ DelList, v = p.1 ∨ v = p.2 then 1 else 0) +
          (if ∃ p ∈ AddList, v = p.1 ∨ v = p.2 then 1 else 0) := by
    intro v
    rw [supEdgeList_degree_of_matching F_del AddList
      (fun p hp => ⟨(hAdd_H p hp).1.ne, (hAdd_H p hp).2.2.2⟩) hAdd_pw v,
      delEdgeList_degree_of_matching F_init DelList hDel_adj hDel_pw v]
    convert rfl
  refine ⟨F, inferInstance,
    supEdgeList_le (le_trans (delEdgeList_le F_init DelList) hF_init_le) (fun p hp => (hAdd_H p hp).1),
    ?_, ?_, ?_, ?_,
    isAcyclic_supEdgeList F_del hF_del_acyc AddList hAdd_uv hAdd_vv⟩
  · intro u v hadj
    rw [supEdgeList_adj_iff] at hadj
    rcases hadj with hdel | ⟨p, hp, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩
    · rcases delEdgeList_le F_init DelList hdel with hU | hW
      · exact ⟨Finset.mem_union_left W hU.1, Finset.mem_union_left W hU.2.1⟩
      · exact ⟨Finset.mem_union_right U hW.1, Finset.mem_union_right U hW.2.1⟩
    · exact ⟨(hAdd_H p hp).2.1, (hAdd_H p hp).2.2.1⟩
    · exact ⟨(hAdd_H p hp).2.2.1, (hAdd_H p hp).2.1⟩
  · intro u hu
    rcases Finset.mem_map.mp hu with ⟨x, hx, rfl⟩
    simp only [Function.Embedding.coeFn_mk]
    have hx1 : P_base.degree x = 1 := (Finset.mem_filter.mp hx).2
    have hinit_deg : F_init.degree x.1 = 1 := by
      rw [disjoint_sup_degree_left hdisjUW x.2, hx1]
    have hnotW : ¬ ∃ w : W, F₁.degree w = 1 ∧ x.1 = w.1 := by
      rintro ⟨w, _, heq⟩
      exact Finset.disjoint_left.mp hdisjUW x.2 (heq ▸ w.2)
    rw [hdeg_F x.1, hinit_deg]
    by_cases hinc : ∃ kt : Fin m × Fin (3 * τ + 1), x.1 = Lv kt ∨ x.1 = Rv kt
    · have hD : ∃ p ∈ DelList, x.1 = p.1 ∨ x.1 = p.2 := (hDel_inc x.1).mpr hinc
      have hA : ∃ p ∈ AddList, x.1 = p.1 ∨ x.1 = p.2 := (hAdd_inc x.1).mpr (Or.inl hinc)
      simp [hD, hA]
    · have hD : ¬ ∃ p ∈ DelList, x.1 = p.1 ∨ x.1 = p.2 := fun h => hinc ((hDel_inc x.1).mp h)
      have hA : ¬ ∃ p ∈ AddList, x.1 = p.1 ∨ x.1 = p.2 := by
        intro h; rcases (hAdd_inc x.1).mp h with h1 | h2
        · exact hinc h1
        · exact hnotW h2
      simp [hD, hA]
  · intro u hu
    rw [Finset.mem_sdiff, Finset.mem_union] at hu
    rcases hu with ⟨huU | huW, hu_notP0⟩
    · have hge1 : 1 ≤ P_base.degree ⟨u, huU⟩ := by
        have hsub : M.neighborFinset ⟨u, huU⟩ ⊆ P_base.neighborFinset ⟨u, huU⟩ := by
          intro z hz; exact (SimpleGraph.mem_neighborFinset P_base _ _).mpr
            (hMP ((SimpleGraph.mem_neighborFinset M _ _).mp hz))
        have hc := Finset.card_le_card hsub
        rw [M.card_neighborFinset_eq_degree, P_base.card_neighborFinset_eq_degree, hM_perf] at hc
        exact hc
      have hle2 : P_base.degree ⟨u, huU⟩ ≤ 2 := hP_lin.2 ⟨u, huU⟩
      have hne1 : P_base.degree ⟨u, huU⟩ ≠ 1 := fun h1 =>
        hu_notP0 (Finset.mem_map.mpr ⟨⟨u, huU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩)
      have hinit_deg : F_init.degree u = 2 := by
        rw [disjoint_sup_degree_left hdisjUW huU]; omega
      have hnotW : ¬ ∃ w : W, F₁.degree w = 1 ∧ u = w.1 := by
        rintro ⟨w, _, heq⟩; exact Finset.disjoint_left.mp hdisjUW huU (heq ▸ w.2)
      rw [hdeg_F u, hinit_deg]
      by_cases hinc : ∃ kt : Fin m × Fin (3 * τ + 1), u = Lv kt ∨ u = Rv kt
      · have hD : ∃ p ∈ DelList, u = p.1 ∨ u = p.2 := (hDel_inc u).mpr hinc
        have hA : ∃ p ∈ AddList, u = p.1 ∨ u = p.2 := (hAdd_inc u).mpr (Or.inl hinc)
        simp [hD, hA]
      · have hD : ¬ ∃ p ∈ DelList, u = p.1 ∨ u = p.2 := fun h => hinc ((hDel_inc u).mp h)
        have hA : ¬ ∃ p ∈ AddList, u = p.1 ∨ u = p.2 := by
          intro h; rcases (hAdd_inc u).mp h with h1 | h2
          · exact hinc h1
          · exact hnotW h2
        simp [hD, hA]
    · have hnotU : ¬ ∃ kt : Fin m × Fin (3 * τ + 1), u = Lv kt ∨ u = Rv kt := by
        rintro ⟨kt, rfl | rfl⟩
        · exact Finset.disjoint_left.mp hdisjUW (hLv_mem kt).1 huW
        · exact Finset.disjoint_left.mp hdisjUW (hRv_mem kt).1 huW
      have hD : ¬ ∃ p ∈ DelList, u = p.1 ∨ u = p.2 := fun h => hnotU ((hDel_inc u).mp h)
      have hinit_deg : F_init.degree u = F₁.degree ⟨u, huW⟩ := disjoint_sup_degree_right hdisjUW huW
      have hle2 : F₁.degree ⟨u, huW⟩ ≤ 2 := hF₁_lin.2 ⟨u, huW⟩
      have hne0 : F₁.degree ⟨u, huW⟩ ≠ 0 := hF₁_deg0 ⟨u, huW⟩
      rw [hdeg_F u, hinit_deg]
      by_cases hd1 : F₁.degree ⟨u, huW⟩ = 1
      · have hA : ∃ p ∈ AddList, u = p.1 ∨ u = p.2 := (hAdd_inc u).mpr (Or.inr ⟨⟨u, huW⟩, hd1, rfl⟩)
        simp [hD, hA, hd1]
      · have hA : ¬ ∃ p ∈ AddList, u = p.1 ∨ u = p.2 := by
          intro h; rcases (hAdd_inc u).mp h with h1 | ⟨w, hw1, heq⟩
          · exact hnotU h1
          · have hweq : (⟨u, huW⟩ : W) = w := Subtype.ext heq
            exact hd1 (hweq ▸ hw1)
        simp only [hD, hA, ↓reduceIte, Nat.sub_zero, Nat.add_zero]
        omega
  · intro u hu
    have hinit_deg : F_init.degree u = 0 := disjoint_sup_degree_other hu
    have hnotD : ¬ ∃ p ∈ DelList, u = p.1 ∨ u = p.2 := by
      intro h; rcases (hDel_inc u).mp h with ⟨kt, rfl | rfl⟩
      · exact hu (Finset.mem_union_left W (hLv_mem kt).1)
      · exact hu (Finset.mem_union_left W (hRv_mem kt).1)
    have hnotA : ¬ ∃ p ∈ AddList, u = p.1 ∨ u = p.2 := by
      intro h; rcases (hAdd_inc u).mp h with ⟨kt, rfl | rfl⟩ | ⟨w, _, rfl⟩
      · exact hu (Finset.mem_union_left W (hLv_mem kt).1)
      · exact hu (Finset.mem_union_left W (hRv_mem kt).1)
      · exact hu (Finset.mem_union_right U w.2)
    rw [hdeg_F u, hinit_deg]
    simp [hnotD, hnotA]

private lemma isDoublyStochastic_fintype_cast {α : Type*} (i₁ i₂ : Fintype α)
    {Q : Matrix α α ℝ} (h : @IsDoublyStochastic α i₁ Q) :
    @IsDoublyStochastic α i₂ Q := by
  cases Subsingleton.elim i₁ i₂
  exact h

private lemma mixing_fintype_cast {α : Type*} (i₁ i₂ : Fintype α) [DecidableEq α]
    (Q : Matrix α α ℝ) (τ : ℕ)
    (h : letI := i₁; ∀ t : ℕ, τ ≤ t → ∀ i j : α,
      (1 / 2 : ℝ) * (1 / (Fintype.card α : ℝ)) ≤ (Q ^ t) i j ∧
      (Q ^ t) i j ≤ (3 / 2 : ℝ) * (1 / (Fintype.card α : ℝ))) :
    letI := i₂; ∀ t : ℕ, τ ≤ t → ∀ i j : α,
      (1 / 2 : ℝ) * (1 / (Fintype.card α : ℝ)) ≤ (Q ^ t) i j ∧
      (Q ^ t) i j ≤ (3 / 2 : ℝ) * (1 / (Fintype.card α : ℝ)) := by
  cases Subsingleton.elim i₁ i₂
  exact h

/-- **Section 8, Lemma 8.2 (Alternating connections attaching `W` to `U` with exact end set `P₀`)**,
completely formalized modulo Lemma 8.1 (`Spec.Prop_Lemma81`). -/
theorem lemma82_of_lemma81 (h81 : Spec.Prop_Lemma81) : Spec.Prop_Lemma82 := by
  intro c_J C_J C_P hcJ hcJC hCP
  rcases h81 with ⟨d₀_81, _, h81_body⟩
  refine ⟨max (max (max d₀_81 16) (2 ^ 40)) (Nat.ceil ((3 / (2 * c_J)) ^ (10 : ℕ))),
    le_trans (le_max_right d₀_81 16) (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro d hd
  have hd_81 : d₀_81 ≤ d :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hd
  have hd16 : 16 ≤ d :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hd
  have hd240 : 2 ^ 40 ≤ d :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hd
  have hd_cJ : (3 / (2 * c_J)) ^ (10 : ℕ) ≤ (d : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hd)
  rcases h81_body d hd_81 with ⟨M_g_81, T₀_81, hMg81_pos, _, h81_main⟩
  let c_spec : ℝ := min (1 / 2) (1 / (6 * C_P))
  have hc_spec_pos : 0 < c_spec := lt_min (by norm_num) (by positivity)
  have hc_spec_le : c_spec ≤ 1 / 2 := min_le_left _ _
  let C_tau : ℝ := 2 / c_spec
  have hC_tau_ge : 4 ≤ C_tau := by
    have h1 : (2 : ℝ) / (1 / 2) ≤ 2 / c_spec :=
      div_le_div_of_nonneg_left (by norm_num) hc_spec_pos hc_spec_le
    linarith only [h1]
  refine ⟨max M_g_81 (5 * 10 ^ 8), max (max T₀_81 1000) (96 * (3 * C_tau + 4) ^ 2),
    lt_of_lt_of_le hMg81_pos (le_max_left _ _),
    le_trans (by norm_num) (le_trans (le_max_right T₀_81 1000) (le_max_left _ _)), ?_⟩
  intro T hT V _ _ _ H _ L R _ _ U W M P_base J _ _ _ D_J F_W _ A₁ A₂
    hbip hcardV hgirth _ hBH hUne hdisjUW hWbal hN_U
    hMP hP_sub hJ_sub hdisjPJ hM_perf hP_lin hP_comp hP_int
    hDJ_lo _ hPJ hBJ hW_deg hFW_sub hFW_lin hFW_deg0 hFW_ends hA1 hA2
  -- Handle `W = ∅` directly by embedding `P_base`
  by_cases hW_empty : W = ∅
  · subst hW_empty
    refine ⟨embedGraph U P_base, inferInstance,
      embedGraph_le hP_sub, ?_, ?_, ?_, ?_, embedGraph_isAcyclic hP_lin.1⟩
    · intro u v hadj
      have hm := embedGraph_adj_mem hadj
      exact ⟨Finset.mem_union_left ∅ hm.1, Finset.mem_union_left ∅ hm.2⟩
    · intro u hu
      rcases Finset.mem_map.mp hu with ⟨x, hx, rfl⟩
      simp only [Function.Embedding.coeFn_mk]
      rw [embedGraph_degree_mem x.2]
      exact (Finset.mem_filter.mp hx).2
    · intro u hu
      rw [Finset.mem_sdiff, Finset.union_empty] at hu
      rw [embedGraph_degree_mem hu.1]
      have hle2 : P_base.degree ⟨u, hu.1⟩ ≤ 2 := hP_lin.2 ⟨u, hu.1⟩
      have hge1 : 1 ≤ P_base.degree ⟨u, hu.1⟩ := by
        have hsub : M.neighborFinset ⟨u, hu.1⟩ ⊆ P_base.neighborFinset ⟨u, hu.1⟩ := by
          intro z hz; exact (SimpleGraph.mem_neighborFinset P_base _ _).mpr
            (hMP ((SimpleGraph.mem_neighborFinset M _ _).mp hz))
        have hc := Finset.card_le_card hsub
        rw [M.card_neighborFinset_eq_degree, P_base.card_neighborFinset_eq_degree, hM_perf] at hc
        exact hc
      have hne1 : P_base.degree ⟨u, hu.1⟩ ≠ 1 := by
        intro h1
        exact hu.2 (Finset.mem_map.mpr ⟨⟨u, hu.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩)
      omega
    · intro u hu
      rw [Finset.union_empty] at hu
      exact embedGraph_degree_notMem hu
  -- Now assume `W.Nonempty`
  have hW_ne : W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hW_empty
  have hT_81 : T₀_81 ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT_1000 : (1000 : ℝ) ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT_quad : 96 * (3 * C_tau + 4) ^ 2 ≤ T := le_trans (le_max_right _ _) hT
  have hT2 : (2 : ℝ) ≤ T := by linarith only [hT_1000]
  obtain ⟨hℓ_pos, hK_pos, hℓ_le_τ, hg40_ceil, hnum_lll⟩ :=
    lemma82_numeric_bounds hd16 hC_tau_ge (le_max_right M_g_81 _) hT_1000 hT_quad
  set ℓ : ℕ := Spec.sec6_ell d T
  set K : ℕ := Spec.sec6_K d T
  set τ : ℕ := Nat.ceil (C_tau * T ^ 3)
  have hgirth_40 : Spec.girthGt H (40 * ℓ + 2) := fun u c hc =>
    lt_of_le_of_lt hg40_ceil (hgirth u c hc)
  have hgirth_81 : Spec.girthGt H (Nat.ceil (M_g_81 * Real.log T)) := by
    intro u c hc
    have hlog_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith only [hT2])
    have hle : Nat.ceil (M_g_81 * Real.log T) ≤ Nat.ceil (max M_g_81 (5 * 10 ^ 8) * Real.log T) :=
      Nat.ceil_le.mpr (le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_nn)
        (Nat.le_ceil _))
    exact lt_of_le_of_lt hle (hgirth u c hc)
  have hH_deg : ∀ v : V, H.degree v ≤ 2 * d := by
    intro v
    have herr_nn : (0 : ℝ) ≤ (d : ℝ) ^ (-(1 / 40 : ℝ)) := by positivity
    have herr_half : (d : ℝ) ^ (-(1 / 40 : ℝ)) ≤ 1 / 2 := deg_err_le_half hd240
    have hdb := (hBH.degree_bounds hbip herr_nn (by linarith only [herr_half]) v).2
    have hle : (d : ℝ) / (1 - (d : ℝ) ^ (-(1 / 40 : ℝ))) ≤ 2 * (d : ℝ) := by
      rw [div_le_iff₀ (by linarith only [herr_half])]
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      have := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ 1 - (d : ℝ) ^ (-(1 / 40 : ℝ)) by
        linarith only [herr_half]) (show (0 : ℝ) ≤ 2 * (d : ℝ) by linarith only [hd_nn])
      linarith only [this]
    exact_mod_cast le_trans hdb hle
  have hRel_deg : ∀ x : V,
      (Finset.univ.filter (fun y => RelD H P_base ℓ x y)).card ≤ (Spec.sec6_K d T) ^ 2000 := by
    intro x
    have hB1 : 1 ≤ K ^ 9 := Nat.one_le_pow 9 K hK_pos
    have h1 := RelD_degree_le (ℓ := ℓ) H P_base (by omega : 1 ≤ d) hB1 hH_deg (fun u => by
      convert hP_comp u using 2
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]) x
    have hpow : (K ^ 9) ^ 2 = K ^ 18 := by rw [← pow_mul]
    rw [hpow] at h1
    have h3_10_le : 3 ^ 10 ≤ 2 ^ 40 := by
      calc
        3 ^ 10 ≤ (2 ^ 2) ^ 10 := Nat.pow_le_pow_left (by decide) 10
        _ = 2 ^ 20 := by rw [← pow_mul]
        _ ≤ 2 ^ 40 := Nat.pow_le_pow_right (by decide) (by decide)
    have hd310 : 3 ^ 10 ≤ d := le_trans h3_10_le hd240
    have h1' : (Finset.univ.filter (fun y => RelD H P_base ℓ x y)).card ≤
        (3 * d) ^ (12 * Spec.sec6_ell d T) * (Spec.sec6_K d T) ^ 18 := h1
    exact le_trans h1' (rel_deg_arith hd310)
  obtain ⟨F₁, _, hF₁_sub, hF₁_lin, hF₁_deg0, hF₁_sep⟩ :=
    h81_main T hT_81 H L R W F_W A₁ A₂ (RelD H P_base ℓ)
      hbip hcardV hgirth_81 hBH hW_ne hW_deg hFW_sub hFW_lin hFW_ends hFW_deg0 hA1 hA2
      (RelD_refl H P_base ℓ) (fun _ _ h => RelD_symm H P_base ℓ h) hRel_deg
  have hbip_F₁ : BipartiteParts F₁ (Spec.induceLeft L W) (Spec.induceRight R W) :=
    (hbip.induce (W : Set V)).mono hF₁_sub
  let EL : Finset W := (Spec.endSet F₁).filter (fun w : W => w.1 ∈ L)
  let ER : Finset W := (Spec.endSet F₁).filter (fun w : W => w.1 ∈ R)
  have hcard_E : EL.card = ER.card :=
    bipartite_linearForest_balanced_ends hbip_F₁ hWbal hF₁_lin.2 hF₁_deg0
  let m : ℕ := ER.card
  let xPair : Fin m ≃ ER := (Finset.equivFinOfCardEq (show ER.card = m from rfl)).symm
  let yPair : Fin m ≃ EL := (Finset.equivFinOfCardEq hcard_E).symm
  have hbip_U : BipartiteParts (Spec.induceFinset H U) (Spec.induceLeft L U) (Spec.induceRight R U) :=
    hbip.induce (U : Set V)
  have hbip_M : BipartiteParts M (Spec.induceLeft L U) (Spec.induceRight R U) :=
    hbip_U.mono (le_trans hMP hP_sub)
  have hbip_J : BipartiteParts J (Spec.induceLeft L U) (Spec.induceRight R U) :=
    hbip_U.mono hJ_sub
  let partner := matchingPartnerEquiv hbip_M hM_perf
  have hpart : ∀ u : {u : U // u.1 ∈ L}, M.Adj u.1 (partner u).1 :=
    matchingPartnerEquiv_adj hbip_M hM_perf
  have hUL_ne : Nonempty {u : U // u.1 ∈ L} := by
    rcases hUne with ⟨u₀, hu₀⟩
    rcases hbip.mem_left_or_right u₀ with hL | hR
    · exact ⟨⟨⟨u₀, hu₀⟩, hL⟩⟩
    · exact ⟨partner.symm ⟨⟨u₀, hu₀⟩, hR⟩⟩
  have hUL_card_le : (Fintype.card {u : U // u.1 ∈ L} : ℝ) ≤ Real.exp T := by
    have hinj : Function.Injective (fun u : {u : U // u.1 ∈ L} => u.1.1) :=
      fun a b h => Subtype.ext (Subtype.ext h)
    exact le_trans (by exact_mod_cast Fintype.card_le_of_injective _ hinj) hcardV
  obtain ⟨w, hw0, hwb, hwL, hwR⟩ := exists_hoffman_weights_J hbip_J hBJ
  have hDJ_pos : 0 < D_J := lt_of_lt_of_le (by positivity) hDJ_lo
  let Q : Matrix {u : U // u.1 ∈ L} {u : U // u.1 ∈ L} ℝ := fun i j => w j (partner i) / D_J
  have hQ_ds : IsDoublyStochastic Q := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      by_cases hadj : J.Adj j.1 (partner i).1
      · have := (hwb j (partner i) hadj).1; exact div_nonneg (by linarith only [this]) (le_of_lt hDJ_pos)
      · simp [Q, hw0 j (partner i) hadj]
    · intro i
      simp only [Q, ← Finset.sum_div, hwR (partner i), div_self (ne_of_gt hDJ_pos)]
    · intro j
      simp only [Q, ← Finset.sum_div]
      rw [Equiv.sum_comp partner (fun v => w j v), hwL j, div_self (ne_of_gt hDJ_pos)]
  have hQ_supp : ∀ i j, Q i j ≠ 0 → J.Adj (partner i).1 j.1 := by
    intro i j hne
    by_contra hnadj
    have h0 : w j (partner i) = 0 := hw0 j (partner i) (fun h => hnadj h.symm)
    exact hne (by simp [Q, h0])
  have hQ_le : ∀ i j, Q i j ≤ (3 / (2 * c_J)) / (d : ℝ) := by
    intro i j
    have hw_hi : w j (partner i) ≤ 3 / 2 := by
      by_cases hadj : J.Adj j.1 (partner i).1
      · exact (hwb j (partner i) hadj).2
      · rw [hw0 j (partner i) hadj]; norm_num
    have h1 : w j (partner i) / D_J ≤ (3 / 2 : ℝ) / (c_J * (d : ℝ)) := by
      calc
        w j (partner i) / D_J ≤ (3 / 2 : ℝ) / D_J :=
          div_le_div_of_nonneg_right hw_hi (le_of_lt hDJ_pos)
        _ ≤ (3 / 2 : ℝ) / (c_J * (d : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hDJ_lo
    have h2 : (3 / 2 : ℝ) / (c_J * (d : ℝ)) = (3 / (2 * c_J)) / (d : ℝ) := by
      field_simp [ne_of_gt hcJ, (show (d : ℝ) ≠ 0 by positivity)]
    linarith only [h1, h2]
  have hJ_deg_lo : ∀ x : U, (2 / 3 : ℝ) * D_J ≤ (J.degree x : ℝ) := by
    intro x
    have h := (hBJ.degree_bounds hbip_J (by norm_num) (by norm_num) x).1
    have hrew : D_J / (1 + 1 / 2 : ℝ) = (2 / 3 : ℝ) * D_J := by ring
    linarith only [h, hrew]
  have hQ_contr : ∀ f : {u : U // u.1 ∈ L} → ℝ, ∑ i, f i = 0 →
      ∑ i, (Q.mulVec f i) ^ 2 ≤ (1 - c_spec / T ^ 2) ^ 2 * ∑ j, (f j) ^ 2 :=
    fun f hf => matchingWalk_l2_contraction hbip_J partner w hDJ_pos hCP hT2 hw0
      (fun u v huv => (hwb u v huv).1) hwL hwR hPJ hJ_deg_lo f hf
  have h62 : ∀ t : ℕ, τ ≤ t → ∀ i j : {u : U // u.1 ∈ L},
      (1 / 2 : ℝ) * (1 / (Fintype.card {u : U // u.1 ∈ L} : ℝ)) ≤ (Q ^ t) i j ∧
      (Q ^ t) i j ≤ (3 / 2 : ℝ) * (1 / (Fintype.card {u : U // u.1 ∈ L} : ℝ)) :=
    fun t ht i j => matchingWalk_mixing_62 Q hQ_ds hCP hT2 hUL_card_le hQ_contr ht i j
  let instC : Fintype {u : U // u.1 ∈ L} :=
    @Subtype.fintype U (fun u => u.1 ∈ L) (fun a => Classical.propDecidable (a.1 ∈ L))
      (Finset.Subtype.fintype U)
  have hQ_ds_C := isDoublyStochastic_fintype_cast _ instC hQ_ds
  have h62_C := mixing_fintype_cast _ instC Q τ h62
  have hβ_bound := matchingWalk_pow_le_K90 hMP hP_sub hJ_sub hdisjPJ partner hpart Q hQ_ds_C hQ_supp
      (by positivity) hQ_le (q_step_pow_le_K90 hcJ (by omega) hd_cJ) hgirth_40
  have hcol_card : ∀ i : {u : U // u.1 ∈ L},
      (Finset.univ.filter (fun j : {u : U // u.1 ∈ L} => P_base.Reachable i.1 j.1)).card ≤ K ^ 9 := by
    intro i
    have hinj : Function.Injective (fun j : {u : U // u.1 ∈ L} => j.1) := Subtype.val_injective
    have hsub : (Finset.univ.filter (fun j : {u : U // u.1 ∈ L} => P_base.Reachable i.1 j.1)).image
        Subtype.val ⊆ Finset.univ.filter (fun y : U => P_base.Reachable i.1 y) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    calc
      (Finset.univ.filter (fun j : {u : U // u.1 ∈ L} => P_base.Reachable i.1 j.1)).card
          = ((Finset.univ.filter (fun j : {u : U // u.1 ∈ L} => P_base.Reachable i.1 j.1)).image
              Subtype.val).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (Finset.univ.filter (fun y : U => P_base.Reachable i.1 y)).card := Finset.card_le_card hsub
      _ ≤ K ^ 9 := hP_comp i.1
  let xEnd : Fin m → V := fun k => (xPair k).1.1
  let yEnd : Fin m → V := fun k => (yPair k).1.1
  have hx_props : ∀ k : Fin m, (xPair k).1.1 ∈ R ∧ F₁.degree (xPair k).1 = 1 := by
    intro k
    have h := (xPair k).2
    simp only [ER, Spec.endSet, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact ⟨h.2, h.1⟩
  have hy_props : ∀ k : Fin m, (yPair k).1.1 ∈ L ∧ F₁.degree (yPair k).1 = 1 := by
    intro k
    have h := (yPair k).2
    simp only [EL, Spec.endSet, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact ⟨h.2, h.1⟩
  have hex_a : ∀ k : Fin m, ∃ u : {u : U // u.1 ∈ L}, H.Adj (xEnd k) u.1.1 := by
    intro k
    have hnotU : xEnd k ∉ U := Finset.disjoint_right.mp hdisjUW (xPair k).1.2
    obtain ⟨y, hyU, hxy⟩ := hN_U (xEnd k) hnotU
    exact ⟨⟨⟨y, hyU⟩, hbip.adj_mem_left_of_mem_right hxy (hx_props k).1⟩, hxy⟩
  have hex_b : ∀ k : Fin m, ∃ u : {u : U // u.1 ∈ L}, H.Adj (yEnd k) (partner u).1.1 := by
    intro k
    have hnotU : yEnd k ∉ U := Finset.disjoint_right.mp hdisjUW (yPair k).1.2
    obtain ⟨z, hzU, hyz⟩ := hN_U (yEnd k) hnotU
    have hzR : z ∈ R := hbip.adj_mem_right_of_mem_left hyz (hy_props k).1
    refine ⟨partner.symm ⟨⟨z, hzU⟩, hzR⟩, ?_⟩
    simpa [Equiv.apply_symm_apply] using hyz
  let a : Fin m → {u : U // u.1 ∈ L} := fun k => Classical.choose (hex_a k)
  let b : Fin m → {u : U // u.1 ∈ L} := fun k => Classical.choose (hex_b k)
  have hxa : ∀ k, H.Adj (xEnd k) (a k).1.1 := fun k => Classical.choose_spec (hex_a k)
  have hyb : ∀ k, H.Adj (yEnd k) (partner (b k)).1.1 := fun k => Classical.choose_spec (hex_b k)
  have hD_xx : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (DSet H P_base ℓ (xEnd k₁)) (DSet H P_base ℓ (xEnd k₂)) := by
    intro k₁ k₂ hne
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
    have hneW : (xPair k₁).1 ≠ (xPair k₂).1 := fun h => hne (xPair.injective (Subtype.ext h))
    exact hF₁_sep (xPair k₁).1 (xPair k₂).1 hneW (hx_props k₁).2 (hx_props k₂).2
  have hD_yy : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (DSet H P_base ℓ (yEnd k₁)) (DSet H P_base ℓ (yEnd k₂)) := by
    intro k₁ k₂ hne
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
    have hneW : (yPair k₁).1 ≠ (yPair k₂).1 := fun h => hne (yPair.injective (Subtype.ext h))
    exact hF₁_sep (yPair k₁).1 (yPair k₂).1 hneW (hy_props k₁).2 (hy_props k₂).2
  have hD_xy : ∀ k₁ k₂, Disjoint (DSet H P_base ℓ (xEnd k₁)) (DSet H P_base ℓ (yEnd k₂)) := by
    intro k₁ k₂
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
    have hneW : (xPair k₁).1 ≠ (yPair k₂).1 := fun h =>
      hbip.not_mem_left_of_mem_right (hx_props k₁).1 (congrArg Subtype.val h ▸ (hy_props k₂).1)
    exact hF₁_sep (xPair k₁).1 (yPair k₂).1 hneW (hx_props k₁).2 (hy_props k₂).2
  obtain ⟨ω, hω_ends, hω_adj, hω_col⟩ :=
    exists_color_disjoint_bridges hMP hP_sub hJ_sub partner hpart Q hQ_ds_C hQ_supp
      hℓ_pos hℓ_le_τ (by positivity) hβ_bound
      (fun i => by
        convert hcol_card i using 2
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      h62_C
      (fun k hk γ hv t₁ t₂ hlt =>
        valid_short_walk_distinct_colors hMP hP_sub hJ_sub hdisjPJ partner hpart
          hgirth_40 hP_int hk γ hv hlt)
      xEnd yEnd a b hxa hyb hD_xx hD_yy hD_xy hnum_lll
  exact lemma82_exchange hbip hdisjUW hMP hP_sub hJ_sub hdisjPJ hM_perf hP_lin
    hF₁_sub hF₁_lin hF₁_deg0 partner hpart (le_trans hℓ_pos hℓ_le_τ)
    xPair yPair a b hxa hyb ω hω_ends hω_adj hω_col

end Conjectures.Erdos.P585
