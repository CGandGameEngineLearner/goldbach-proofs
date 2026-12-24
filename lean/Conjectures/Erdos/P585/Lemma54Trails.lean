import Mathlib
import Conjectures.Erdos.P585.K44
import Conjectures.Erdos.P585.Spec
import Conjectures.Erdos.P585.ProbFoundations
import Conjectures.Erdos.P585.SpectralFoundations
import Conjectures.Erdos.P585.SpectralProjections
import Conjectures.Erdos.P585.SpectralBridge
import Conjectures.Erdos.P585.Sec45Blocks
import Conjectures.Erdos.P585.Sec45Trails

/-!
# Deterministic Combinatorics and Trail-Signing Package for Section 5 Lemma 5.4

Supporting module for `Lemma54.lean` providing:
1. Product-space disjoint-support joint-distribution factorization
   (`pi_prob_forall_eq_of_disjoint_supp`).
2. `BlockPartition` bridges to `Sec45Blocks` and `Sec45Trails`.
3. Tree-traversal counting of connected disjoint vertex pairs (`connected_disjoint_pairs_card_le54`).
4. Small-set `5r`-degeneracy bilinear discrepancy bound (`small_set_discrepancy54`) and
   `(4.1)` + `(4.2)` uniform local Dirichlet energy bound (`local_dirichlet_bound_42`).
5. Packaged trail signing space (`TrailSigning54`, `exists_trail_signing54`) derived from
   `Sec45Trails.block_preserving_trail_decomposition`.
-/

namespace Conjectures.Erdos.P585

open scoped BigOperators
open SimpleGraph

/-! ## Section 1: Product-Space Independence and BlockPartition Bridges -/

/-- On a finite product probability space `FinProbSpace.pi Q`, functions depending on
pairwise-disjoint coordinate sets have factorizing joint distribution. -/
theorem pi_prob_forall_eq_of_disjoint_supp {κ ι α : Type*}
    [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    (Q : κ → FinProbSpace Bool)
    (S : Finset ι)
    (X : ι → (κ → Bool) → α)
    (supp : ι → Finset κ)
    (hsupp : ∀ j ∈ S, ∀ ω₁ ω₂ : κ → Bool,
      (∀ t ∈ supp j, ω₁ t = ω₂ t) → X j ω₁ = X j ω₂)
    (hdisj : ∀ j₁ ∈ S, ∀ j₂ ∈ S, j₁ ≠ j₂ → Disjoint (supp j₁) (supp j₂))
    (v : ι → α) :
    letI := Classical.decEq α
    (FinProbSpace.pi Q).prob (Finset.univ.filter (fun ω : κ → Bool => ∀ j ∈ S, X j ω = v j)) =
      ∏ j ∈ S, (FinProbSpace.pi Q).prob (Finset.univ.filter (fun ω : κ → Bool => X j ω = v j)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [FinProbSpace.prob_univ]
  | insert a s ha ih =>
    have hdisj_a : Disjoint (supp a) (s.biUnion supp) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hdisj a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj)
        (fun heq => ha (heq ▸ hj))
    have hEq_inter :
        Finset.univ.filter (fun ω : κ → Bool => ∀ j ∈ insert a s, X j ω = v j) =
          Finset.univ.filter (fun ω : κ → Bool => X a ω = v a) ∩
          Finset.univ.filter (fun ω : κ → Bool => ∀ j ∈ s, X j ω = v j) := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter, Finset.mem_insert]
      constructor
      · intro h
        exact ⟨h a (Or.inl rfl), fun j hj => h j (Or.inr hj)⟩
      · rintro ⟨ha', hs'⟩ j (rfl | hj)
        · exact ha'
        · exact hs' j hj
    rw [hEq_inter, Finset.prod_insert ha]
    have hsplit := FinProbSpace.pi_prob_inter_of_disjoint_support Q hdisj_a
      (E := Finset.univ.filter (fun ω : κ → Bool => X a ω = v a))
      (F := Finset.univ.filter (fun ω : κ → Bool => ∀ j ∈ s, X j ω = v j))
      (fun ω₁ ω₂ h => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hsupp a (Finset.mem_insert_self a s) ω₁ ω₂ h])
      (fun ω₁ ω₂ h => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine forall₂_congr fun j hj => ?_
        rw [hsupp j (Finset.mem_insert_of_mem hj) ω₁ ω₂
          (fun t ht => h t (Finset.mem_biUnion.mpr ⟨j, hj, ht⟩))])
    rw [hsplit]
    congr 1
    exact ih
      (fun j hj => hsupp j (Finset.mem_insert_of_mem hj))
      (fun j₁ hj₁ j₂ hj₂ hne =>
        hdisj j₁ (Finset.mem_insert_of_mem hj₁) j₂ (Finset.mem_insert_of_mem hj₂) hne)

/-- Bridge from `BlockPartition H L R r` to the `Finset`-indexed block function
`blockOfBP54 H bp y x = (H.neighborFinset y).filter (bp.sameBlock y x)`. -/
noncomputable def blockOfBP54 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {L R : Set V} {r : ℕ} (bp : BlockPartition H L R r) (y x : V) : Finset V := by
  classical
  exact (H.neighborFinset y).filter (fun z => bp.sameBlock y x z)

lemma blockOfBP54_eq_iff {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {L R : Set V} {r : ℕ} (bp : BlockPartition H L R r)
    {y x₁ x₂ : V} (hx₁ : H.Adj y x₁) :
    blockOfBP54 H bp y x₁ = blockOfBP54 H bp y x₂ ↔ bp.sameBlock y x₁ x₂ := by
  classical
  constructor
  · intro heq
    have hmem : x₁ ∈ blockOfBP54 H bp y x₁ := by
      simp [blockOfBP54, hx₁, bp.refl]
    rw [heq] at hmem
    have h2 : bp.sameBlock y x₂ x₁ := by
      simpa [blockOfBP54] using (Finset.mem_filter.mp hmem).2
    exact bp.symm y x₂ x₁ h2
  · intro hsame
    ext z
    simp only [blockOfBP54, Finset.mem_filter]
    exact ⟨fun ⟨hz, h1⟩ => ⟨hz, bp.trans y x₂ x₁ z (bp.symm y x₁ x₂ hsame) h1⟩,
           fun ⟨hz, h2⟩ => ⟨hz, bp.trans y x₁ x₂ z hsame h2⟩⟩

lemma blockOfBP54_size_le {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {L R : Set V} [DecidablePred (· ∈ R)] {r : ℕ} (bp : BlockPartition H L R r) :
    ∀ y ∈ Finset.univ.filter (· ∈ R), ∀ b : Finset V,
      ((H.neighborFinset y).filter (fun x => blockOfBP54 H bp y x = b)).card ≤ r := by
  classical
  intro y hy b
  have hyR : y ∈ R := (Finset.mem_filter.mp hy).2
  let S := (H.neighborFinset y).filter (fun x => blockOfBP54 H bp y x = b)
  rcases S.eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
  · simp [S, hemp]
  · have hx₀_adj : H.Adj y x₀ :=
      (SimpleGraph.mem_neighborFinset H y x₀).mp (Finset.mem_filter.mp hx₀).1
    have hx₀_eq : blockOfBP54 H bp y x₀ = b := (Finset.mem_filter.mp hx₀).2
    have hsub : (S : Set V) ⊆ {z : V | H.Adj y z ∧ bp.sameBlock y x₀ z} := by
      intro z hz
      have hzf := Finset.mem_filter.mp (Finset.mem_coe.mp hz)
      have hz_adj : H.Adj y z := (SimpleGraph.mem_neighborFinset H y z).mp hzf.1
      have hbeq : blockOfBP54 H bp y x₀ = blockOfBP54 H bp y z := hx₀_eq.trans hzf.2.symm
      exact ⟨hz_adj, (blockOfBP54_eq_iff H bp hx₀_adj).mp hbeq⟩
    calc S.card = (S : Set V).ncard := (Set.ncard_coe_finset S).symm
      _ ≤ {z : V | H.Adj y z ∧ bp.sameBlock y x₀ z}.ncard :=
          Set.ncard_le_ncard hsub (bp.block_finite y hyR x₀ hx₀_adj)
      _ ≤ r := bp.block_size_le y hyR x₀ hx₀_adj

private lemma walk_last_edge_mem {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v), 1 ≤ p.length → s(p.getVert (p.length - 1), v) ∈ p.edges
  | _, _, .nil, h => by simp at h
  | u, _, .cons h .nil, _ => by simp
  | u, v, .cons h (.cons h' r), _ => by
    have hlen : 1 ≤ (SimpleGraph.Walk.cons h' r).length := by simp
    have ih := walk_last_edge_mem (SimpleGraph.Walk.cons h' r) hlen
    have hget : (SimpleGraph.Walk.cons h (.cons h' r)).getVert
        ((SimpleGraph.Walk.cons h (.cons h' r)).length - 1) =
        (SimpleGraph.Walk.cons h' r).getVert ((SimpleGraph.Walk.cons h' r).length - 1) := by
      have hsub : (SimpleGraph.Walk.cons h (.cons h' r)).length - 1 =
          ((SimpleGraph.Walk.cons h' r).length - 1) + 1 := by simp
      rw [hsub, SimpleGraph.Walk.getVert_cons_succ]
    rw [hget]
    exact List.mem_cons_of_mem _ ih

private lemma walk_cycle_first_last_edges {V : Type*} {G : SimpleGraph V}
    {y : V} (c : G.Walk y y) (hc : c.IsCycle) :
    s(y, c.getVert 1) ∈ c.edges ∧ s(y, c.getVert (c.length - 1)) ∈ c.edges := by
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  constructor
  · cases c with
    | nil => exact absurd rfl hc.ne_nil
    | @cons _ w _ h r => simp
  · have hlast := walk_last_edge_mem c (by omega)
    simpa [Sym2.eq_swap] using hlast

lemma blockCycleCond_of_bp54 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {L R : Set V} [DecidablePred (· ∈ R)] {r g₀ : ℕ}
    (bp : BlockPartition H L R r) (hcyc : bp.SatisfiesCycleCond g₀) :
    BlockCycleCond H (Finset.univ.filter (· ∈ R)) (blockOfBP54 H bp) g₀ := by
  intro y hy c hc hlen
  have hyR : y ∈ R := (Finset.mem_filter.mp hy).2
  obtain ⟨he1, he2⟩ := walk_cycle_first_last_edges c hc
  have hsame : bp.sameBlock y (c.getVert 1) (c.getVert (c.length - 1)) :=
    hcyc y c hc hlen y hyR (c.getVert 1) (c.getVert (c.length - 1)) he1 he2
  have hadj1 : H.Adj y (c.getVert 1) := c.adj_of_mem_edges he1
  exact (blockOfBP54_eq_iff H bp hadj1).mpr hsame

/-! ## Section 2: Tree-Traversal Counting of Connected Disjoint Subsets -/

/-- Lift a walk in `H.induce A` whose vertices all lie in `B` to a walk in `H.induce B`. -/
private def walkLiftInduce54 {V : Type*} {H : SimpleGraph V} {A B : Set V} :
    ∀ {u v : A} (q : (H.induce A).Walk u v) (hmem : ∀ z ∈ q.support, z.1 ∈ B),
      (H.induce B).Walk ⟨u.1, hmem u (SimpleGraph.Walk.start_mem_support q)⟩
        ⟨v.1, hmem v (SimpleGraph.Walk.end_mem_support q)⟩
  | _, _, .nil, _ => .nil
  | x, _, @SimpleGraph.Walk.cons _ _ _ y _ hadj q', hmem =>
    .cons
      (show (H.induce B).Adj
        ⟨x.1, hmem x (SimpleGraph.Walk.start_mem_support (.cons hadj q'))⟩
        ⟨y.1, hmem y (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support q'))⟩
        from hadj)
      (walkLiftInduce54 q' (fun z hz => hmem z (List.mem_cons_of_mem _ hz)))

/-- Every nonempty connected induced subset `W` of a graph `H`, rooted at any `r ∈ W`,
admits a closed walk in `H` of length `2 * (W.card - 1)` whose vertex support is `W`. -/
private lemma exists_spanning_closed_walk54 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (W : Finset V) (hconn : (H.induce (W : Set V)).Connected)
    (r : V) (hr : r ∈ W) :
    ∃ p : H.Walk r r, p.length = 2 * (W.card - 1) ∧ ∀ v : V, v ∈ p.support ↔ v ∈ W := by
  classical
  induction hn : W.card using Nat.strong_induction_on generalizing W r with
  | _ n ih =>
    by_cases hcard1 : W.card = 1
    · have hW : W = {r} := Finset.card_eq_one.mp hcard1 |>.elim fun x hx => by
        subst hx
        have := Finset.mem_singleton.mp hr
        subst this
        rfl
      refine ⟨SimpleGraph.Walk.nil, by simp; omega, fun v => ?_⟩
      simp [hW]
    · have hcard2 : 2 ≤ W.card := by
        have hpos : 0 < W.card := Finset.card_pos.mpr ⟨r, hr⟩
        omega
      let W' : Finset V := W.erase r
      let G' : SimpleGraph W' := H.induce (W' : Set V)
      let comps : Finset G'.ConnectedComponent := Finset.univ
      let Cset : G'.ConnectedComponent → Finset V := fun c =>
        W'.filter (fun v => ∃ hv : v ∈ W', G'.connectedComponentMk ⟨v, hv⟩ = c)
      have hC_sub : ∀ c : G'.ConnectedComponent, Cset c ⊆ W' := fun c => Finset.filter_subset _ _
      have hC_ne : ∀ c : G'.ConnectedComponent, (Cset c).Nonempty := by
        intro c
        obtain ⟨⟨v, hv⟩, rfl⟩ := Quot.exists_rep c
        exact ⟨v, Finset.mem_filter.mpr ⟨hv, hv, rfl⟩⟩
      have hC_card_lt : ∀ c : G'.ConnectedComponent, (Cset c).card < n := by
        intro c
        rw [← hn]
        calc (Cset c).card ≤ W'.card := Finset.card_le_card (hC_sub c)
          _ < W.card := Finset.card_erase_lt_of_mem hr
      have hC_conn : ∀ c : G'.ConnectedComponent, (H.induce (Cset c : Set V)).Connected := by
        intro c
        have hneC : Nonempty (Cset c) := Finset.Nonempty.coe_sort (hC_ne c)
        refine ⟨fun u v => ?_⟩
        have hu := Finset.mem_filter.mp u.2
        have hv := Finset.mem_filter.mp v.2
        obtain ⟨hu', hcu⟩ := hu.2
        obtain ⟨hv', hcv⟩ := hv.2
        obtain ⟨q⟩ := SimpleGraph.ConnectedComponent.exact (hcu.trans hcv.symm)
        have hq_mem : ∀ z ∈ q.support, z.1 ∈ (Cset c : Set V) := by
          intro z hz
          refine Finset.mem_filter.mpr ⟨z.2, z.2, ?_⟩
          have hz_reach : G'.Reachable ⟨u.1, hu'⟩ z := ⟨q.takeUntil z hz⟩
          rw [← hcu]
          exact (SimpleGraph.ConnectedComponent.eq.mpr hz_reach).symm
        exact ⟨walkLiftInduce54 q hq_mem⟩
      have hC_nbr : ∀ c : G'.ConnectedComponent, ∃ u ∈ Cset c, H.Adj r u := by
        intro c
        obtain ⟨v0, hv0⟩ := hC_ne c
        have hv0W' : v0 ∈ W' := hC_sub c hv0
        have hv0W : v0 ∈ W := Finset.mem_of_mem_erase hv0W'
        obtain ⟨p⟩ := hconn ⟨r, hr⟩ ⟨v0, hv0W⟩
        have hne_rv : (⟨r, hr⟩ : W) ≠ ⟨v0, hv0W⟩ := by
          intro h
          exact (Finset.mem_erase.mp hv0W').1 (congrArg Subtype.val h).symm
        let q := p.toPath
        cases hq1 : q.1 with
        | nil =>
          exfalso
          exact hne_rv rfl
        | @cons x y z hxy q' =>
          have hnod := q.2.support_nodup
          rw [hq1, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnod
          have hr_not_q' : (⟨r, hr⟩ : W) ∉ q'.support := hnod.1
          have hq'_mem : ∀ w ∈ q'.support, w.1 ∈ (W' : Set V) := by
            intro w hw
            have hw_ne : w.1 ≠ r := by
              intro hwr
              apply hr_not_q'
              have : w = ⟨r, hr⟩ := Subtype.ext hwr
              rwa [← this]
            exact Finset.mem_erase.mpr ⟨hw_ne, w.2⟩
          have hyW' : y.1 ∈ W' := hq'_mem y (SimpleGraph.Walk.start_mem_support q')
          have hreach : G'.Reachable ⟨y.1, hyW'⟩ ⟨v0, hv0W'⟩ :=
            ⟨walkLiftInduce54 q' hq'_mem⟩
          have hcy : G'.connectedComponentMk ⟨y.1, hyW'⟩ = c := by
            obtain ⟨_, hcv0⟩ := (Finset.mem_filter.mp hv0).2
            rw [← hcv0]
            exact SimpleGraph.ConnectedComponent.eq.mpr hreach
          exact ⟨y.1, Finset.mem_filter.mpr ⟨hyW', hyW', hcy⟩, hxy⟩
      have hexc_ex : ∀ c : G'.ConnectedComponent,
          ∃ q : H.Walk r r, q.length = 2 * (Cset c).card ∧
            ∀ v : V, v ∈ q.support ↔ v = r ∨ v ∈ Cset c := by
        intro c
        obtain ⟨u, huC, hru⟩ := hC_nbr c
        obtain ⟨pu, hpu_len, hpu_supp⟩ := ih (Cset c).card (hC_card_lt c) (Cset c) (hC_conn c) u huC rfl
        let q : H.Walk r r :=
          (SimpleGraph.Walk.cons hru pu).append (SimpleGraph.Walk.cons hru.symm SimpleGraph.Walk.nil)
        refine ⟨q, ?_, ?_⟩
        · have hpos : 1 ≤ (Cset c).card := Finset.card_pos.mpr ⟨u, huC⟩
          simp only [q, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
            SimpleGraph.Walk.length_nil, hpu_len]
          omega
        · intro v
          simp only [q, SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_cons,
            SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false, hpu_supp]
          constructor
          · rintro ((rfl | hv) | (rfl | rfl))
            · exact Or.inl rfl
            · exact Or.inr hv
            · exact Or.inr huC
            · exact Or.inl rfl
          · rintro (rfl | hv)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr hv)
      choose exc hexc_len hexc_supp using hexc_ex
      have hconcat : ∀ S : Finset G'.ConnectedComponent,
          ∃ q : H.Walk r r, q.length = 2 * ∑ c ∈ S, (Cset c).card ∧
            ∀ v : V, v ∈ q.support ↔ v = r ∨ ∃ c ∈ S, v ∈ Cset c := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
          exact ⟨SimpleGraph.Walk.nil, by simp, fun v => by simp⟩
        | insert c s hc ihs =>
          obtain ⟨qs, hqs_len, hqs_supp⟩ := ihs
          refine ⟨(exc c).append qs, ?_, ?_⟩
          · rw [SimpleGraph.Walk.length_append, hexc_len c, hqs_len, Finset.sum_insert hc]
            ring
          · intro v
            rw [SimpleGraph.Walk.mem_support_append_iff, hexc_supp c, hqs_supp]
            constructor
            · rintro ((rfl | hv) | (rfl | ⟨c', hc', hv⟩))
              · exact Or.inl rfl
              · exact Or.inr ⟨c, Finset.mem_insert_self c s, hv⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨c', Finset.mem_insert_of_mem hc', hv⟩
            · rintro (rfl | ⟨c', hc', hv⟩)
              · exact Or.inl (Or.inl rfl)
              · rcases Finset.mem_insert.mp hc' with rfl | hc's
                · exact Or.inl (Or.inr hv)
                · exact Or.inr (Or.inr ⟨c', hc's, hv⟩)
      obtain ⟨p, hp_len, hp_supp⟩ := hconcat comps
      have hsum_card : ∑ c ∈ comps, (Cset c).card = W.card - 1 := by
        have hpart : comps.biUnion Cset = W' := by
          ext v
          simp only [comps, Finset.mem_biUnion, Finset.mem_univ, true_and, Cset, Finset.mem_filter]
          constructor
          · rintro ⟨_, hv, _⟩; exact hv
          · intro hv; exact ⟨G'.connectedComponentMk ⟨v, hv⟩, hv, hv, rfl⟩
        have hdisj : (comps : Set G'.ConnectedComponent).PairwiseDisjoint Cset := by
          intro c₁ _ c₂ _ hne
          show Disjoint (Cset c₁) (Cset c₂)
          rw [Finset.disjoint_left]
          intro v hv₁ hv₂
          obtain ⟨_, _, h1⟩ := Finset.mem_filter.mp hv₁
          obtain ⟨_, _, h2⟩ := Finset.mem_filter.mp hv₂
          exact hne (h1.symm.trans h2)
        rw [← Finset.card_biUnion hdisj, hpart]
        exact Finset.card_erase_of_mem hr
      refine ⟨p, by rw [hp_len, hsum_card, hn], fun v => ?_⟩
      rw [hp_supp v]
      constructor
      · rintro (rfl | ⟨c, _, hv⟩)
        · exact hr
        · exact Finset.mem_of_mem_erase (hC_sub c hv)
      · intro hv
        by_cases hvr : v = r
        · exact Or.inl hvr
        · have hv' : v ∈ W' := Finset.mem_erase.mpr ⟨hvr, hv⟩
          exact Or.inr ⟨G'.connectedComponentMk ⟨v, hv'⟩, Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨hv', hv', rfl⟩⟩

/-- Decode a vertex-walk trace of length `L` from a starting vertex and local step table. -/
private def traceWalk54 {V : Type*} [DecidableEq V] {Δ : ℕ}
    (step : V → Fin Δ → V) : ∀ (L : ℕ), V → (Fin L → Fin Δ) → Finset V
  | 0, r, _ => {r}
  | L + 1, r, code => insert r (traceWalk54 step L (step r (code 0)) (fun i => code i.succ))

/-- Encode a walk of length `L` into `V × (Fin L → Fin Delta)` via local neighbor indices. -/
private lemma walk_code_surjective54 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {Δ : ℕ} (hdeg : ∀ v : V, H.degree v ≤ Δ) :
    ∀ L : ℕ, ∃ dec : V × (Fin L → Fin Δ) → Finset V,
      ∀ (r : V) (p : H.Walk r r), p.length = L →
        ∃ code : Fin L → Fin Δ, dec (r, code) = p.support.toFinset := by
  classical
  have hidx_ex : ∀ v : V, ∃ idx : H.neighborFinset v → Fin Δ, Function.Injective idx := by
    intro v
    have hle : Fintype.card (H.neighborFinset v) ≤ Fintype.card (Fin Δ) := by
      rw [Fintype.card_coe, SimpleGraph.card_neighborFinset_eq_degree, Fintype.card_fin]
      exact hdeg v
    exact Function.Embedding.nonempty_of_card_le hle |>.elim fun e => ⟨e, e.injective⟩
  choose idx hidx_inj using hidx_ex
  let step : V → Fin Δ → V := fun v c =>
    if h : ∃ u : H.neighborFinset v, idx v u = c then (Classical.choose h).1 else v
  have hstep_eq : ∀ {v u : V} (hvu : H.Adj v u),
      step v (idx v ⟨u, (SimpleGraph.mem_neighborFinset H v u).mpr hvu⟩) = u := by
    intro v u hvu
    let u' : H.neighborFinset v := ⟨u, (SimpleGraph.mem_neighborFinset H v u).mpr hvu⟩
    have hex : ∃ w : H.neighborFinset v, idx v w = idx v u' := ⟨u', rfl⟩
    change (if h : ∃ w : H.neighborFinset v, idx v w = idx v u' then (Classical.choose h).1 else v) = u
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact congrArg Subtype.val (hidx_inj v (Classical.choose_spec hex))
  intro L
  refine ⟨fun p => traceWalk54 step L p.1 p.2, ?_⟩
  suffices hgen : ∀ (L : ℕ) (u w : V) (p : H.Walk u w), p.length = L →
      ∃ code : Fin L → Fin Δ, traceWalk54 step L u code = p.support.toFinset by
    intro r p hp
    exact hgen L r r p hp
  intro L
  induction L with
  | zero =>
    intro u w p hp
    cases p with
    | nil => exact ⟨Fin.elim0, by simp [traceWalk54]⟩
    | cons _ _ => simp at hp
  | succ L ih =>
    intro u w p hp
    cases p with
    | nil => simp at hp
    | @cons _ v _ huv q =>
      have hqlen : q.length = L := by simpa using hp
      obtain ⟨code', hcode'⟩ := ih v w q hqlen
      let c0 : Fin Δ := idx u ⟨v, (SimpleGraph.mem_neighborFinset H u v).mpr huv⟩
      let code : Fin (L + 1) → Fin Δ := Fin.cons (α := fun _ => Fin Δ) c0 code'
      refine ⟨code, ?_⟩
      change insert u (traceWalk54 step L (step u (code 0)) (fun i => code i.succ)) = _
      have h0 : code 0 = c0 := rfl
      have hsucc : (fun i : Fin L => code i.succ) = code' := rfl
      rw [h0, hstep_eq huv, hsucc, hcode', SimpleGraph.Walk.support_cons, List.toFinset_cons]

/-- Tree-traversal counting of connected induced subsets of size `s >= 1` in a graph of
maximum degree at most `Delta`: at most `|V| * Delta^(2 * (s - 1))`. -/
private lemma connected_subsets_tree_card_le54 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {Δ : ℕ} (hdeg : ∀ v : V, H.degree v ≤ Δ)
    {s : ℕ} (hs : 1 ≤ s) :
    (Finset.univ.filter (fun W : Finset V =>
      W.card = s ∧ (H.induce (W : Set V)).Connected)).card ≤
      Fintype.card V * Δ ^ (2 * (s - 1)) := by
  classical
  obtain ⟨dec, hdec⟩ := walk_code_surjective54 H hdeg (2 * (s - 1))
  let F : Finset (Finset V) :=
    Finset.univ.filter (fun W : Finset V => W.card = s ∧ (H.induce (W : Set V)).Connected)
  have hsub : F ⊆ (Finset.univ : Finset (V × (Fin (2 * (s - 1)) → Fin Δ))).image dec := by
    intro W hW
    obtain ⟨hcard, hconn⟩ := (Finset.mem_filter.mp hW).2
    have hne : W.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨r, hr⟩ := hne
    obtain ⟨p, hplen, hpsupp⟩ := exists_spanning_closed_walk54 H W hconn r hr
    rw [hcard] at hplen
    obtain ⟨code, hcode⟩ := hdec r p hplen
    refine Finset.mem_image.mpr ⟨(r, code), Finset.mem_univ _, ?_⟩
    rw [hcode]
    ext v
    simp [hpsupp]
  calc F.card ≤ ((Finset.univ : Finset (V × (Fin (2 * (s - 1)) → Fin Δ))).image dec).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (V × (Fin (2 * (s - 1)) → Fin Δ))).card := Finset.card_image_le
    _ = Fintype.card V * Δ ^ (2 * (s - 1)) := by simp

/-- Tree-traversal counting of disjoint pairs `(U, W)` with `|U| + |W| = s >= 1` and
`H[U ∪ W]` connected: at most `|V| * Delta^(2 * (s - 1)) * 2^s`. -/
theorem connected_disjoint_pairs_card_le54 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    {Δ : ℕ} (hdeg : ∀ v : V, H.degree v ≤ Δ)
    {s : ℕ} (hs : 1 ≤ s) :
    letI := Classical.decPred (fun p : Finset V × Finset V =>
      Disjoint p.1 p.2 ∧ p.1.card + p.2.card = s ∧
        (H.induce ((p.1 ∪ p.2 : Finset V) : Set V)).Connected)
    (Finset.univ.filter (fun p : Finset V × Finset V =>
      Disjoint p.1 p.2 ∧ p.1.card + p.2.card = s ∧
        (H.induce ((p.1 ∪ p.2 : Finset V) : Set V)).Connected)).card ≤
      Fintype.card V * Δ ^ (2 * (s - 1)) * 2 ^ s := by
  classical
  let ConnS : Finset (Finset V) :=
    Finset.univ.filter (fun W : Finset V => W.card = s ∧ (H.induce (W : Set V)).Connected)
  let Pairs : Finset (Finset V × Finset V) :=
    Finset.univ.filter (fun p : Finset V × Finset V =>
      Disjoint p.1 p.2 ∧ p.1.card + p.2.card = s ∧
        (H.induce ((p.1 ∪ p.2 : Finset V) : Set V)).Connected)
  have hsub : Pairs ⊆ ConnS.biUnion (fun W => W.powerset.image (fun U => (U, W \ U))) := by
    intro p hp
    obtain ⟨hdisj, hcard, hconn⟩ := (Finset.mem_filter.mp hp).2
    have hWcard : (p.1 ∪ p.2).card = s := by
      rw [Finset.card_union_of_disjoint hdisj, hcard]
    refine Finset.mem_biUnion.mpr ⟨p.1 ∪ p.2,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hWcard, hconn⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨p.1, Finset.mem_powerset.mpr Finset.subset_union_left, ?_⟩
    ext1
    · rfl
    · simp only [Finset.union_sdiff_cancel_left hdisj]
  have hPairs_eq :
      @Finset.filter (Finset V × Finset V)
        (fun p => Disjoint p.1 p.2 ∧ p.1.card + p.2.card = s ∧
          (H.induce ((p.1 ∪ p.2 : Finset V) : Set V)).Connected)
        (Classical.decPred _) Finset.univ = Pairs := by
    ext p; simp [Pairs]
  rw [hPairs_eq]
  calc Pairs.card
      ≤ (ConnS.biUnion (fun W => W.powerset.image (fun U => (U, W \ U)))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ W ∈ ConnS, (W.powerset.image (fun U => (U, W \ U))).card := Finset.card_biUnion_le
    _ ≤ ∑ W ∈ ConnS, W.powerset.card := Finset.sum_le_sum fun W _ => Finset.card_image_le
    _ = ∑ W ∈ ConnS, 2 ^ s := by
        refine Finset.sum_congr rfl fun W hW => ?_
        rw [Finset.card_powerset, (Finset.mem_filter.mp hW).2.1]
    _ = ConnS.card * 2 ^ s := by simp
    _ ≤ Fintype.card V * Δ ^ (2 * (s - 1)) * 2 ^ s :=
        Nat.mul_le_mul_right _ (connected_subsets_tree_card_le54 H hdeg hs)

/-! ## Section 3: `5r`-Degeneracy Discrepancy and `(4.1)` + `(4.2)` Local Energy Bound -/

/-- Any subset `W` whose nonempty subsets all have a vertex of induced degree `< k` admits
an asymmetric orientation of all edges inside `W` with outdegree at most `k`. -/
private lemma exists_orientation_of_degenerate54 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (k : ℕ)
    (W : Finset V)
    (hdeg : ∀ S : Finset V, S ⊆ W → S.Nonempty → ∃ v ∈ S, inducedDeg H S v < k) :
    ∃ (orient : V → V → Prop) (_ : DecidableRel orient),
      (∀ u v, orient u v → u ∈ W ∧ v ∈ W ∧ H.Adj u v) ∧
      (∀ u v, orient u v → ¬ orient v u) ∧
      (∀ u ∈ W, ∀ v ∈ W, H.Adj u v → orient u v ∨ orient v u) ∧
      (∀ u ∈ W, (W.filter (fun v => orient u v)).card ≤ k) := by
  classical
  induction hn : W.card using Nat.strong_induction_on generalizing W with
  | _ n ih =>
    rcases W.eq_empty_or_nonempty with rfl | hWne
    · refine ⟨fun _ _ => False, inferInstance, ?_, ?_, ?_, ?_⟩ <;> simp
    · obtain ⟨v0, hv0W, hv0deg⟩ := hdeg W Finset.Subset.rfl hWne
      let W' : Finset V := W.erase v0
      have hW'_lt : W'.card < n := by
        rw [← hn]; exact Finset.card_erase_lt_of_mem hv0W
      obtain ⟨ori', _, hori'_mem, hori'_asym, hori'_comp, hori'_out⟩ :=
        ih W'.card hW'_lt W'
          (fun S hSW' hSne => hdeg S (Finset.Subset.trans hSW' (Finset.erase_subset v0 W)) hSne) rfl
      let ori : V → V → Prop := fun u v =>
        ori' u v ∨ (u = v0 ∧ v ∈ W' ∧ H.Adj v0 v)
      refine ⟨ori, inferInstance, ?_, ?_, ?_, ?_⟩
      · intro u v huv
        rcases huv with h1 | ⟨rfl, hvW', hadj⟩
        · obtain ⟨hu', hv', hadj⟩ := hori'_mem u v h1
          exact ⟨Finset.mem_of_mem_erase hu', Finset.mem_of_mem_erase hv', hadj⟩
        · exact ⟨hv0W, Finset.mem_of_mem_erase hvW', hadj⟩
      · intro u v huv hvu
        rcases huv with h1 | ⟨rfl, hvW', _⟩
        · rcases hvu with h2 | ⟨rfl, huW', _⟩
          · exact hori'_asym u v h1 h2
          · exact (Finset.mem_erase.mp (hori'_mem u v h1).2.1).1 rfl
        · rcases hvu with h2 | ⟨rfl, huW', _⟩
          · exact (Finset.mem_erase.mp (hori'_mem v u h2).2.1).1 rfl
          · exact (Finset.mem_erase.mp hvW').1 rfl
      · intro u hu v hv hadj
        by_cases huv0 : u = v0
        · subst huv0
          have hv_ne : v ≠ u := hadj.ne'
          exact Or.inl (Or.inr ⟨rfl, Finset.mem_erase.mpr ⟨hv_ne, hv⟩, hadj⟩)
        · by_cases hvv0 : v = v0
          · subst hvv0
            exact Or.inr (Or.inr ⟨rfl, Finset.mem_erase.mpr ⟨huv0, hu⟩, hadj.symm⟩)
          · rcases hori'_comp u (Finset.mem_erase.mpr ⟨huv0, hu⟩)
              v (Finset.mem_erase.mpr ⟨hvv0, hv⟩) hadj with h | h
            · exact Or.inl (Or.inl h)
            · exact Or.inr (Or.inl h)
      · intro u hu
        by_cases huv0 : u = v0
        · subst huv0
          have hsub : W.filter (fun v => ori u v) ⊆ H.neighborFinset u ∩ W := by
            intro v hv
            have hvf := (Finset.mem_filter.mp hv).2
            rcases hvf with h1 | ⟨_, hvW', hadj⟩
            · exact False.elim ((Finset.mem_erase.mp (hori'_mem u v h1).1).1 rfl)
            · exact Finset.mem_inter.mpr
                ⟨(SimpleGraph.mem_neighborFinset H u v).mpr hadj, Finset.mem_of_mem_erase hvW'⟩
          have hle := Finset.card_le_card hsub
          unfold inducedDeg at hv0deg
          omega
        · have huW' : u ∈ W' := Finset.mem_erase.mpr ⟨huv0, hu⟩
          have hsub : W.filter (fun v => ori u v) ⊆ W'.filter (fun v => ori' u v) := by
            intro v hv
            have hvf := (Finset.mem_filter.mp hv).2
            rcases hvf with h1 | ⟨hEq, _, _⟩
            · exact Finset.mem_filter.mpr ⟨(hori'_mem u v h1).2.1, h1⟩
            · exact False.elim (huv0 hEq)
          exact le_trans (Finset.card_le_card hsub) (hori'_out u huW')

/-- Small-set discrepancy bound (p. 8 of `2612.05410v1`): for any signing `A` supported on
edges of `H` with `|A u v| <= 1`, and disjoint `U, W` with `|U| + |W| < (5/2)^R0`
(`2 * R0 + 1 <= g0`), `|∑_{u ∈ U} ∑_{v ∈ W} A u v| <= 10 * √(r * D) * √(|U| * |W|)`. -/
theorem small_set_discrepancy54 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    {r g₀ R₀ : ℕ} (hr : 1 ≤ r) (hR₀ : 2 * R₀ + 1 ≤ g₀)
    (bp : BlockPartition H L R r) (hcyc : bp.SatisfiesCycleCond g₀)
    {D : ℝ} (hD : 0 ≤ D) (hdeg : ∀ x : V, (H.degree x : ℝ) ≤ 4 * D)
    (A : V → V → ℝ) (hA_supp : ∀ u v, ¬ H.Adj u v → A u v = 0)
    (hA_le : ∀ u v, |A u v| ≤ 1)
    (U W : Finset V) (hdisj : Disjoint U W)
    (hsmall : ((U.card + W.card : ℕ) : ℝ) < (5 / 2 : ℝ) ^ R₀) :
    |∑ u ∈ U, ∑ v ∈ W, A u v| ≤
      10 * Real.sqrt ((r : ℝ) * D) * Real.sqrt ((U.card : ℝ) * (W.card : ℝ)) := by
  classical
  let Lf : Finset V := Finset.univ.filter (· ∈ L)
  let Rf : Finset V := Finset.univ.filter (· ∈ R)
  have hLR_disj : Disjoint Lf Rf := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    exact Set.disjoint_left.mp bp.bipartite.disjoint
      (Finset.mem_filter.mp hxL).2 (Finset.mem_filter.mp hxR).2
  have hbip : ∀ u v, H.Adj u v → (u ∈ Lf ∧ v ∈ Rf) ∨ (u ∈ Rf ∧ v ∈ Lf) := by
    intro u v huv
    rcases bp.bipartite.edges_between huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
    · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
  have hblk_size := blockOfBP54_size_le H bp
  have hblk_cyc := blockCycleCond_of_bp54 H bp hcyc
  let S_all : Finset V := U ∪ W
  have hS_card : S_all.card = U.card + W.card := Finset.card_union_of_disjoint hdisj
  obtain ⟨ori, _, hori_mem, hori_asym, hori_comp, hori_out⟩ :=
    exists_orientation_of_degenerate54 H (5 * r) S_all (fun S hS hSne => by
      have hS_lt : (S.card : ℝ) < (5 / 2 : ℝ) ^ R₀ := by
        have hle : (S.card : ℝ) ≤ (S_all.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hS)
        rw [hS_card] at hle
        linarith
      exact bfs_ball_growth_and_degeneracy H Lf Rf hLR_disj hbip (blockOfBP54 H bp)
        hr hblk_size hblk_cyc hR₀ S hSne hS_lt)
  let M₁ : V → V → ℝ := fun u v => if ori u v then A u v else 0
  let M₂ : V → V → ℝ := fun u v => if ori v u then A u v else 0
  have hsplit : ∀ u ∈ U, ∀ v ∈ W, A u v = M₁ u v + M₂ u v := by
    intro u hu v hv
    by_cases hadj : H.Adj u v
    · rcases hori_comp u (Finset.mem_union_left W hu) v (Finset.mem_union_right U hv) hadj with
        h1 | h2
      · have hnot : ¬ ori v u := hori_asym u v h1
        simp [M₁, M₂, h1, hnot]
      · have hnot : ¬ ori u v := fun h1 => hori_asym u v h1 h2
        simp [M₁, M₂, h2, hnot]
    · have h1 : ¬ ori u v := fun h => hadj (hori_mem u v h).2.2
      have h2 : ¬ ori v u := fun h => hadj (hori_mem v u h).2.2.symm
      simp [M₁, M₂, h1, h2, hA_supp u v hadj]
  have hrow1 : ∀ u : V, ∑ v : V, |M₁ u v| ≤ 5 * (r : ℝ) := by
    intro u
    by_cases hu : u ∈ S_all
    · have hrew : ∀ v : V, |M₁ u v| = if ori u v then |A u v| else 0 := fun v => by
        by_cases h : ori u v <;> simp [M₁, h]
      calc ∑ v : V, |M₁ u v|
          = ∑ v ∈ Finset.univ.filter (fun v => ori u v), |A u v| := by
            simp_rw [hrew, Finset.sum_filter]
        _ ≤ ∑ _v ∈ Finset.univ.filter (fun v => ori u v), (1 : ℝ) :=
            Finset.sum_le_sum fun v _ => hA_le u v
        _ = ((Finset.univ.filter (fun v => ori u v)).card : ℝ) := by simp
        _ ≤ ((S_all.filter (fun v => ori u v)).card : ℝ) := by
            refine Nat.cast_le.mpr (Finset.card_le_card fun v hv => ?_)
            have h := (Finset.mem_filter.mp hv).2
            exact Finset.mem_filter.mpr ⟨(hori_mem u v h).2.1, h⟩
        _ ≤ 5 * (r : ℝ) := by exact_mod_cast hori_out u hu
    · have hzero : ∀ v, M₁ u v = 0 := fun v => by
        have hnot : ¬ ori u v := fun h => hu (hori_mem u v h).1
        simp [M₁, hnot]
      simp [hzero]
  have hcol1 : ∀ v : V, ∑ u : V, |M₁ u v| ≤ 4 * D := by
    intro v
    calc ∑ u : V, |M₁ u v|
        ≤ ∑ u : V, if H.Adj v u then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun u _ => ?_
          by_cases h : ori u v
          · have hadj : H.Adj v u := (hori_mem u v h).2.2.symm
            simp [M₁, h, hadj, hA_le u v]
          · simp [M₁, h]; split_ifs <;> norm_num
      _ = (H.degree v : ℝ) := by
          rw [← Finset.sum_filter]
          have hfilt : Finset.univ.filter (fun u => H.Adj v u) = H.neighborFinset v := by
            ext u; simp [SimpleGraph.mem_neighborFinset]
          rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one,
            SimpleGraph.card_neighborFinset_eq_degree]
      _ ≤ 4 * D := hdeg v
  have hrow2 : ∀ u : V, ∑ v : V, |M₂ u v| ≤ 4 * D := by
    intro u
    calc ∑ v : V, |M₂ u v|
        ≤ ∑ v : V, if H.Adj u v then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun v _ => ?_
          by_cases h : ori v u
          · have hadj : H.Adj u v := (hori_mem v u h).2.2.symm
            simp [M₂, h, hadj, hA_le u v]
          · simp [M₂, h]; split_ifs <;> norm_num
      _ = (H.degree u : ℝ) := by
          rw [← Finset.sum_filter]
          have hfilt : Finset.univ.filter (fun v => H.Adj u v) = H.neighborFinset u := by
            ext v; simp [SimpleGraph.mem_neighborFinset]
          rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one,
            SimpleGraph.card_neighborFinset_eq_degree]
      _ ≤ 4 * D := hdeg u
  have hcol2 : ∀ v : V, ∑ u : V, |M₂ u v| ≤ 5 * (r : ℝ) := by
    intro v
    by_cases hv : v ∈ S_all
    · have hrew : ∀ u : V, |M₂ u v| = if ori v u then |A u v| else 0 := fun u => by
        by_cases h : ori v u <;> simp [M₂, h]
      calc ∑ u : V, |M₂ u v|
          = ∑ u ∈ Finset.univ.filter (fun u => ori v u), |A u v| := by
            simp_rw [hrew, Finset.sum_filter]
        _ ≤ ∑ _u ∈ Finset.univ.filter (fun u => ori v u), (1 : ℝ) :=
            Finset.sum_le_sum fun u _ => hA_le u v
        _ = ((Finset.univ.filter (fun u => ori v u)).card : ℝ) := by simp
        _ ≤ ((S_all.filter (fun u => ori v u)).card : ℝ) := by
            refine Nat.cast_le.mpr (Finset.card_le_card fun u hu => ?_)
            have h := (Finset.mem_filter.mp hu).2
            exact Finset.mem_filter.mpr ⟨(hori_mem v u h).2.1, h⟩
        _ ≤ 5 * (r : ℝ) := by exact_mod_cast hori_out v hv
    · have hzero : ∀ u, M₂ u v = 0 := fun u => by
        have hnot : ¬ ori v u := fun h => hv (hori_mem v u h).1
        simp [M₂, hnot]
      simp [hzero]
  let xU : V → ℝ := fun u => if u ∈ U then 1 else 0
  let yW : V → ℝ := fun v => if v ∈ W then 1 else 0
  have hxU_sq : ∑ u : V, (xU u) ^ 2 = (U.card : ℝ) := by
    have h1 : ∀ u : V, (xU u) ^ 2 = if u ∈ U then (1 : ℝ) else 0 := fun u => by
      by_cases hu : u ∈ U <;> simp [xU, hu]
    simp_rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp
  have hyW_sq : ∑ v : V, (yW v) ^ 2 = (W.card : ℝ) := by
    have h1 : ∀ v : V, (yW v) ^ 2 = if v ∈ W then (1 : ℝ) else 0 := fun v => by
      by_cases hv : v ∈ W <;> simp [yW, hv]
    simp_rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp
  have hsum_eq : ∀ M : V → V → ℝ,
      ∑ u ∈ U, ∑ v ∈ W, M u v = ∑ u : V, ∑ v : V, xU u * M u v * yW v := by
    intro M
    have h1 : ∀ u : V, ∑ v : V, xU u * M u v * yW v =
        if u ∈ U then ∑ v ∈ W, M u v else 0 := by
      intro u
      by_cases hu : u ∈ U
      · simp only [hu, ↓reduceIte, xU, one_mul]
        have h2 : ∀ v : V, M u v * yW v = if v ∈ W then M u v else 0 := fun v => by
          by_cases hv : v ∈ W <;> simp [yW, hv]
        simp_rw [h2, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      · simp [xU, hu]
    simp_rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hs1 := schur_test_bilinear M₁ (by positivity) (by positivity) hrow1 hcol1 xU yW
  have hs2 := schur_test_bilinear M₂ (by positivity) (by positivity) hrow2 hcol2 xU yW
  rw [← hsum_eq M₁, hxU_sq, hyW_sq] at hs1
  rw [← hsum_eq M₂, hxU_sq, hyW_sq] at hs2
  have hsplit_sum :
      ∑ u ∈ U, ∑ v ∈ W, A u v = (∑ u ∈ U, ∑ v ∈ W, M₁ u v) + (∑ u ∈ U, ∑ v ∈ W, M₂ u v) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v hv => hsplit u hu v hv
  have hsqrt_prod :
      Real.sqrt (U.card : ℝ) * Real.sqrt (W.card : ℝ) =
        Real.sqrt ((U.card : ℝ) * (W.card : ℝ)) :=
    (Real.sqrt_mul (Nat.cast_nonneg U.card) (W.card : ℝ)).symm
  have hconst : 2 * Real.sqrt (5 * (r : ℝ) * (4 * D)) ≤ 10 * Real.sqrt ((r : ℝ) * D) := by
    have h20 : 5 * (r : ℝ) * (4 * D) = 20 * ((r : ℝ) * D) := by ring
    rw [h20, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 20)]
    have hsq20 : Real.sqrt 20 ≤ 5 := by
      have : Real.sqrt 20 ≤ Real.sqrt 25 := Real.sqrt_le_sqrt (by norm_num)
      have h25 : Real.sqrt 25 = 5 := by
        rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hrD : 0 ≤ Real.sqrt ((r : ℝ) * D) := Real.sqrt_nonneg _
    nlinarith
  have hsym_const : Real.sqrt (4 * D * (5 * (r : ℝ))) = Real.sqrt (5 * (r : ℝ) * (4 * D)) := by
    congr 1; ring
  rw [hsplit_sum]
  calc |(∑ u ∈ U, ∑ v ∈ W, M₁ u v) + (∑ u ∈ U, ∑ v ∈ W, M₂ u v)|
      ≤ |∑ u ∈ U, ∑ v ∈ W, M₁ u v| + |∑ u ∈ U, ∑ v ∈ W, M₂ u v| := abs_add_le _ _
    _ ≤ Real.sqrt (5 * (r : ℝ) * (4 * D)) * Real.sqrt (U.card : ℝ) * Real.sqrt (W.card : ℝ) +
          Real.sqrt (4 * D * (5 * (r : ℝ))) * Real.sqrt (U.card : ℝ) * Real.sqrt (W.card : ℝ) :=
        by linarith only [hs1, hs2]
    _ = (2 * Real.sqrt (5 * (r : ℝ) * (4 * D))) *
          Real.sqrt ((U.card : ℝ) * (W.card : ℝ)) := by
        rw [hsym_const, mul_assoc, mul_assoc, hsqrt_prod]; ring
    _ ≤ 10 * Real.sqrt ((r : ℝ) * D) * Real.sqrt ((U.card : ℝ) * (W.card : ℝ)) :=
        mul_le_mul_of_nonneg_right hconst (Real.sqrt_nonneg _)

/-- Combined `(4.1)` + `(4.2)` uniform local Dirichlet energy bound on `Spec.spectralSubspace H nu`
via `SpectralBridge` and `Sec45Blocks.bfs_block_orientation`. -/
theorem local_dirichlet_bound_42 {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
    {r g₀ i : ℕ} (bp : BlockPartition H L R r) (hcyc : bp.SatisfiesCycleCond g₀)
    (hi : 2 * i + 1 ≤ g₀)
    {C_P T D ν : ℝ} (hC_P : 0 < C_P) (hD : 0 < D) (hν : 0 < ν)
    (hP : ConditionP H C_P T)
    (hdeg : ∀ x : V, D / 4 ≤ (H.degree x : ℝ) ∧ (H.degree x : ℝ) ≤ 4 * D)
    (g : V → ℝ) (hg : g ∈ Spec.spectralSubspace H ν) (x : V) :
    localDirichlet H x g ≤
      64 * C_P * T ^ 2 * (16 * Real.sqrt ((r : ℝ) / D) / ν ^ 2) ^ i * dirichletEnergy H g := by
  classical
  have hdeg_pos : ∀ u : V, 0 < H.degree u := fun u => by
    have h1 : (0 : ℝ) < (H.degree u : ℝ) := by linarith [(hdeg u).1]
    exact_mod_cast h1
  let Lf : Finset V := Finset.univ.filter (· ∈ L)
  let Rf : Finset V := Finset.univ.filter (· ∈ R)
  have hLR_disj : Disjoint Lf Rf := by
    rw [Finset.disjoint_left]
    intro u huL huR
    exact Set.disjoint_left.mp bp.bipartite.disjoint
      (Finset.mem_filter.mp huL).2 (Finset.mem_filter.mp huR).2
  have hbip : ∀ u v, H.Adj u v → (u ∈ Lf ∧ v ∈ Rf) ∨ (u ∈ Rf ∧ v ∈ Lf) := by
    intro u v huv
    rcases bp.bipartite.edges_between huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
    · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
  have hmass : Spec.rwMassLe H i {x} (16 * (16 * Real.sqrt ((r : ℝ) / D)) ^ i) := by
    intro v
    simp only [Spec.rwMass, Finset.sum_singleton]
    have hball_eq : Spec.ballFinset H v i = bfsBall H v i := by
      ext z; simp [Spec.ballFinset, bfsBall]
    obtain ⟨ori, _, _, _, hori_comp, hori_out⟩ :=
      bfs_block_orientation H Lf Rf hLR_disj hbip (blockOfBP54 H bp)
        (blockOfBP54_size_le H bp) (blockCycleCond_of_bp54 H bp hcyc) v i hi
    have h41 := eq41_rwPow_le_of_ball_orientation H (c_d := 1 / 4) (C_d := 4)
      (by norm_num) (by norm_num) hD
      (fun u => by linarith [(hdeg u).1]) (fun u => (hdeg u).2) v i r
      ⟨ori, by simpa only [hball_eq] using hori_comp, by
        intro u hu
        have h1 := hori_out u (by rwa [← hball_eq])
        convert h1 using 2
        rw [hball_eq]
        ext z; simp⟩ x
    have hbase : 2 * Real.sqrt ((r : ℝ) * 4 * D) / ((1 / 4 : ℝ) * D) =
        16 * Real.sqrt ((r : ℝ) / D) := by
      have hsq : Real.sqrt ((r : ℝ) * 4 * D) = 2 * Real.sqrt ((r : ℝ) / D) * D := by
        have hrew : (r : ℝ) * 4 * D = 4 * ((r : ℝ) / D) * D ^ 2 := by
          field_simp [hD.ne']
        rw [hrew, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
          Real.sqrt_sq hD.le]
      rw [hsq]
      field_simp [hD.ne']
      ring
    have hrat : (4 : ℝ) / (1 / 4 : ℝ) = 16 := by norm_num
    rw [hrat, hbase] at h41
    exact h41
  have h42 := eq42_localDirichlet_on_subset H hdeg_pos hν hC_P.le hP hg hmass
  simp only [Finset.sum_singleton] at h42
  have hrew : 4 * C_P * T ^ 2 * (16 * (16 * Real.sqrt ((r : ℝ) / D)) ^ i) *
        ν ^ (-(2 * (i : ℤ))) * dirichletEnergy H g =
      64 * C_P * T ^ 2 * (16 * Real.sqrt ((r : ℝ) / D) / ν ^ 2) ^ i * dirichletEnergy H g := by
    have hz : ν ^ (-(2 * (i : ℤ))) = ((ν ^ 2) ^ i)⁻¹ := by
      rw [zpow_neg, ← pow_mul]
      norm_cast
    rw [hz, div_pow, div_eq_mul_inv]
    ring
  linarith

/-! ## Section 4: Packaged Deterministic Trail Signing Space -/

/-- Packaged output of `Sec45Trails.block_preserving_trail_decomposition` ready for
probabilistic analysis on `Fin k → Bool`. -/
structure TrailSigning54 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)] {r : ℕ}
    (bp : BlockPartition H L R r)
    (F : SimpleGraph V) [DecidableRel F.Adj] (L_tr : ℕ) where
  k : ℕ
  trailId : BipEdge F (Finset.univ.filter (· ∈ L)) (Finset.univ.filter (· ∈ R)) → Fin k
  baseSign : BipEdge F (Finset.univ.filter (· ∈ L)) (Finset.univ.filter (· ∈ R)) → ℝ
  baseSign_unit : ∀ e, baseSign e = 1 ∨ baseSign e = -1
  trail_card_le : ∀ t : Fin k, (Finset.univ.filter (fun e => trailId e = t)).card ≤ 10 * L_tr
  σ : (Fin k → Bool) → V → V → ℝ
  σ_symm : ∀ ω u v, σ ω u v = σ ω v u
  σ_on_F : ∀ ω u v, F.Adj u v → σ ω u v = 1 ∨ σ ω u v = -1
  σ_off_F : ∀ ω u v, ¬ F.Adj u v → σ ω u v = 0
  σ_edge_eq : ∀ ω (e : BipEdge F (Finset.univ.filter (· ∈ L)) (Finset.univ.filter (· ∈ R))),
    σ ω e.1.1 e.1.2 = (if ω (trailId e) then (1 : ℝ) else -1) * baseSign e
  block_bal : ∀ ω, ∀ y ∈ R, ∀ x : V, H.Adj y x →
    letI := Classical.decPred (fun z => bp.sameBlock y x z)
    |∑ z ∈ (H.neighborFinset y).filter (fun z => bp.sameBlock y x z), σ ω y z| ≤ 1
  right_bal : ∀ ω, ∀ y ∈ R, |∑ z ∈ H.neighborFinset y, σ ω y z| ≤ 1
  left_bal : ∀ ω, ∀ x ∈ L,
    |∑ y ∈ H.neighborFinset x, σ ω x y| ≤
      ((1 + 2 * ((H.degree x + 2 * L_tr - 1) / (2 * L_tr)) : ℕ) : ℝ)

/-- Existence of a packaged `TrailSigning54` for any `F <= H` and `L_tr >= 1`. -/
theorem exists_trail_signing54 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)] {r : ℕ}
    (bp : BlockPartition H L R r)
    (F : SimpleGraph V) [DecidableRel F.Adj] (hFH : F ≤ H)
    (L_tr : ℕ) (hL_tr : 1 ≤ L_tr) :
    Nonempty (TrailSigning54 H L R bp F L_tr) := by
  classical
  let Lf : Finset V := Finset.univ.filter (· ∈ L)
  let Rf : Finset V := Finset.univ.filter (· ∈ R)
  have hLR_disj : Disjoint Lf Rf := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    exact Set.disjoint_left.mp bp.bipartite.disjoint
      (Finset.mem_filter.mp hxL).2 (Finset.mem_filter.mp hxR).2
  have hbipF : ∀ u v, F.Adj u v → (u ∈ Lf ∧ v ∈ Rf) ∨ (u ∈ Rf ∧ v ∈ Lf) := by
    intro u v huv
    rcases bp.bipartite.edges_between (hFH huv) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
    · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
  let E := BipEdge F Lf Rf
  obtain ⟨mateL', mateR, comps', _, _, _, _, hcov, hpd, hlen, _, _, hsign⟩ :=
    block_preserving_trail_decomposition F Lf Rf hLR_disj hbipF (blockOfBP54 H bp) L_tr hL_tr
  -- Extract canonical trail index `trailId e : Fin comps'.length`.
  have hex_idx : ∀ e : E, ∃ idx : Fin comps'.length, e ∈ comps'[idx.1].elems := by
    intro e
    obtain ⟨C, hC, heC⟩ := hcov e
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hC
    exact ⟨⟨i, hi⟩, heC⟩
  let trailId : E → Fin comps'.length := fun e => Classical.choose (hex_idx e)
  have htrail_mem : ∀ e : E, e ∈ comps'[(trailId e).1].elems := fun e =>
    Classical.choose_spec (hex_idx e)
  have htrail_uniq : ∀ (e : E) (idx : Fin comps'.length),
      e ∈ comps'[idx.1].elems → trailId e = idx := by
    intro e idx hmem
    by_contra hne
    have hval : (trailId e).1 ≠ idx.1 := fun h => hne (Fin.ext h)
    exact hpd (trailId e).1 idx.1 (trailId e).2 idx.2 hval e (htrail_mem e) hmem
  -- Extract base signing from all `+1` starts.
  obtain ⟨σ1, hσ1_unit, hσ1_alt, _, _, _⟩ := hsign (fun _ => 1) (fun _ => Or.inl rfl)
  let baseSign : E → ℝ := fun e => (σ1 e : ℝ)
  have hbase_unit : ∀ e : E, baseSign e = 1 ∨ baseSign e = -1 := by
    intro e
    rcases hσ1_unit e with h | h <;> [left; right] <;> simp [baseSign, h]
  have htrail_card : ∀ t : Fin comps'.length,
      (Finset.univ.filter (fun e : E => trailId e = t)).card ≤ 10 * L_tr := by
    intro t
    have hsub : Finset.univ.filter (fun e : E => trailId e = t) ⊆ comps'[t.1].elems.toFinset := by
      intro e he
      have ht : trailId e = t := (Finset.mem_filter.mp he).2
      rw [List.mem_toFinset, ← ht]
      exact htrail_mem e
    calc (Finset.univ.filter (fun e : E => trailId e = t)).card
        ≤ comps'[t.1].elems.toFinset.card := Finset.card_le_card hsub
      _ ≤ comps'[t.1].elems.length := List.toFinset_card_le _
      _ ≤ 10 * L_tr := hlen comps'[t.1] (List.getElem_mem t.2)
  -- For each `ω : Fin comps'.length → Bool`, define symmetric `σ ω : V → V → ℝ`.
  let σEdge : (Fin comps'.length → Bool) → E → ℝ := fun ω e =>
    (if ω (trailId e) then (1 : ℝ) else -1) * baseSign e
  let σ : (Fin comps'.length → Bool) → V → V → ℝ := fun ω u v =>
    if h : u ∈ Lf ∧ v ∈ Rf ∧ F.Adj u v then σEdge ω ⟨(u, v), h⟩
    else if h' : v ∈ Lf ∧ u ∈ Rf ∧ F.Adj v u then σEdge ω ⟨(v, u), h'⟩
    else 0
  -- Bridge each `σEdge ω` back to `hsign` so all balance bounds transfer verbatim.
  have hσ_matches_int : ∀ ω : Fin comps'.length → Bool,
      ∃ σi : E → ℤ,
        (∀ e : E, (σi e : ℝ) = σEdge ω e) ∧
        (∀ y : V, ∀ b : Finset V,
          |∑ e ∈ Finset.univ.filter (fun e : E => e.1.2 = y ∧ blockOfBP54 H bp y e.1.1 = b),
            σi e| ≤ 1) ∧
        (∀ y : V, |∑ e ∈ Finset.univ.filter (fun e : E => e.1.2 = y), σi e| ≤ 1) ∧
        (∀ x ∈ Lf, |∑ e ∈ Finset.univ.filter (fun e : E => e.1.1 = x), σi e| ≤
          ((1 + 2 * ((F.degree x + 2 * L_tr - 1) / (2 * L_tr)) : ℕ) : ℤ)) := by
    intro ω
    let st : Fin comps'.length → ℤ := fun t => if ω t then 1 else -1
    obtain ⟨σi, _, hσi_alt, hblk, hRbal, hLbal⟩ :=
      hsign st (fun t => by by_cases h : ω t <;> simp [st, h])
    refine ⟨σi, ?_, hblk, hRbal, hLbal⟩
    intro e
    obtain ⟨i, hi, he_eq⟩ := List.mem_iff_getElem.mp (htrail_mem e)
    have h1 : σ1 comps'[(trailId e).1].elems[i] = if i % 2 = 0 then 1 else -1 :=
      hσ1_alt (trailId e) i hi
    have h2 : σi comps'[(trailId e).1].elems[i] =
        if i % 2 = 0 then st (trailId e) else -st (trailId e) :=
      hσi_alt (trailId e) i hi
    rw [he_eq] at h1 h2
    simp only [σEdge, baseSign, h1, h2, st]
    by_cases hp : i % 2 = 0 <;> by_cases hω : ω (trailId e) <;> simp [hp, hω]
  have hσ_symm : ∀ ω u v, σ ω u v = σ ω v u := by
    intro ω u v
    by_cases h1 : u ∈ Lf ∧ v ∈ Rf ∧ F.Adj u v
    · have h2 : ¬ (v ∈ Lf ∧ u ∈ Rf ∧ F.Adj v u) := fun h =>
        Finset.disjoint_left.mp hLR_disj h1.1 h.2.1
      simp [σ, h1, h2]
    · by_cases h2 : v ∈ Lf ∧ u ∈ Rf ∧ F.Adj v u
      · simp [σ, h1, h2]
      · simp [σ, h1, h2]
  have hσ_on_F : ∀ ω u v, F.Adj u v → σ ω u v = 1 ∨ σ ω u v = -1 := by
    intro ω u v huv
    have hunit : ∀ e : E, σEdge ω e = 1 ∨ σEdge ω e = -1 := fun e => by
      rcases hbase_unit e with h | h <;> by_cases hω : ω (trailId e) <;> simp [σEdge, h, hω]
    rcases hbipF u v huv with ⟨huL, hvR⟩ | ⟨huR, hvL⟩
    · have h1 : u ∈ Lf ∧ v ∈ Rf ∧ F.Adj u v := ⟨huL, hvR, huv⟩
      simp [σ, h1]
      exact hunit ⟨(u, v), h1⟩
    · have h1 : ¬ (u ∈ Lf ∧ v ∈ Rf ∧ F.Adj u v) := fun h =>
        Finset.disjoint_left.mp hLR_disj h.1 huR
      have h2 : v ∈ Lf ∧ u ∈ Rf ∧ F.Adj v u := ⟨hvL, huR, huv.symm⟩
      simp [σ, h1, h2]
      exact hunit ⟨(v, u), h2⟩
  have hσ_off_F : ∀ ω u v, ¬ F.Adj u v → σ ω u v = 0 := by
    intro ω u v huv
    have h1 : ¬ (u ∈ Lf ∧ v ∈ Rf ∧ F.Adj u v) := fun h => huv h.2.2
    have h2 : ¬ (v ∈ Lf ∧ u ∈ Rf ∧ F.Adj v u) := fun h => huv h.2.2.symm
    simp [σ, h1, h2]
  have hσ_edge_eq : ∀ ω (e : E), σ ω e.1.1 e.1.2 = σEdge ω e := by
    intro ω e
    rcases e with ⟨⟨u, v⟩, h⟩
    dsimp only at h ⊢
    simp [σ, h]
  refine ⟨⟨comps'.length, trailId, baseSign, hbase_unit, htrail_card, σ, hσ_symm, hσ_on_F,
    hσ_off_F, hσ_edge_eq, ?_, ?_, ?_⟩⟩
  · -- Right-block balance.
    intro ω y hy x hxy
    obtain ⟨σi, hσi_eq, hblk, _, _⟩ := hσ_matches_int ω
    have hyRf : y ∈ Rf := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
    let S_z : Finset V := (H.neighborFinset y).filter (fun z => bp.sameBlock y x z)
    let S_e : Finset E := Finset.univ.filter (fun e : E =>
      e.1.2 = y ∧ blockOfBP54 H bp y e.1.1 = blockOfBP54 H bp y x)
    have hsum_eq : ∑ z ∈ S_z, σ ω y z = ∑ e ∈ S_e, (σi e : ℝ) := by
      have hfilt_F : ∑ z ∈ S_z, σ ω y z = ∑ z ∈ S_z.filter (fun z => F.Adj y z), σ ω y z := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun z _ hz => ?_
        have hnotF : ¬ F.Adj y z := fun hF => hz (Finset.mem_filter.mpr ⟨‹_›, hF⟩)
        exact hσ_off_F ω y z hnotF
      rw [hfilt_F]
      refine Finset.sum_bij (fun z hz => by
          have hzF : F.Adj y z := (Finset.mem_filter.mp hz).2
          have hzL : z ∈ Lf := by
            rcases hbipF y z hzF with ⟨hyL, _⟩ | ⟨_, hzL⟩
            · exact False.elim (Finset.disjoint_left.mp hLR_disj hyL hyRf)
            · exact hzL
          exact (⟨(z, y), hzL, hyRf, hzF.symm⟩ : E)) ?_ ?_ ?_ ?_
      · intro z hz
        have h1 := Finset.mem_filter.mp hz
        have h2 := Finset.mem_filter.mp h1.1
        have hyz : H.Adj y z := (SimpleGraph.mem_neighborFinset H y z).mp h2.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ?_⟩
        exact (blockOfBP54_eq_iff H bp hyz).mpr (bp.symm y x z h2.2)
      · intro z₁ _ z₂ _ heq
        exact congrArg (fun e : E => e.1.1) heq
      · intro e he
        obtain ⟨_, he2, hbeq⟩ := Finset.mem_filter.mp he
        have hyz : H.Adj y e.1.1 := by rw [← he2]; exact (hFH e.2.2.2).symm
        have hsame : bp.sameBlock y x e.1.1 :=
          bp.symm y e.1.1 x ((blockOfBP54_eq_iff H bp hyz).mp hbeq)
        have hmem : e.1.1 ∈ S_z.filter (fun z => F.Adj y z) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨(SimpleGraph.mem_neighborFinset H y e.1.1).mpr hyz, hsame⟩, ?_⟩
          rw [← he2]; exact e.2.2.2.symm
        refine ⟨e.1.1, hmem, ?_⟩
        apply Subtype.ext; apply Prod.ext <;> [rfl; exact he2.symm]
      · intro z hz
        rw [hσ_symm ω y z, hσi_eq]
        exact hσ_edge_eq ω ⟨(z, y), _⟩
    rw [hsum_eq, ← Int.cast_sum, ← Int.cast_abs]
    exact_mod_cast hblk y (blockOfBP54 H bp y x)
  · -- Right-vertex balance.
    intro ω y hy
    obtain ⟨σi, hσi_eq, _, hRbal, _⟩ := hσ_matches_int ω
    have hyRf : y ∈ Rf := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
    let S_e : Finset E := Finset.univ.filter (fun e : E => e.1.2 = y)
    have hsum_eq : ∑ z ∈ H.neighborFinset y, σ ω y z = ∑ e ∈ S_e, (σi e : ℝ) := by
      have hfilt_F : ∑ z ∈ H.neighborFinset y, σ ω y z =
          ∑ z ∈ (H.neighborFinset y).filter (fun z => F.Adj y z), σ ω y z := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun z _ hz => ?_
        have hnotF : ¬ F.Adj y z := fun hF => hz (Finset.mem_filter.mpr ⟨‹_›, hF⟩)
        exact hσ_off_F ω y z hnotF
      rw [hfilt_F]
      refine Finset.sum_bij (fun z hz => by
          have hzF : F.Adj y z := (Finset.mem_filter.mp hz).2
          have hzL : z ∈ Lf := by
            rcases hbipF y z hzF with ⟨hyL, _⟩ | ⟨_, hzL⟩
            · exact False.elim (Finset.disjoint_left.mp hLR_disj hyL hyRf)
            · exact hzL
          exact (⟨(z, y), hzL, hyRf, hzF.symm⟩ : E)) ?_ ?_ ?_ ?_
      · intro z _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · intro z₁ _ z₂ _ heq; exact congrArg (fun e : E => e.1.1) heq
      · intro e he
        have he2 : e.1.2 = y := (Finset.mem_filter.mp he).2
        have hFy : F.Adj y e.1.1 := by rw [← he2]; exact e.2.2.2.symm
        refine ⟨e.1.1, Finset.mem_filter.mpr
          ⟨(SimpleGraph.mem_neighborFinset H y e.1.1).mpr (hFH hFy), hFy⟩, ?_⟩
        apply Subtype.ext; apply Prod.ext <;> [rfl; exact he2.symm]
      · intro z hz
        rw [hσ_symm ω y z, hσi_eq]
        exact hσ_edge_eq ω ⟨(z, y), _⟩
    rw [hsum_eq, ← Int.cast_sum, ← Int.cast_abs]
    exact_mod_cast hRbal y
  · -- Left-vertex balance.
    intro ω x hx
    obtain ⟨σi, hσi_eq, _, _, hLbal⟩ := hσ_matches_int ω
    have hxLf : x ∈ Lf := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    let S_e : Finset E := Finset.univ.filter (fun e : E => e.1.1 = x)
    have hsum_eq : ∑ y ∈ H.neighborFinset x, σ ω x y = ∑ e ∈ S_e, (σi e : ℝ) := by
      have hfilt_F : ∑ y ∈ H.neighborFinset x, σ ω x y =
          ∑ y ∈ (H.neighborFinset x).filter (fun y => F.Adj x y), σ ω x y := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun y _ hy => ?_
        have hnotF : ¬ F.Adj x y := fun hF => hy (Finset.mem_filter.mpr ⟨‹_›, hF⟩)
        exact hσ_off_F ω x y hnotF
      rw [hfilt_F]
      refine Finset.sum_bij (fun y hy => by
          have hyF : F.Adj x y := (Finset.mem_filter.mp hy).2
          have hyR : y ∈ Rf := by
            rcases hbipF x y hyF with ⟨_, hyR⟩ | ⟨hxR, _⟩
            · exact hyR
            · exact False.elim (Finset.disjoint_left.mp hLR_disj hxLf hxR)
          exact (⟨(x, y), hxLf, hyR, hyF⟩ : E)) ?_ ?_ ?_ ?_
      · intro y _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · intro y₁ _ y₂ _ heq; exact congrArg (fun e : E => e.1.2) heq
      · intro e he
        have he1 : e.1.1 = x := (Finset.mem_filter.mp he).2
        have hFx : F.Adj x e.1.2 := by rw [← he1]; exact e.2.2.2
        refine ⟨e.1.2, Finset.mem_filter.mpr
          ⟨(SimpleGraph.mem_neighborFinset H x e.1.2).mpr (hFH hFx), hFx⟩, ?_⟩
        apply Subtype.ext; apply Prod.ext <;> [exact he1.symm; rfl]
      · intro y hy
        rw [hσi_eq]
        exact hσ_edge_eq ω ⟨(x, y), _⟩
    have hdeg_le : F.degree x ≤ H.degree x := SimpleGraph.degree_le_of_le hFH
    have hmono : (1 + 2 * ((F.degree x + 2 * L_tr - 1) / (2 * L_tr)) : ℕ) ≤
        1 + 2 * ((H.degree x + 2 * L_tr - 1) / (2 * L_tr)) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.div_le_div_right (by omega))) 1
    rw [hsum_eq, ← Int.cast_sum, ← Int.cast_abs]
    have h1 : ((|∑ e ∈ S_e, σi e| : ℤ) : ℝ) ≤
        ((1 + 2 * ((F.degree x + 2 * L_tr - 1) / (2 * L_tr)) : ℕ) : ℝ) := by
      have hcast : ((|∑ e ∈ S_e, σi e| : ℤ) : ℝ) ≤
          ((((1 + 2 * ((F.degree x + 2 * L_tr - 1) / (2 * L_tr)) : ℕ) : ℤ)) : ℝ) :=
        Int.cast_le.mpr (hLbal x hxLf)
      simpa only [Int.cast_natCast] using hcast
    have h2 : ((1 + 2 * ((F.degree x + 2 * L_tr - 1) / (2 * L_tr)) : ℕ) : ℝ) ≤
        ((1 + 2 * ((H.degree x + 2 * L_tr - 1) / (2 * L_tr)) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hmono
    exact le_trans h1 h2

end Conjectures.Erdos.P585
