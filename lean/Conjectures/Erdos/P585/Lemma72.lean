import Mathlib
import Conjectures.Erdos.P585.K44
import Conjectures.Erdos.P585.Spec
import Conjectures.Erdos.P585.CyclesSwitches

/-!
# Section 7 Lemma 7.2: Even-Cycle Switches for Arbitrary Terminal Pairings

Complete unconditional formalization of `Spec.Prop_Lemma72` (Section 7 Lemma 7.2 of Wang-Yu,
`2612.05410v1`): given `2s` terminals `P₀` (`1 ≤ s`) and `s - 1` vertex-disjoint even cycles
of length `≥ 4` avoiding `P₀`, construct an explicit fixed pairing `Pair` on `P₀ ∪ C` using
the `{j, 2m - j}` mirror lengthening of a 4-cycle switch on each `2m`-cycle and `s` strands,
such that for any acyclic nonempty-interior path realization `Q` of `Pair` and any outside
linear forest `F_out` with end set `P₀`, greedy switch choices merge `Q ⊔ F_out ⊔ Sw` into a
single connected 2-regular graph on `U_out ∪ C ∪ Z`.
-/

namespace Conjectures.Erdos.P585

open scoped BigOperators

/-! ### Part 1: Tree-Component Degree-Sum and Proper-Subgraph Acyclicity Lemmas -/

section AcyclicHelpers

/-- Cardinality of `(S : Set V)` equals `S.card`. -/
lemma card_coe_set {V : Type} (S : Finset V) : Fintype.card (S : Set V) = S.card := by simp

/-- Degree in an induced subgraph on a closed `Finset` equals degree in the host graph. -/
lemma induce_deg_eq_of_closed {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : Finset V)
    (hclosed : ∀ x y : V, x ∈ K → G.Adj x y → y ∈ K) (x : (K : Set V)) :
    (G.induce (K : Set V)).degree x = G.degree x.1 := by
  rw [induce_degree_eq_card_filter G K x, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1; ext y; simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
  exact ⟨fun h => h.2, fun h => ⟨hclosed x.1 y x.2 h, h⟩⟩

lemma induce_reachable_of_closed {V : Type} (G : SimpleGraph V) (K : Finset V)
    (hclosed : ∀ x y : V, x ∈ K → G.Adj x y → y ∈ K)
    {a b : V} (ha : a ∈ K) (hb : b ∈ K) (hr : G.Reachable a b) :
    (G.induce (K : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  rcases hr with ⟨w⟩
  induction w with
  | nil => exact .refl _
  | cons h _ ih =>
    have hmid := hclosed _ _ ha h
    exact (@SimpleGraph.Adj.reachable _ (G.induce (K : Set V)) ⟨_, ha⟩ ⟨_, hmid⟩ h).trans (ih hmid hb)

/-- A connected 2-regular graph has no proper cyclic subgraph: if `H` is connected and
    2-regular on `W`, and `B ≤ H` misses an edge of `H`, then `B` is acyclic. -/
lemma acyclic_of_proper_le_connected_two_regular
    {W : Type} [Fintype W] [DecidableEq W]
    (H B : SimpleGraph W) [DecidableRel H.Adj]
    (hconn : H.Connected) (hreg : ∀ v : W, H.degree v = 2)
    (hBH : B ≤ H) (hmiss : ∃ x y : W, H.Adj x y ∧ ¬ B.Adj x y) :
    B.IsAcyclic := by
  intro u p hp
  have hp_len : 3 ≤ p.length := hp.three_le_length
  have hnodup_drop : p.support.dropLast.Nodup :=
    p.tail_support_perm_dropLast_support.nodup_iff.mp hp.support_nodup
  have hdrop_len : p.support.dropLast.length = p.length := by
    rw [List.length_dropLast, p.length_support]; omega
  have hget_drop : ∀ k : ℕ, (hk : k < p.length) →
      p.support.dropLast[k]'(by omega) = p.getVert k := fun k hk => by
    rw [List.getElem_dropLast, SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)]
  have hget_inj : ∀ i j : ℕ, i < p.length → j < p.length →
      p.getVert i = p.getVert j → i = j := fun i j hi hj hEq => by
    have h1 : p.support.dropLast[i]'(by omega) = p.support.dropLast[j]'(by omega) := by
      rw [hget_drop i hi, hget_drop j hj, hEq]
    exact (List.Nodup.getElem_inj_iff hnodup_drop).mp h1
  have hwrap : p.getVert p.length = p.getVert 0 := by
    rw [p.getVert_length, p.getVert_zero]
  have hmem_get : ∀ v : W, v ∈ p.support → ∃ k : ℕ, k < p.length ∧ p.getVert k = v := by
    intro v hv
    rw [SimpleGraph.Walk.mem_support_iff_exists_getVert] at hv
    rcases hv with ⟨k, hkv, hk⟩
    by_cases hlast : k = p.length
    · refine ⟨0, by omega, ?_⟩
      rw [← hwrap, ← hlast, hkv]
    · exact ⟨k, by omega, hkv⟩
  have hclosed : ∀ v w : W, v ∈ p.support → H.Adj v w → w ∈ p.support ∧ B.Adj v w := by
    intro v w hv hvw
    rcases hmem_get v hv with ⟨k, hk, rfl⟩
    by_cases hk0 : k = 0
    · subst hk0
      have hadj1 : B.Adj (p.getVert 0) (p.getVert 1) := p.adj_getVert_succ (by omega)
      have hadj2 : B.Adj (p.getVert 0) (p.getVert (p.length - 1)) := by
        have hlast := (p.adj_getVert_succ (i := p.length - 1) (by omega)).symm
        rwa [show p.length - 1 + 1 = p.length by omega, hwrap] at hlast
      have hne : p.getVert 1 ≠ p.getVert (p.length - 1) := fun hEq => by
        have := hget_inj 1 (p.length - 1) (by omega) (by omega) hEq; omega
      rcases adj_eq_or_eq_of_two_regular H hreg (hBH hadj1) (hBH hadj2) hne hvw with rfl | rfl
      · exact ⟨p.getVert_mem_support 1, hadj1⟩
      · exact ⟨p.getVert_mem_support (p.length - 1), hadj2⟩
    · have hadj1 : B.Adj (p.getVert k) (p.getVert (k - 1)) := by
        have hprev := (p.adj_getVert_succ (i := k - 1) (by omega)).symm
        rwa [show k - 1 + 1 = k by omega] at hprev
      have hadj2 : B.Adj (p.getVert k) (p.getVert (k + 1)) := p.adj_getVert_succ hk
      have hne : p.getVert (k - 1) ≠ p.getVert (k + 1) := fun hEq => by
        by_cases hlast : k + 1 = p.length
        · rw [hlast, hwrap] at hEq
          have := hget_inj (k - 1) 0 (by omega) (by omega) hEq; omega
        · have := hget_inj (k - 1) (k + 1) (by omega) (by omega) hEq; omega
      rcases adj_eq_or_eq_of_two_regular H hreg (hBH hadj1) (hBH hadj2) hne hvw with rfl | rfl
      · exact ⟨p.getVert_mem_support (k - 1), hadj1⟩
      · exact ⟨p.getVert_mem_support (k + 1), hadj2⟩
  have hall : ∀ v : W, v ∈ p.support := by
    intro v
    rcases hconn u v with ⟨w⟩
    have hwalk : ∀ {a b : W} (q : H.Walk a b), a ∈ p.support → b ∈ p.support := by
      intro a b q ha
      induction q with
      | nil => exact ha
      | cons h _ ih => exact ih (hclosed _ _ ha h).1
    exact hwalk w p.start_mem_support
  rcases hmiss with ⟨x, y, hHxy, hnotB⟩
  exact hnotB (hclosed x y (hall x) hHxy).2

/-- In any finite acyclic graph `G` supported on `W` with degree `1` on `A ⊆ W` and degree `2`
    on `W \ A`, every connected component inside `W` contains exactly `2` vertices of `A`. -/
lemma acyclic_component_inter_deg_one_card_eq_two
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (W A : Finset V)
    (hsupp : ∀ u v : V, G.Adj u v → u ∈ W ∧ v ∈ W)
    (hdegA : ∀ u ∈ A, G.degree u = 1)
    (hdegW : ∀ u ∈ W \ A, G.degree u = 2)
    (hacyc : G.IsAcyclic)
    (u₀ : V) (hu₀ : u₀ ∈ W) :
    let : DecidableRel G.Reachable := Classical.decRel _
    ((W.filter (fun v => G.Reachable u₀ v)) ∩ A).card = 2 := by
  let : DecidableRel G.Reachable := Classical.decRel _
  set K : Finset V := W.filter (fun v => G.Reachable u₀ v)
  have hu₀K : u₀ ∈ K := Finset.mem_filter.mpr ⟨hu₀, .refl u₀⟩
  have hK_closed : ∀ x y : V, x ∈ K → G.Adj x y → y ∈ K := fun x y hx hxy =>
    Finset.mem_filter.mpr ⟨(hsupp x y hxy).2, (Finset.mem_filter.mp hx).2.trans hxy.reachable⟩
  set T : SimpleGraph (K : Set V) := G.induce (K : Set V)
  have hT_deg : ∀ x : (K : Set V), T.degree x = G.degree x.1 :=
    induce_deg_eq_of_closed G K hK_closed
  have hT_conn : T.Connected :=
    @SimpleGraph.Connected.mk _ _
      (fun x y => induce_reachable_of_closed G K hK_closed x.2 y.2
        ((Finset.mem_filter.mp x.2).2.symm.trans (Finset.mem_filter.mp y.2).2))
      ⟨⟨u₀, hu₀K⟩⟩
  have hT_acyc : T.IsAcyclic := fun _ p hp =>
    hacyc (p.map (SimpleGraph.Embedding.induce (K : Set V)).toHom)
      ((SimpleGraph.Walk.isCycle_map_iff_of_injective Subtype.val_injective).2 hp)
  have hedge := (SimpleGraph.IsTree.mk hT_conn hT_acyc).card_edgeFinset
  rw [card_coe_set] at hedge
  have hhand := T.sum_degrees_eq_twice_card_edges
  have hsum_deg : ∑ x ∈ K, G.degree x = 2 * T.edgeFinset.card := by
    rw [← hhand]
    symm
    calc ∑ x : (K : Set V), T.degree x = ∑ x : (K : Set V), G.degree x.1 :=
          Finset.sum_congr rfl fun x _ => hT_deg x
      _ = ∑ x ∈ K, G.degree x := Finset.sum_coe_sort K (fun x => G.degree x)
  have hdisj : Disjoint (K ∩ A) (K \ A) :=
    Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hunion : (K ∩ A) ∪ (K \ A) = K := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hx : x ∈ A <;> simp [hx]
  have hsplit : ∑ x ∈ K, G.degree x = (K ∩ A).card + 2 * (K \ A).card := by
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj]
    have h1 : ∑ x ∈ K ∩ A, G.degree x = (K ∩ A).card := by
      have : ∀ x ∈ K ∩ A, G.degree x = 1 := fun x hx => hdegA x (Finset.mem_inter.mp hx).2
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
    have h2 : ∑ x ∈ K \ A, G.degree x = 2 * (K \ A).card := by
      have : ∀ x ∈ K \ A, G.degree x = 2 := fun x hx =>
        hdegW x (Finset.mem_sdiff.mpr
          ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1, (Finset.mem_sdiff.mp hx).2⟩)
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [h1, h2]
  have hcard_split : K.card = (K ∩ A).card + (K \ A).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  change (K ∩ A).card = 2
  omega

lemma acyclic_reachable_from_deg_one
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (W A : Finset V)
    (hsupp : ∀ u v : V, G.Adj u v → u ∈ W ∧ v ∈ W)
    (hdegA : ∀ u ∈ A, G.degree u = 1)
    (hdegW : ∀ u ∈ W \ A, G.degree u = 2)
    (hacyc : G.IsAcyclic) (u : V) (hu : u ∈ W) :
    ∃ a ∈ A, G.Reachable a u := by
  let : DecidableRel G.Reachable := Classical.decRel _
  have hcard := acyclic_component_inter_deg_one_card_eq_two G W A hsupp hdegA hdegW hacyc u hu
  rcases Finset.card_pos.mp (by omega : 0 < ((W.filter (fun v => G.Reachable u v)) ∩ A).card) with
    ⟨a, ha⟩
  rcases Finset.mem_inter.mp ha with ⟨haK, haA⟩
  exact ⟨a, haA, (Finset.mem_filter.mp haK).2.symm⟩

lemma acyclic_deg_one_reachable_unique_partner
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (W A : Finset V) (hAW : A ⊆ W)
    (hsupp : ∀ u v : V, G.Adj u v → u ∈ W ∧ v ∈ W)
    (hdegA : ∀ u ∈ A, G.degree u = 1)
    (hdegW : ∀ u ∈ W \ A, G.degree u = 2)
    (hacyc : G.IsAcyclic)
    {u v w : V} (hu : u ∈ A) (hv : v ∈ A) (hw : w ∈ A)
    (huv : u ≠ v) (hruv : G.Reachable u v) (hruw : G.Reachable u w) :
    w = u ∨ w = v := by
  let : DecidableRel G.Reachable := Classical.decRel _
  set S := (W.filter (fun x => G.Reachable u x)) ∩ A
  have hcard : S.card = 2 :=
    acyclic_component_inter_deg_one_card_eq_two G W A hsupp hdegA hdegW hacyc u (hAW hu)
  have hsub : ({u, v} : Finset V) ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hxu | hx'
    · rw [hxu]; exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hAW hu, .refl u⟩, hu⟩
    · rw [Finset.mem_singleton.mp hx']
      exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hAW hv, hruv⟩, hv⟩
  have hSeq : ({u, v} : Finset V) = S :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv]; omega)
  have hwS : w ∈ S := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hAW hw, hruw⟩, hw⟩
  rw [← hSeq, Finset.mem_insert, Finset.mem_singleton] at hwS
  exact hwS

end AcyclicHelpers

/-! ### Part 2: Cyclic Enumeration and Mirror-Lengthened Even-Cycle Switch Gadget -/

section CycleGadget

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Cyclic enumeration of a connected 2-regular even cycle `Cyc` on `S` (`S.card = 2 * m`). -/
lemma exists_cyclic_enum_of_even_cycle
    (Cyc : SimpleGraph V) [DecidableRel Cyc.Adj] (S : Finset V)
    (heven : Even S.card) (hge4 : 4 ≤ S.card)
    (hsupp : ∀ u v : V, Cyc.Adj u v → u ∈ S ∧ v ∈ S)
    (hdeg : ∀ u ∈ S, Cyc.degree u = 2)
    (hconn : ∀ u v : V, u ∈ S → v ∈ S → Cyc.Reachable u v) :
    let m := S.card / 2
    ∃ (c : Fin (2 * m) → V),
      Function.Injective c ∧
      (∀ k : Fin (2 * m), c k ∈ S) ∧
      (∀ u ∈ S, ∃ k : Fin (2 * m), c k = u) ∧
      (∀ k : Fin (2 * m),
        Cyc.Adj (c k) (c ⟨(k.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩)) := by
  intro m
  have h2m : 2 * m = S.card := by rcases heven with ⟨k, hk⟩; omega
  have hm : 2 ≤ m := by omega
  set H : SimpleGraph (S : Set V) := Spec.induceFinset Cyc S
  have hS_closed : ∀ x y : V, x ∈ S → Cyc.Adj x y → y ∈ S := fun x y _ h => (hsupp x y h).2
  have hH_deg : ∀ x : (S : Set V), H.degree x = 2 := fun x =>
    (induce_deg_eq_of_closed Cyc S hS_closed x).trans (hdeg x.1 x.2)
  rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨u₀, hu₀⟩
  have hH_conn : H.Connected :=
    @SimpleGraph.Connected.mk _ _
      (fun x y => induce_reachable_of_closed Cyc S hS_closed x.2 y.2 (hconn x.1 y.1 x.2 y.2))
      ⟨⟨u₀, hu₀⟩⟩
  have hcardS : 3 ≤ Fintype.card (S : Set V) := by rw [card_coe_set]; omega
  rcases exists_hamilton_cycle_of_connected_two_regular H hcardS hH_conn hH_deg with
    ⟨v₀, p, hp_cyc, hp_supp⟩
  have hnodup_drop : p.support.dropLast.Nodup :=
    p.tail_support_perm_dropLast_support.nodup_iff.mp hp_cyc.support_nodup
  have hdrop_mem : ∀ x : (S : Set V), x ∈ p.support.dropLast := by
    intro x
    have hx := hp_supp x
    cases p with
    | nil => exact (hp_cyc.ne_nil rfl).elim
    | cons _ _ =>
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx_tail
      · exact (SimpleGraph.Walk.tail_support_perm_dropLast_support _).mem_iff.mp
          (SimpleGraph.Walk.end_mem_tail_support hp_cyc.not_nil)
      · exact (SimpleGraph.Walk.tail_support_perm_dropLast_support _).mem_iff.mp hx_tail
  have hdrop_len : p.support.dropLast.length = Fintype.card (S : Set V) := by
    have hto : p.support.dropLast.toFinset = Finset.univ := by ext x; simp [hdrop_mem x]
    rw [← List.toFinset_card_of_nodup hnodup_drop, hto, Finset.card_univ]
  have hp_len : p.length = 2 * m := by
    have h1 : p.support.dropLast.length = p.length := by
      rw [List.length_dropLast, p.length_support]; omega
    rw [← h1, hdrop_len, card_coe_set, h2m]
  let c : Fin (2 * m) → V := fun k => (p.getVert k.1).1
  have hget_drop : ∀ k : Fin (2 * m),
      p.support.dropLast[k.1]'(by rw [List.length_dropLast, p.length_support, hp_len]; omega) =
        p.getVert k.1 := fun k => by
    rw [List.getElem_dropLast, SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)]
  have hc_inj : Function.Injective c := fun a b hEq => by
    have h1 : p.support.dropLast[a.1]'(by rw [List.length_dropLast, p.length_support, hp_len]; omega) =
        p.support.dropLast[b.1]'(by rw [List.length_dropLast, p.length_support, hp_len]; omega) := by
      rw [hget_drop a, hget_drop b, Subtype.ext hEq]
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup_drop).mp h1)
  have hc_surj : ∀ u ∈ S, ∃ k : Fin (2 * m), c k = u := by
    intro u hu
    let f : Fin (2 * m) → (S : Set V) := fun k => p.getVert k.1
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).2
        ⟨fun a b h => hc_inj (congrArg Subtype.val h), by rw [Fintype.card_fin, card_coe_set, h2m]⟩
    rcases hf_bij.2 ⟨u, hu⟩ with ⟨k, hk⟩
    exact ⟨k, congrArg Subtype.val hk⟩
  have hc_adj : ∀ k : Fin (2 * m),
      Cyc.Adj (c k) (c ⟨(k.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩) := by
    intro k
    have hadj : H.Adj (p.getVert k.1) (p.getVert (k.1 + 1)) := p.adj_getVert_succ (by omega)
    by_cases hlast : k.1 + 1 = 2 * m
    · have hmod : (k.1 + 1) % (2 * m) = 0 := by rw [hlast, Nat.mod_self]
      have hwrap : p.getVert (k.1 + 1) = p.getVert 0 := by
        rw [hlast, ← hp_len, p.getVert_length, p.getVert_zero]
      dsimp [c]; simp only [hmod]; rw [← hwrap]; exact hadj
    · have hmod : (k.1 + 1) % (2 * m) = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
      dsimp [c]; simp only [hmod]; exact hadj
  exact ⟨c, hc_inj, fun k => (p.getVert k.1).2, hc_surj, hc_adj⟩

omit [Fintype V] [DecidableEq V] in
lemma evenCycleMatchings_le_cyc
    {m : ℕ} (hm : 2 ≤ m) (Cyc : SimpleGraph V) (c : Fin (2 * m) → V)
    (hc_adj : ∀ k : Fin (2 * m),
      Cyc.Adj (c k) (c ⟨(k.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩)) :
    evenCycleEvenMatching c ≤ Cyc ∧
    evenCycleOddMatching (by omega) c ≤ Cyc := by
  constructor
  · rintro u v ⟨_, t, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · have h := hc_adj ⟨2 * t.1, by omega⟩
      have hmod : (2 * t.1 + 1) % (2 * m) = 2 * t.1 + 1 := Nat.mod_eq_of_lt (by omega)
      simpa [hmod] using h
    · have h := (hc_adj ⟨2 * t.1, by omega⟩).symm
      have hmod : (2 * t.1 + 1) % (2 * m) = 2 * t.1 + 1 := Nat.mod_eq_of_lt (by omega)
      simpa [hmod] using h
  · rintro u v ⟨_, t, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hc_adj ⟨2 * t.1 + 1, by omega⟩
    · exact (hc_adj ⟨2 * t.1 + 1, by omega⟩).symm

omit [Fintype V] [DecidableEq V] in
lemma gadget_straight_reach
    {m : ℕ} (hm : 2 ≤ m) (c : Fin (2 * m) → V) (hc : Function.Injective c)
    (G : SimpleGraph V) (hstr : evenCycleEvenMatching c ≤ G)
    (hmirror : ∀ j : ℕ, (hj1 : 2 ≤ j) → (hj2 : j ≤ m - 1) →
      G.Reachable (c ⟨j, by omega⟩) (c ⟨2 * m - j, by omega⟩)) :
    G.Reachable (c ⟨0, by omega⟩) (c ⟨1, by omega⟩) ∧
    ∀ k : Fin (2 * m), 2 ≤ k.1 → G.Reachable (c ⟨m, by omega⟩) (c k) := by
  have hadj_even : ∀ t : ℕ, (ht : t < m) →
      G.Adj (c ⟨2 * t, by omega⟩) (c ⟨2 * t + 1, by omega⟩) := fun t ht =>
    hstr ⟨fun hEq => by have hv := congrArg Fin.val (hc hEq); dsimp at hv; omega,
          ⟨t, ht⟩, Or.inl ⟨rfl, rfl⟩⟩
  have hind : ∀ d : ℕ, d ≤ m - 1 →
      (∀ (hd : 2 ≤ m - d), G.Reachable (c ⟨m, by omega⟩) (c ⟨m - d, by omega⟩)) ∧
      (∀ (hd : m + d < 2 * m), G.Reachable (c ⟨m, by omega⟩) (c ⟨m + d, by omega⟩)) := by
    intro d
    induction d with
    | zero => intro _; exact ⟨fun _ => .refl _, fun _ => .refl _⟩
    | succ d ih =>
      intro hd_le
      rcases ih (by omega) with ⟨ihL, ihR⟩
      by_cases hpar : (m + d) % 2 = 0
      · have hstep : G.Adj (c ⟨m + d, by omega⟩) (c ⟨m + (d + 1), by omega⟩) := by
          have h := hadj_even ((m + d) / 2) (by omega)
          rwa [show (⟨2 * ((m + d) / 2), by omega⟩ : Fin (2 * m)) = ⟨m + d, by omega⟩ from
                Fin.ext (by dsimp; omega),
               show (⟨2 * ((m + d) / 2) + 1, by omega⟩ : Fin (2 * m)) = ⟨m + (d + 1), by omega⟩ from
                Fin.ext (by dsimp; omega)] at h
        have hR : G.Reachable (c ⟨m, by omega⟩) (c ⟨m + (d + 1), by omega⟩) :=
          (ihR (by omega)).trans hstep.reachable
        refine ⟨fun hdL => ?_, fun _ => hR⟩
        have hmir := hmirror (m - (d + 1)) hdL (by omega)
        rw [show (⟨2 * m - (m - (d + 1)), by omega⟩ : Fin (2 * m)) = ⟨m + (d + 1), by omega⟩ from
              Fin.ext (by dsimp; omega)] at hmir
        exact hR.trans hmir.symm
      · have hd_lt : d < m - 2 := by omega
        have hstep : G.Adj (c ⟨m - (d + 1), by omega⟩) (c ⟨m - d, by omega⟩) := by
          have h := hadj_even ((m - (d + 1)) / 2) (by omega)
          rwa [show (⟨2 * ((m - (d + 1)) / 2), by omega⟩ : Fin (2 * m)) = ⟨m - (d + 1), by omega⟩ from
                Fin.ext (by dsimp; omega),
               show (⟨2 * ((m - (d + 1)) / 2) + 1, by omega⟩ : Fin (2 * m)) = ⟨m - d, by omega⟩ from
                Fin.ext (by dsimp; omega)] at h
        have hL : G.Reachable (c ⟨m, by omega⟩) (c ⟨m - (d + 1), by omega⟩) :=
          (ihL (by omega)).trans hstep.symm.reachable
        refine ⟨fun _ => hL, fun _ => ?_⟩
        have hmir := hmirror (m - (d + 1)) (by omega) (by omega)
        rw [show (⟨2 * m - (m - (d + 1)), by omega⟩ : Fin (2 * m)) = ⟨m + (d + 1), by omega⟩ from
              Fin.ext (by dsimp; omega)] at hmir
        exact hL.trans hmir
  refine ⟨(hadj_even 0 (by omega)).reachable, fun k hk => ?_⟩
  by_cases hkm : k.1 ≤ m
  · have h := (hind (m - k.1) (by omega)).1 (by omega)
    rwa [show (⟨m - (m - k.1), by omega⟩ : Fin (2 * m)) = k from Fin.ext (by dsimp; omega)] at h
  · have h := (hind (k.1 - m) (by omega)).2 (by omega)
    rwa [show (⟨m + (k.1 - m), by omega⟩ : Fin (2 * m)) = k from Fin.ext (by dsimp; omega)] at h

omit [Fintype V] [DecidableEq V] in
lemma gadget_cross_reach
    {m : ℕ} (hm : 2 ≤ m) (c : Fin (2 * m) → V) (hc : Function.Injective c)
    (G : SimpleGraph V) (hcross : evenCycleOddMatching (by omega) c ≤ G)
    (hmirror : ∀ j : ℕ, (hj1 : 2 ≤ j) → (hj2 : j ≤ m - 1) →
      G.Reachable (c ⟨j, by omega⟩) (c ⟨2 * m - j, by omega⟩)) :
    G.Reachable (c ⟨0, by omega⟩) (c ⟨2 * m - 1, by omega⟩) ∧
    ∀ k : Fin (2 * m), 1 ≤ k.1 → k.1 ≤ 2 * m - 2 → G.Reachable (c ⟨m, by omega⟩) (c k) := by
  have hadj_odd : ∀ t : ℕ, (ht : t < m) →
      G.Adj (c ⟨2 * t + 1, by omega⟩)
            (c ⟨(2 * t + 2) % (2 * m), Nat.mod_lt _ (by omega)⟩) := fun t ht =>
    hcross ⟨fun hEq => by
        have hv := congrArg Fin.val (hc hEq); dsimp at hv
        have hmod : (2 * t + 2) % (2 * m) % 2 = 0 := by
          rw [Nat.mod_mod_of_dvd _ ⟨m, rfl⟩]; omega
        omega,
      ⟨t, ht⟩, Or.inl ⟨rfl, rfl⟩⟩
  have h0last : G.Reachable (c ⟨0, by omega⟩) (c ⟨2 * m - 1, by omega⟩) := by
    have h := (hadj_odd (m - 1) (by omega)).symm
    rw [show (⟨2 * (m - 1) + 1, by omega⟩ : Fin (2 * m)) = ⟨2 * m - 1, by omega⟩ from
          Fin.ext (by dsimp; omega),
        show (⟨(2 * (m - 1) + 2) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) =
          ⟨0, by omega⟩ from Fin.ext (by
            dsimp; rw [show 2 * (m - 1) + 2 = 2 * m by omega, Nat.mod_self])] at h
    exact h.reachable
  have hind : ∀ d : ℕ, d ≤ m - 1 →
      (∀ (hd : 1 ≤ m - d), G.Reachable (c ⟨m, by omega⟩) (c ⟨m - d, by omega⟩)) ∧
      (∀ (hd : m + d ≤ 2 * m - 2), G.Reachable (c ⟨m, by omega⟩) (c ⟨m + d, by omega⟩)) := by
    intro d
    induction d with
    | zero => intro _; exact ⟨fun _ => .refl _, fun _ => .refl _⟩
    | succ d ih =>
      intro hd_le
      rcases ih (by omega) with ⟨ihL, ihR⟩
      by_cases hpar : (m + d) % 2 = 0
      · have hstep : G.Adj (c ⟨m - (d + 1), by omega⟩) (c ⟨m - d, by omega⟩) := by
          have h := hadj_odd ((m - (d + 1)) / 2) (by omega)
          rwa [show (⟨2 * ((m - (d + 1)) / 2) + 1, by omega⟩ : Fin (2 * m)) =
                ⟨m - (d + 1), by omega⟩ from Fin.ext (by dsimp; omega),
               show (⟨(2 * ((m - (d + 1)) / 2) + 2) % (2 * m), Nat.mod_lt _ (by omega)⟩ :
                Fin (2 * m)) = ⟨m - d, by omega⟩ from Fin.ext (by
                dsimp; rw [show 2 * ((m - (d + 1)) / 2) + 2 = m - d by omega,
                  Nat.mod_eq_of_lt (by omega)])] at h
        have hL : G.Reachable (c ⟨m, by omega⟩) (c ⟨m - (d + 1), by omega⟩) :=
          (ihL (by omega)).trans hstep.symm.reachable
        refine ⟨fun _ => hL, fun hdR => ?_⟩
        have hmir := hmirror (m - (d + 1)) (by omega) (by omega)
        rw [show (⟨2 * m - (m - (d + 1)), by omega⟩ : Fin (2 * m)) = ⟨m + (d + 1), by omega⟩ from
              Fin.ext (by dsimp; omega)] at hmir
        exact hL.trans hmir
      · have hd_lt : d < m - 2 := by omega
        have hstep : G.Adj (c ⟨m + d, by omega⟩) (c ⟨m + (d + 1), by omega⟩) := by
          have h := hadj_odd ((m + d) / 2) (by omega)
          rwa [show (⟨2 * ((m + d) / 2) + 1, by omega⟩ : Fin (2 * m)) = ⟨m + d, by omega⟩ from
                Fin.ext (by dsimp; omega),
               show (⟨(2 * ((m + d) / 2) + 2) % (2 * m), Nat.mod_lt _ (by omega)⟩ :
                Fin (2 * m)) = ⟨m + (d + 1), by omega⟩ from Fin.ext (by
                dsimp; rw [show 2 * ((m + d) / 2) + 2 = m + (d + 1) by omega,
                  Nat.mod_eq_of_lt (by omega)])] at h
        have hR : G.Reachable (c ⟨m, by omega⟩) (c ⟨m + (d + 1), by omega⟩) :=
          (ihR (by omega)).trans hstep.reachable
        refine ⟨fun _ => ?_, fun _ => hR⟩
        have hmir := hmirror (m - (d + 1)) (by omega) (by omega)
        rw [show (⟨2 * m - (m - (d + 1)), by omega⟩ : Fin (2 * m)) = ⟨m + (d + 1), by omega⟩ from
              Fin.ext (by dsimp; omega)] at hmir
        exact hR.trans hmir.symm
  refine ⟨h0last, fun k hk1 hk2 => ?_⟩
  by_cases hkm : k.1 ≤ m
  · have h := (hind (m - k.1) (by omega)).1 (by omega)
    rwa [show (⟨m - (m - k.1), by omega⟩ : Fin (2 * m)) = k from Fin.ext (by dsimp; omega)] at h
  · have h := (hind (k.1 - m) (by omega)).2 (by omega)
    rwa [show (⟨m + (k.1 - m), by omega⟩ : Fin (2 * m)) = k from Fin.ext (by dsimp; omega)] at h

lemma degree_sup_of_edgeDisjoint
    (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (G₁ ⊔ G₂).Adj]
    (hdisj : Spec.EdgeDisjoint G₁ G₂) (u : V) :
    (G₁ ⊔ G₂).degree u = G₁.degree u + G₂.degree u := by
  have hnb : (G₁ ⊔ G₂).neighborFinset u = G₁.neighborFinset u ∪ G₂.neighborFinset u := by
    ext v
    simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.sup_adj]
  have hd : Disjoint (G₁.neighborFinset u) (G₂.neighborFinset u) :=
    Finset.disjoint_left.mpr fun v hv1 hv2 =>
      hdisj u v ⟨(G₁.mem_neighborFinset u v).1 hv1, (G₂.mem_neighborFinset u v).1 hv2⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_union_of_disjoint hd,
      SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]

/-- Simple graph generated by a fixed-point-free involution on `A` (identity outside `A`). -/
def graphOfInv (inv : V → V) (hinv : Function.Involutive inv) : SimpleGraph V where
  Adj u v := v = inv u ∧ u ≠ v
  symm := ⟨by rintro u v ⟨rfl, hne⟩; exact ⟨(hinv u).symm, hne.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

instance instDecidableRelGraphOfInv (inv : V → V) (hinv : Function.Involutive inv) :
    DecidableRel (graphOfInv inv hinv).Adj := fun u v => by
  unfold graphOfInv; dsimp; infer_instance

lemma isPairingOn_graphOfInv (A : Finset V) (inv : V → V)
    (hinv : Function.Involutive inv)
    (hmem : ∀ u ∈ A, inv u ∈ A ∧ inv u ≠ u)
    (hout : ∀ u ∉ A, inv u = u) :
    Spec.IsPairingOn A (graphOfInv inv hinv) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro u v ⟨rfl, hne⟩
    have hu : u ∈ A := by by_contra hnu; exact hne (hout u hnu).symm
    exact ⟨hu, (hmem u hu).1⟩
  · intro u hu
    have hsing : (graphOfInv inv hinv).neighborFinset u = {inv u} := by
      ext v
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      dsimp [graphOfInv]
      exact ⟨fun h => h.1, fun h => ⟨h, h ▸ (hmem u hu).2.symm⟩⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hsing, Finset.card_singleton]
  · intro u hu
    have hemp : (graphOfInv inv hinv).neighborFinset u = ∅ := by
      ext v
      rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.notMem_empty, iff_false]
      dsimp [graphOfInv]
      rintro ⟨rfl, hne⟩
      exact hne (hout u hu).symm
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hemp, Finset.card_empty]

end CycleGadget

/-! ### Part 3: Strand-and-Switch Involution and Single-Switch Monotone Merging -/

section SwitchNetwork

abbrev SwitchIdx (s : ℕ) (m : Fin (s - 1) → ℕ) :=
  Fin (2 * s) ⊕ Σ i : Fin (s - 1), Fin (2 * m i)

/-- Explicit strand-and-switch pairing involution on `SwitchIdx s m` (`2 ≤ s`, `2 ≤ m i`). -/
def pairIdx {s : ℕ} (hs : 2 ≤ s) {m : Fin (s - 1) → ℕ} (hm : ∀ i, 2 ≤ m i) :
    SwitchIdx s m → SwitchIdx s m
  | Sum.inl t =>
    if _ : t.1 % 2 = 0 then
      if _ : t.1 / 2 = 0 then
        Sum.inr ⟨⟨0, by omega⟩, ⟨0, by have := hm ⟨0, by omega⟩; omega⟩⟩
      else
        Sum.inr ⟨⟨t.1 / 2 - 1, by omega⟩,
          ⟨m ⟨t.1 / 2 - 1, by omega⟩, by have := hm ⟨t.1 / 2 - 1, by omega⟩; omega⟩⟩
    else
      if _ : t.1 / 2 < s - 1 then
        Sum.inr ⟨⟨t.1 / 2, by omega⟩, ⟨1, by have := hm ⟨t.1 / 2, by omega⟩; omega⟩⟩
      else
        Sum.inr ⟨⟨s - 2, by omega⟩,
          ⟨2 * m ⟨s - 2, by omega⟩ - 1, by have := hm ⟨s - 2, by omega⟩; omega⟩⟩
  | Sum.inr ⟨i, k⟩ =>
    if _ : k.1 = 0 then
      if _ : i.1 = 0 then
        Sum.inl ⟨0, by omega⟩
      else
        Sum.inr ⟨⟨i.1 - 1, by omega⟩,
          ⟨2 * m ⟨i.1 - 1, by omega⟩ - 1, by have := hm ⟨i.1 - 1, by omega⟩; omega⟩⟩
    else if _ : k.1 = 1 then
      Sum.inl ⟨2 * i.1 + 1, by omega⟩
    else if _ : k.1 = m i then
      Sum.inl ⟨2 * (i.1 + 1), by omega⟩
    else if _ : k.1 = 2 * m i - 1 then
      if hilast : i.1 + 1 < s - 1 then
        Sum.inr ⟨⟨i.1 + 1, hilast⟩, ⟨0, by have := hm ⟨i.1 + 1, hilast⟩; omega⟩⟩
      else
        Sum.inl ⟨2 * (s - 1) + 1, by omega⟩
    else
      Sum.inr ⟨i, ⟨2 * m i - k.1, by have := hm i; omega⟩⟩

lemma switchIdx_inr_eq {s : ℕ} {m : Fin (s - 1) → ℕ}
    {i₁ i₂ : Fin (s - 1)} {k₁ : Fin (2 * m i₁)} {k₂ : Fin (2 * m i₂)}
    (hi : i₁.1 = i₂.1) (hk : k₁.1 = k₂.1) :
    (Sum.inr ⟨i₁, k₁⟩ : SwitchIdx s m) = Sum.inr ⟨i₂, k₂⟩ := by
  have h : i₁ = i₂ := Fin.ext hi
  subst h
  have hk' : k₁ = k₂ := Fin.ext hk
  subst hk'
  rfl

lemma pairIdx_involutive {s : ℕ} (hs : 2 ≤ s) {m : Fin (s - 1) → ℕ} (hm : ∀ i, 2 ≤ m i) :
    Function.Involutive (pairIdx hs hm) := by
  intro x
  cases x with
  | inl t =>
    simp only [pairIdx]
    split_ifs with hpar hr0 hrlast
    · simp only [↓reduceDIte]
      exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · have hmi := hm ⟨t.1 / 2 - 1, by omega⟩
      simp only [show m ⟨t.1 / 2 - 1, by omega⟩ ≠ 0 by omega,
        show m ⟨t.1 / 2 - 1, by omega⟩ ≠ 1 by omega, ↓reduceDIte]
      exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceDIte]
      exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · have hms := hm ⟨s - 2, by omega⟩
      simp only [show 2 * m ⟨s - 2, by omega⟩ - 1 ≠ 0 by omega,
        show 2 * m ⟨s - 2, by omega⟩ - 1 ≠ 1 by omega,
        show 2 * m ⟨s - 2, by omega⟩ - 1 ≠ m ⟨s - 2, by omega⟩ by omega,
        show ¬ (s - 2 + 1 < s - 1) by omega, ↓reduceDIte]
      exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
  | inr p =>
    rcases p with ⟨i, k⟩
    have hmi := hm i
    simp only [pairIdx]
    split_ifs with hk0 hi0 hk1 hkm hklast hilast
    · simp only [show (0 : ℕ) % 2 = 0 from rfl, show (0 : ℕ) / 2 = 0 from rfl, ↓reduceDIte]
      exact switchIdx_inr_eq (by dsimp; omega) (by dsimp; omega)
    · have hmp := hm ⟨i.1 - 1, by omega⟩
      simp only [show 2 * m ⟨i.1 - 1, by omega⟩ - 1 ≠ 0 by omega,
        show 2 * m ⟨i.1 - 1, by omega⟩ - 1 ≠ 1 by omega,
        show 2 * m ⟨i.1 - 1, by omega⟩ - 1 ≠ m ⟨i.1 - 1, by omega⟩ by omega,
        show i.1 - 1 + 1 < s - 1 by omega, ↓reduceDIte]
      exact switchIdx_inr_eq (by dsimp; omega) (by dsimp; omega)
    · simp only [show ¬ (2 * i.1 + 1) % 2 = 0 by omega,
        show (2 * i.1 + 1) / 2 < s - 1 by omega, ↓reduceDIte]
      exact switchIdx_inr_eq (by dsimp; omega) (by dsimp; omega)
    · simp only [show (2 * (i.1 + 1)) % 2 = 0 by omega,
        show (2 * (i.1 + 1)) / 2 ≠ 0 by omega, ↓reduceDIte]
      exact switchIdx_inr_eq (by dsimp; omega) (by
        have hi_eq : (⟨(2 * (i.1 + 1)) / 2 - 1, by omega⟩ : Fin (s - 1)) = i :=
          Fin.ext (by dsimp; omega)
        dsimp; rw [hi_eq]; omega)
    · simp only [show i.1 + 1 ≠ 0 by omega, ↓reduceDIte]
      exact switchIdx_inr_eq rfl (by dsimp; omega)
    · simp only [show ¬ (2 * (s - 1) + 1) % 2 = 0 by omega,
        show ¬ (2 * (s - 1) + 1) / 2 < s - 1 by omega, ↓reduceDIte]
      exact switchIdx_inr_eq (by dsimp; omega) (by
        have hi_eq : (⟨s - 2, by omega⟩ : Fin (s - 1)) = i := Fin.ext (by dsimp; omega)
        dsimp; rw [hi_eq]; omega)
    · simp only [show 2 * m i - k.1 ≠ 0 by omega, show 2 * m i - k.1 ≠ 1 by omega,
        show 2 * m i - k.1 ≠ m i by omega, show 2 * m i - k.1 ≠ 2 * m i - 1 by omega, ↓reduceDIte]
      exact switchIdx_inr_eq rfl (by dsimp; omega)

lemma pairIdx_ne_self {s : ℕ} (hs : 2 ≤ s) {m : Fin (s - 1) → ℕ} (hm : ∀ i, 2 ≤ m i)
    (x : SwitchIdx s m) : pairIdx hs hm x ≠ x := by
  cases x with
  | inl t =>
    simp only [pairIdx]; split_ifs <;> intro h <;> cases h
  | inr p =>
    rcases p with ⟨i, k⟩
    have hmi := hm i
    simp only [pairIdx]
    split_ifs with hk0 hi0 hk1 hkm hklast hilast
    · intro h; cases h
    · intro h
      have hv := congrArg (fun q : Σ j : Fin (s - 1), Fin (2 * m j) => q.1.1) (Sum.inr.inj h)
      dsimp at hv; omega
    · intro h; cases h
    · intro h; cases h
    · intro h
      have hv := congrArg (fun q : Σ j : Fin (s - 1), Fin (2 * m j) => q.1.1) (Sum.inr.inj h)
      dsimp at hv; omega
    · intro h; cases h
    · intro h
      have hfk : (⟨2 * m i - k.1, by omega⟩ : Fin (2 * m i)) = k :=
        eq_of_heq (Sigma.ext_iff.mp (Sum.inr.inj h)).2
      have hv := congrArg Fin.val hfk; dsimp at hv; omega

def switchMatching {V : Type} [DecidableEq V] {m : ℕ} (hm : 2 ≤ m)
    (c : Fin (2 * m) → V) (b : Bool) : SimpleGraph V :=
  if b then evenCycleOddMatching (by omega) c else evenCycleEvenMatching c

@[simp] lemma switchMatching_false {V : Type} [DecidableEq V] {m : ℕ} (hm : 2 ≤ m)
    (c : Fin (2 * m) → V) : switchMatching hm c false = evenCycleEvenMatching c := by
  simp [switchMatching]

@[simp] lemma switchMatching_true {V : Type} [DecidableEq V] {m : ℕ} (hm : 2 ≤ m)
    (c : Fin (2 * m) → V) : switchMatching hm c true = evenCycleOddMatching (by omega) c := by
  simp [switchMatching]

instance instDecidableRelSwitchMatching {V : Type} [DecidableEq V] {m : ℕ} (hm : 2 ≤ m)
    (c : Fin (2 * m) → V) (b : Bool) : DecidableRel (switchMatching hm c b).Adj := by
  cases b <;> dsimp [switchMatching] <;> infer_instance

lemma switchMatching_degree {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (hm : 2 ≤ m)
    (c : Fin (2 * m) → V) (hc : Function.Injective c) (b : Bool) (u : V) :
    (switchMatching hm c b).degree u = if u ∈ Set.range c then 1 else 0 := by
  cases b
  · have heq : (switchMatching hm c false).degree u = (evenCycleEvenMatching c).degree u := by
      simp only [← SimpleGraph.card_neighborSet_eq_degree]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by simp [switchMatching])
    rw [heq, evenCycleEvenMatching_degree c hc u]
  · have heq : (switchMatching hm c true).degree u = (evenCycleOddMatching (by omega) c).degree u := by
      simp only [← SimpleGraph.card_neighborSet_eq_degree]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by simp [switchMatching])
    rw [heq, evenCycleOddMatching_degree hm c hc u]

/-- Switch matching graph for a boolean configuration `cfg : Fin (s - 1) → Bool`. -/
def swGraph {V : Type} [DecidableEq V] {s : ℕ} {m : Fin (s - 1) → ℕ} (hm : ∀ i, 2 ≤ m i)
    (c : ∀ i : Fin (s - 1), Fin (2 * m i) → V) (cfg : Fin (s - 1) → Bool) : SimpleGraph V where
  Adj u v := ∃ i : Fin (s - 1), (switchMatching (hm i) (c i) (cfg i)).Adj u v
  symm := ⟨by rintro u v ⟨i, h⟩; exact ⟨i, h.symm⟩⟩
  loopless := ⟨by rintro u ⟨i, h⟩; exact (switchMatching (hm i) (c i) (cfg i)).loopless.irrefl u h⟩

instance instDecidableRelSwGraph {V : Type} [DecidableEq V] {s : ℕ}
    {m : Fin (s - 1) → ℕ} (hm : ∀ i, 2 ≤ m i)
    (c : ∀ i : Fin (s - 1), Fin (2 * m i) → V) (cfg : Fin (s - 1) → Bool) :
    DecidableRel (swGraph hm c cfg).Adj := fun u v => by
  unfold swGraph; dsimp; infer_instance

/-- Flipping a single straight switch `c` whose two sides lie in distinct components of
    a 2-regular graph `Base ⊔ M_straight` to `M_cross` preserves all existing reachability
    inside `V_all` and merges `c 0` with `c m`. -/
lemma flip_single_switch_merges_and_preserves
    {V : Type} [Fintype V] [DecidableEq V]
    (V_all : Finset V) {m : ℕ} (hm : 2 ≤ m)
    (c : Fin (2 * m) → V) (hc_inj : Function.Injective c)
    (hc_mem : ∀ k : Fin (2 * m), c k ∈ V_all)
    (Base : SimpleGraph V) [DecidableRel Base.Adj]
    (hBase_supp : ∀ u v : V, Base.Adj u v → u ∈ V_all ∧ v ∈ V_all)
    (hBase_disj_str : Spec.EdgeDisjoint Base (evenCycleEvenMatching c))
    (hBase_deg_out : ∀ u ∈ V_all, (∀ k : Fin (2 * m), c k ≠ u) → Base.degree u = 2)
    (hBase_deg_in : ∀ k : Fin (2 * m), Base.degree (c k) = 1)
    (hmirror : ∀ j : ℕ, (hj1 : 2 ≤ j) → (hj2 : j ≤ m - 1) →
      Base.Reachable (c ⟨j, by omega⟩) (c ⟨2 * m - j, by omega⟩))
    (hsep : ¬ (Base ⊔ evenCycleEvenMatching c).Reachable
      (c ⟨0, by omega⟩) (c ⟨m, by omega⟩)) :
    let Full₀ := Base ⊔ evenCycleEvenMatching c
    let Full₁ := Base ⊔ evenCycleOddMatching (by omega) c
    Full₁.Reachable (c ⟨0, by omega⟩) (c ⟨m, by omega⟩) ∧
    ∀ x y : V, x ∈ V_all → y ∈ V_all → Full₀.Reachable x y → Full₁.Reachable x y := by
  intro Full₀ Full₁
  have hMstr_le : evenCycleEvenMatching c ≤ Full₀ := le_sup_right
  have hMcross_le : evenCycleOddMatching (by omega) c ≤ Full₁ := le_sup_right
  have hBase_le0 : Base ≤ Full₀ := le_sup_left
  have hBase_le1 : Base ≤ Full₁ := le_sup_left
  have hFull0_supp : ∀ u v : V, Full₀.Adj u v → u ∈ V_all ∧ v ∈ V_all := by
    rintro u v (hB | ⟨_, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact hBase_supp u v hB
    · exact ⟨hc_mem _, hc_mem _⟩
    · exact ⟨hc_mem _, hc_mem _⟩
  have hFull0_deg : ∀ u ∈ V_all, Full₀.degree u = 2 := by
    intro u hu
    rw [degree_sup_of_edgeDisjoint Base (evenCycleEvenMatching c) hBase_disj_str u,
        evenCycleEvenMatching_degree c hc_inj u]
    by_cases hmem : u ∈ Set.range c
    · rcases hmem with ⟨k, rfl⟩; simp only [Set.mem_range_self, ↓reduceIte, hBase_deg_in k]
    · simp only [hmem, ↓reduceIte, add_zero]; exact hBase_deg_out u hu (fun k hk => hmem ⟨k, hk⟩)
  have hstr_reach := gadget_straight_reach hm c hc_inj Full₀ hMstr_le
    (fun j hj1 hj2 => (hmirror j hj1 hj2).mono hBase_le0)
  have hcross_reach := gadget_cross_reach hm c hc_inj Full₁ hMcross_le
    (fun j hj1 hj2 => (hmirror j hj1 hj2).mono hBase_le1)
  let : DecidableRel Full₀.Reachable := Classical.decRel _
  set K₁ : Finset V := V_all.filter (fun v => Full₀.Reachable (c ⟨0, by omega⟩) v)
  set K₂ : Finset V := V_all.filter (fun v => Full₀.Reachable (c ⟨m, by omega⟩) v)
  have hK₁_sub : K₁ ⊆ V_all := Finset.filter_subset _ _
  have hK₂_sub : K₂ ⊆ V_all := Finset.filter_subset _ _
  have hc0K₁ : c ⟨0, by omega⟩ ∈ K₁ := Finset.mem_filter.mpr ⟨hc_mem _, .refl _⟩
  have hc1K₁ : c ⟨1, by omega⟩ ∈ K₁ := Finset.mem_filter.mpr ⟨hc_mem _, hstr_reach.1⟩
  have hcmK₂ : c ⟨m, by omega⟩ ∈ K₂ := Finset.mem_filter.mpr ⟨hc_mem _, .refl _⟩
  have hK₁_closed : ∀ x y : V, x ∈ K₁ → Full₀.Adj x y → y ∈ K₁ := fun _ y hx h =>
    Finset.mem_filter.mpr ⟨(hFull0_supp _ y h).2, (Finset.mem_filter.mp hx).2.trans h.reachable⟩
  have hK₂_closed : ∀ x y : V, x ∈ K₂ → Full₀.Adj x y → y ∈ K₂ := fun _ y hx h =>
    Finset.mem_filter.mpr ⟨(hFull0_supp _ y h).2, (Finset.mem_filter.mp hx).2.trans h.reachable⟩
  have hFull0_K₁_deg : ∀ u : (K₁ : Set V), (Full₀.induce (K₁ : Set V)).degree u = 2 := fun u =>
    (induce_deg_eq_of_closed Full₀ K₁ hK₁_closed u).trans (hFull0_deg u.1 (hK₁_sub u.2))
  have hadj01 : (Full₀.induce (K₁ : Set V)).Adj ⟨c ⟨0, by omega⟩, hc0K₁⟩ ⟨c ⟨1, by omega⟩, hc1K₁⟩ :=
    hMstr_le ⟨fun hEq => by have hv := congrArg Fin.val (hc_inj hEq); dsimp at hv; omega,
              ⟨0, by omega⟩, Or.inl ⟨rfl, rfl⟩⟩
  rcases exists_cycle_spanning_component_of_two_regular_edge
      (Full₀.induce (K₁ : Set V)) hFull0_K₁_deg hadj01 with ⟨q₁, _, hnot01, hsupp₁⟩
  have hq₁_in_Base : ∀ e ∈ q₁.edges, ∀ x y : (K₁ : Set V), e = s(x, y) → Base.Adj x.1 y.1 := by
    intro e he x y hxy
    have hF : Full₀.Adj x.1 y.1 := by have hm := q₁.edges_subset_edgeSet he; rwa [hxy] at hm
    rcases hF with hB | ⟨_, t, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
    · exact hB
    · exfalso
      by_cases ht0 : t.1 = 0
      · have hs_eq : s(⟨c ⟨0, by omega⟩, hc0K₁⟩, ⟨c ⟨1, by omega⟩, hc1K₁⟩) = e := by
          rw [hxy, Sym2.eq_iff]; left
          constructor <;> apply Subtype.ext <;> dsimp
          · rw [hx]; congr 1; exact Fin.ext (by dsimp; omega)
          · rw [hy]; congr 1; exact Fin.ext (by dsimp; omega)
        exact hnot01 (hs_eq.symm ▸ he)
      · have hxK₂ : x.1 ∈ K₂ := Finset.mem_filter.mpr
          ⟨hK₁_sub x.2, by rw [hx]; exact hstr_reach.2 ⟨2 * t.1, by omega⟩ (by dsimp; omega)⟩
        exact hsep ((Finset.mem_filter.mp x.2).2.trans (Finset.mem_filter.mp hxK₂).2.symm)
    · exfalso
      by_cases ht0 : t.1 = 0
      · have hs_eq : s(⟨c ⟨0, by omega⟩, hc0K₁⟩, ⟨c ⟨1, by omega⟩, hc1K₁⟩) = e := by
          rw [hxy, Sym2.eq_iff]; right
          constructor <;> apply Subtype.ext <;> dsimp
          · rw [hy]; congr 1; exact Fin.ext (by dsimp; omega)
          · rw [hx]; congr 1; exact Fin.ext (by dsimp; omega)
        exact hnot01 (hs_eq.symm ▸ he)
      · have hxK₂ : x.1 ∈ K₂ := Finset.mem_filter.mpr
          ⟨hK₁_sub x.2, by rw [hx]; exact hstr_reach.2 ⟨2 * t.1 + 1, by omega⟩ (by dsimp; omega)⟩
        exact hsep ((Finset.mem_filter.mp x.2).2.trans (Finset.mem_filter.mp hxK₂).2.symm)
  have hBase_walk_K₁ : ∀ {u v : (K₁ : Set V)} (w : (Full₀.induce (K₁ : Set V)).Walk u v),
      (∀ e ∈ w.edges, ∀ x y : (K₁ : Set V), e = s(x, y) → Base.Adj x.1 y.1) →
      Base.Reachable u.1 v.1 := by
    intro u v w hw
    induction w with
    | nil => exact .refl _
    | cons _ _ ih =>
      exact (hw _ (List.mem_cons_self ..) _ _ rfl).reachable.trans
        (ih fun e he => hw e (List.mem_cons_of_mem _ he))
  have hK₁_Base_reach : ∀ x ∈ K₁, Base.Reachable (c ⟨0, by omega⟩) x := by
    intro x hx
    have hreach_ind := induce_reachable_of_closed Full₀ K₁ hK₁_closed hc0K₁ hx (Finset.mem_filter.mp hx).2
    have hx_supp : ⟨x, hx⟩ ∈ (SimpleGraph.Walk.cons hadj01 q₁).support := (hsupp₁ _).2 hreach_ind
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx_supp
    rcases hx_supp with hEq | hxq₁
    · have hx0 : x = c ⟨0, by omega⟩ := congrArg Subtype.val hEq
      rw [hx0]
    · exact (hBase_walk_K₁ (q₁.dropUntil ⟨x, hx⟩ hxq₁) (fun e he =>
        hq₁_in_Base e (SimpleGraph.Walk.edges_dropUntil_subset_edges q₁ hxq₁ he))).symm
  have hFull0_K₂_deg : ∀ u : (K₂ : Set V), (Full₀.induce (K₂ : Set V)).degree u = 2 := fun u =>
    (induce_deg_eq_of_closed Full₀ K₂ hK₂_closed u).trans (hFull0_deg u.1 (hK₂_sub u.2))
  have hFull0_K₂_conn : (Full₀.induce (K₂ : Set V)).Connected :=
    @SimpleGraph.Connected.mk _ _
      (fun x y => induce_reachable_of_closed Full₀ K₂ hK₂_closed x.2 y.2
        ((Finset.mem_filter.mp x.2).2.symm.trans (Finset.mem_filter.mp y.2).2))
      ⟨⟨c ⟨m, by omega⟩, hcmK₂⟩⟩
  have hBase_K₂_acyc : (Base.induce (K₂ : Set V)).IsAcyclic := by
    refine acyclic_of_proper_le_connected_two_regular (Full₀.induce (K₂ : Set V))
      (Base.induce (K₂ : Set V)) hFull0_K₂_conn hFull0_K₂_deg (fun _ _ h => hBase_le0 h) ?_
    have hx : c ⟨2 * m - 2, by omega⟩ ∈ K₂ :=
      Finset.mem_filter.mpr ⟨hc_mem _, hstr_reach.2 ⟨2 * m - 2, by omega⟩ (by dsimp; omega)⟩
    have hy : c ⟨2 * m - 1, by omega⟩ ∈ K₂ :=
      Finset.mem_filter.mpr ⟨hc_mem _, hstr_reach.2 ⟨2 * m - 1, by omega⟩ (by dsimp; omega)⟩
    have hM : (evenCycleEvenMatching c).Adj (c ⟨2 * m - 2, by omega⟩) (c ⟨2 * m - 1, by omega⟩) :=
      ⟨fun hEq => by have hv := congrArg Fin.val (hc_inj hEq); dsimp at hv; omega,
       ⟨m - 1, by omega⟩, Or.inl ⟨congrArg c (Fin.ext (by dsimp; omega)),
         congrArg c (Fin.ext (by dsimp; omega))⟩⟩
    exact ⟨⟨_, hx⟩, ⟨_, hy⟩, hMstr_le hM, fun hB => hBase_disj_str _ _ ⟨hB, hM⟩⟩
  let BaseK2 : SimpleGraph V := Base ⊓ SimpleGraph.fromRel (fun x y => x ∈ K₂ ∧ y ∈ K₂)
  have hBaseK2_adj : ∀ u v : V, BaseK2.Adj u v ↔ Base.Adj u v ∧ u ∈ K₂ ∧ v ∈ K₂ := fun u v => by
    simp only [BaseK2, SimpleGraph.inf_adj, SimpleGraph.fromRel_adj]
    exact ⟨by rintro ⟨hB, _, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩ <;> exact ⟨hB, hu, hv⟩,
           fun ⟨hB, hu, hv⟩ => ⟨hB, hB.ne, Or.inl ⟨hu, hv⟩⟩⟩
  have hBaseK2_closed : ∀ u v : V, u ∈ K₂ → Base.Adj u v → v ∈ K₂ := fun u v hu hB =>
    Finset.mem_filter.mpr ⟨(hBase_supp u v hB).2, (Finset.mem_filter.mp hu).2.trans (hBase_le0 hB).reachable⟩
  have hBaseK2_deg : ∀ u ∈ K₂, BaseK2.degree u = Base.degree u := by
    intro u hu
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext v
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset, hBaseK2_adj]
    exact ⟨fun h => h.1, fun h => ⟨h, hu, hBaseK2_closed u v hu h⟩⟩
  have hBaseK2_acyc : BaseK2.IsAcyclic := by
    intro u p hp
    have huK₂ : u ∈ K₂ := by
      cases p with
      | nil => exact (hp.ne_nil rfl).elim
      | cons h _ => exact ((hBaseK2_adj _ _).mp h).2.1
    have hsupp_K₂ : ∀ x ∈ p.support, x ∈ K₂ := by
      intro x hx
      have hlift : ∀ {a b : V} (w : BaseK2.Walk a b), a ∈ K₂ → ∀ z ∈ w.support, z ∈ K₂ := by
        intro a b w ha z hz
        induction w with
        | nil => rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; rwa [hz]
        | cons h' _ ih =>
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz'
          · exact ha
          · exact ih ((hBaseK2_adj _ _).mp h').2.2 hz'
      exact hlift p huK₂ x hx
    let pBase := p.mapLe (fun _ _ h => ((hBaseK2_adj _ _).mp h).1)
    have hsupp_map : ∀ x ∈ pBase.support, x ∈ K₂ := by
      intro x hx
      rw [SimpleGraph.Walk.support_map] at hx
      exact hsupp_K₂ x (by simpa using hx)
    let p' := pBase.induce (K₂ : Set V) hsupp_map
    have hp'_cyc : p'.IsCycle := by
      have hmap : p'.map (SimpleGraph.Embedding.induce (K₂ : Set V)).toHom = pBase :=
        SimpleGraph.Walk.map_induce pBase hsupp_map
      exact (SimpleGraph.Walk.isCycle_map_iff_of_injective Subtype.val_injective).1
        (by rw [hmap]; exact (SimpleGraph.Walk.isCycle_mapLe _).2 hp)
    exact hBase_K₂_acyc p' hp'_cyc
  let A₂ : Finset V := (Finset.univ.filter (fun k : Fin (2 * m) => 2 ≤ k.1)).image c
  have hA₂_sub : A₂ ⊆ K₂ := fun v hv => by
    rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩
    exact Finset.mem_filter.mpr ⟨hc_mem k, hstr_reach.2 k (Finset.mem_filter.mp hk).2⟩
  have hBaseK2_degA : ∀ u ∈ A₂, BaseK2.degree u = 1 := fun u hu => by
    rw [hBaseK2_deg u (hA₂_sub hu)]
    rcases Finset.mem_image.mp hu with ⟨k, _, rfl⟩; exact hBase_deg_in k
  have hBaseK2_degK : ∀ u ∈ K₂ \ A₂, BaseK2.degree u = 2 := by
    intro u hu
    rcases Finset.mem_sdiff.mp hu with ⟨huK₂, huA₂⟩
    rw [hBaseK2_deg u huK₂]
    refine hBase_deg_out u (hK₂_sub huK₂) (fun k hk => ?_)
    by_cases hk2 : 2 ≤ k.1
    · exact huA₂ (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk2⟩, hk⟩)
    · have hkK₁ : c k ∈ K₁ := by
        have : k.1 = 0 ∨ k.1 = 1 := by omega
        rcases this with h0 | h1
        · rw [show k = ⟨0, by omega⟩ from Fin.ext h0]; exact hc0K₁
        · rw [show k = ⟨1, by omega⟩ from Fin.ext h1]; exact hc1K₁
      rw [hk] at hkK₁
      exact hsep ((Finset.mem_filter.mp hkK₁).2.trans (Finset.mem_filter.mp huK₂).2.symm)
  have hBaseK2_supp : ∀ u v : V, BaseK2.Adj u v → u ∈ K₂ ∧ v ∈ K₂ :=
    fun u v h => ((hBaseK2_adj u v).mp h).2
  have hBaseK2_le_Base : BaseK2 ≤ Base := fun u v h => ((hBaseK2_adj u v).mp h).1
  have hBase_to_BaseK2 : ∀ u v : V, u ∈ K₂ → Base.Reachable u v → BaseK2.Reachable u v := by
    intro u v hu hr; rcases hr with ⟨w⟩
    induction w with
    | nil => exact .refl _
    | cons h _ ih =>
      have hmid := hBaseK2_closed _ _ hu h
      exact (SimpleGraph.Adj.reachable ((hBaseK2_adj _ _).mpr ⟨h, hu, hmid⟩)).trans (ih hmid)
  have hK₂_reach_A₂ : ∀ x ∈ K₂, ∃ a ∈ A₂, Base.Reachable a x := fun x hx => by
    rcases acyclic_reachable_from_deg_one BaseK2 K₂ A₂ hBaseK2_supp hBaseK2_degA hBaseK2_degK
        hBaseK2_acyc x hx with ⟨a, ha, hr⟩
    exact ⟨a, ha, hr.mono hBaseK2_le_Base⟩
  have hBase_cm_last : Base.Reachable (c ⟨m, by omega⟩) (c ⟨2 * m - 1, by omega⟩) := by
    let : DecidableRel BaseK2.Reachable := Classical.decRel _
    have hcard2 := acyclic_component_inter_deg_one_card_eq_two BaseK2 K₂ A₂
      hBaseK2_supp hBaseK2_degA hBaseK2_degK hBaseK2_acyc (c ⟨m, by omega⟩) hcmK₂
    have hcm_A₂ : c ⟨m, by omega⟩ ∈ A₂ :=
      Finset.mem_image.mpr ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩
    have hcm_mem : c ⟨m, by omega⟩ ∈ (K₂.filter (fun v => BaseK2.Reachable (c ⟨m, by omega⟩) v)) ∩ A₂ :=
      Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hcmK₂, .refl _⟩, hcm_A₂⟩
    have hpos : 0 < (((K₂.filter (fun v => BaseK2.Reachable (c ⟨m, by omega⟩) v)) ∩ A₂).erase
        (c ⟨m, by omega⟩)).card := by rw [Finset.card_erase_of_mem hcm_mem]; omega
    rcases Finset.card_pos.mp hpos with ⟨a, ha⟩
    have hane : a ≠ c ⟨m, by omega⟩ := (Finset.mem_erase.mp ha).1
    rcases Finset.mem_inter.mp (Finset.mem_erase.mp ha).2 with ⟨haK, haA₂⟩
    have hreach_ma : BaseK2.Reachable (c ⟨m, by omega⟩) a := (Finset.mem_filter.mp haK).2
    rcases Finset.mem_image.mp haA₂ with ⟨k, hk, rfl⟩
    have hk2 : 2 ≤ k.1 := (Finset.mem_filter.mp hk).2
    have hkm_ne : k.1 ≠ m := fun h => hane (congrArg c (Fin.ext h))
    by_cases hklast : k.1 = 2 * m - 1
    · rw [show k = ⟨2 * m - 1, by omega⟩ from Fin.ext hklast] at hreach_ma
      exact hreach_ma.mono hBaseK2_le_Base
    · exfalso
      let j : ℕ := if k.1 < m then k.1 else 2 * m - k.1
      have hj2 : 2 ≤ j := by dsimp [j]; split_ifs <;> omega
      have hjm : j ≤ m - 1 := by dsimp [j]; split_ifs <;> omega
      have hj_mem : c ⟨j, by omega⟩ ∈ A₂ :=
        Finset.mem_image.mpr ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj2⟩, rfl⟩
      have h2mj_mem : c ⟨2 * m - j, by omega⟩ ∈ A₂ :=
        Finset.mem_image.mpr ⟨⟨2 * m - j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
      have hmir : BaseK2.Reachable (c ⟨j, by omega⟩) (c ⟨2 * m - j, by omega⟩) :=
        hBase_to_BaseK2 _ _ (hA₂_sub hj_mem) (hmirror j hj2 hjm)
      have hj_ne : c ⟨j, by omega⟩ ≠ c ⟨2 * m - j, by omega⟩ := fun hEq => by
        have hv := congrArg Fin.val (hc_inj hEq); dsimp at hv; omega
      have hreach_jm : BaseK2.Reachable (c ⟨j, by omega⟩) (c ⟨m, by omega⟩) := by
        by_cases hlt : k.1 < m
        · rw [show (⟨j, by omega⟩ : Fin (2 * m)) = k from Fin.ext (by dsimp [j]; simp [hlt])]
          exact hreach_ma.symm
        · rw [← show (⟨2 * m - j, by omega⟩ : Fin (2 * m)) = k from
                Fin.ext (by dsimp [j]; simp [hlt]; omega)] at hreach_ma
          exact hmir.trans hreach_ma.symm
      rcases acyclic_deg_one_reachable_unique_partner BaseK2 K₂ A₂ hA₂_sub
          hBaseK2_supp hBaseK2_degA hBaseK2_degK hBaseK2_acyc
          hj_mem h2mj_mem hcm_A₂ hj_ne hmir hreach_jm with h1 | h2
      · have hv := congrArg Fin.val (hc_inj h1); dsimp at hv; omega
      · have hv := congrArg Fin.val (hc_inj h2); dsimp at hv; omega
  -- Step C: Assemble reachability in `Full₁ = Base ⊔ M_cross`.
  have hFull1_0m : Full₁.Reachable (c ⟨0, by omega⟩) (c ⟨m, by omega⟩) :=
    hcross_reach.1.trans (hBase_cm_last.mono hBase_le1).symm
  have hFull1_K₁ : ∀ x ∈ K₁, Full₁.Reachable (c ⟨0, by omega⟩) x :=
    fun x hx => (hK₁_Base_reach x hx).mono hBase_le1
  have hFull1_K₂ : ∀ x ∈ K₂, Full₁.Reachable (c ⟨0, by omega⟩) x := by
    intro x hx
    rcases hK₂_reach_A₂ x hx with ⟨a, ha, hr⟩
    rcases Finset.mem_image.mp ha with ⟨k, hk, rfl⟩
    have hk2 : 2 ≤ k.1 := (Finset.mem_filter.mp hk).2
    have h0a : Full₁.Reachable (c ⟨0, by omega⟩) (c k) := by
      by_cases hlast : k.1 = 2 * m - 1
      · rw [show k = ⟨2 * m - 1, by omega⟩ from Fin.ext hlast]; exact hcross_reach.1
      · exact hFull1_0m.trans (hcross_reach.2 k (by omega) (by omega))
    exact h0a.trans (hr.mono hBase_le1)
  refine ⟨hFull1_0m, fun x y hx hy hxy => ?_⟩
  by_cases hx1 : x ∈ K₁
  · exact (hFull1_K₁ x hx1).symm.trans
      (hFull1_K₁ y (Finset.mem_filter.mpr ⟨hy, (Finset.mem_filter.mp hx1).2.trans hxy⟩))
  · by_cases hx2 : x ∈ K₂
    · exact (hFull1_K₂ x hx2).symm.trans
        (hFull1_K₂ y (Finset.mem_filter.mpr ⟨hy, (Finset.mem_filter.mp hx2).2.trans hxy⟩))
    · rcases hxy with ⟨w⟩
      have hwalk : ∀ {a b : V} (r : Full₀.Walk a b), a ∈ V_all → a ∉ K₁ → a ∉ K₂ →
          Full₁.Reachable a b := by
        intro a b r ha ha1 ha2
        induction r with
        | nil => exact .refl _
        | @cons u v _ h _ ih =>
          have hB : Base.Adj u v := by
            rcases h with hB | ⟨_, t, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
            · exact hB
            · exfalso
              by_cases ht0 : t.1 = 0
              · apply ha1; rw [show (⟨2 * t.1, by omega⟩ : Fin (2 * m)) = ⟨0, by omega⟩ from
                  Fin.ext (by dsimp; omega)]; exact hc0K₁
              · exact ha2 (Finset.mem_filter.mpr
                  ⟨hc_mem _, hstr_reach.2 ⟨2 * t.1, by omega⟩ (by dsimp; omega)⟩)
            · exfalso
              by_cases ht0 : t.1 = 0
              · apply ha1; rw [show (⟨2 * t.1 + 1, by omega⟩ : Fin (2 * m)) = ⟨1, by omega⟩ from
                  Fin.ext (by dsimp; omega)]; exact hc1K₁
              · exact ha2 (Finset.mem_filter.mpr
                  ⟨hc_mem _, hstr_reach.2 ⟨2 * t.1 + 1, by omega⟩ (by dsimp; omega)⟩)
          have hmid1 : v ∉ K₁ := fun hm1 =>
            ha1 (Finset.mem_filter.mpr ⟨ha, (Finset.mem_filter.mp hm1).2.trans (hBase_le0 hB).symm.reachable⟩)
          have hmid2 : v ∉ K₂ := fun hm2 =>
            ha2 (Finset.mem_filter.mpr ⟨ha, (Finset.mem_filter.mp hm2).2.trans (hBase_le0 hB).symm.reachable⟩)
          exact (hBase_le1 hB).reachable.trans (ih (hBase_supp u v hB).2 hmid1 hmid2)
      exact hwalk w hx hx1 hx2

end SwitchNetwork

lemma edgeDisjoint_of_nonempty_interior {V : Type} [DecidableEq V]
    (P₀ C Z U_out : Finset V) (Q F_out : SimpleGraph V)
    (hQsupp : ∀ u v : V, Q.Adj u v → u ∈ (P₀ ∪ C) ∪ Z ∧ v ∈ (P₀ ∪ C) ∪ Z)
    (hQnonempty : ∀ u v : V, Q.Adj u v → ¬ (u ∈ P₀ ∪ C ∧ v ∈ P₀ ∪ C))
    (hdisjU : Disjoint U_out (C ∪ Z))
    (hFsupp : ∀ u v : V, F_out.Adj u v → u ∈ U_out ∧ v ∈ U_out) :
    Spec.EdgeDisjoint Q F_out := by
  rintro u v ⟨hQ, hF⟩
  have hmem : ∀ x, x ∈ (P₀ ∪ C) ∪ Z → x ∈ U_out → x ∈ P₀ ∪ C := fun x hxQ hxU => by
    rcases Finset.mem_union.mp hxQ with h1 | hZ
    · exact h1
    · exact (Finset.disjoint_left.mp hdisjU hxU (Finset.mem_union_right C hZ)).elim
  exact hQnonempty u v hQ
    ⟨hmem u (hQsupp u v hQ).1 (hFsupp u v hF).1, hmem v (hQsupp u v hQ).2 (hFsupp u v hF).2⟩

theorem lemma72_main : Spec.Prop_Lemma72 := by
  intro V _ _ s P₀ Cyc _ CVert hs hP₀ hdisjP hdisjC heven hCycSupp hCycDeg hCycConn
  set C : Finset V := Finset.univ.biUnion CVert
  by_cases hs2 : 2 ≤ s
  · -- Case `2 ≤ s`: strand-and-switch network on `s - 1` even cycles.
    let eP : Fin (2 * s) ≃ (P₀ : Set V) :=
      (Fintype.equivFinOfCardEq (by rw [card_coe_set, hP₀])).symm
    let m : Fin (s - 1) → ℕ := fun i => (CVert i).card / 2
    have hm : ∀ i, 2 ≤ m i := fun i => by have := (heven i).2; dsimp [m]; omega
    have hex_enum : ∀ i : Fin (s - 1),
        ∃ (c : Fin (2 * m i) → V),
          Function.Injective c ∧
          (∀ k : Fin (2 * m i), c k ∈ CVert i) ∧
          (∀ u ∈ CVert i, ∃ k : Fin (2 * m i), c k = u) ∧
          (∀ k : Fin (2 * m i),
            (Cyc i).Adj (c k) (c ⟨(k.1 + 1) % (2 * m i), Nat.mod_lt _ (by have := hm i; omega)⟩)) :=
      fun i => exists_cyclic_enum_of_even_cycle (Cyc i) (CVert i)
        (heven i).1 (heven i).2 (hCycSupp i) (hCycDeg i) (hCycConn i)
    choose c hc_inj hc_mem hc_surj hc_adj using hex_enum
    have hM_le_Cyc : ∀ (i : Fin (s - 1)) (b : Bool), switchMatching (hm i) (c i) b ≤ Cyc i :=
      fun i b => by
        have h := evenCycleMatchings_le_cyc (hm i) (Cyc i) (c i) (hc_adj i)
        cases b <;> [exact h.1; exact h.2]
    let toVert : SwitchIdx s m → V
      | Sum.inl t => (eP t).1
      | Sum.inr ⟨i, k⟩ => c i k
    have htoVert_mem : ∀ x : SwitchIdx s m, toVert x ∈ P₀ ∪ C := by
      intro x
      cases x with
      | inl t => exact Finset.mem_union_left C (eP t).2
      | inr p =>
        exact Finset.mem_union_right P₀ (Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ _, hc_mem p.1 p.2⟩)
    have htoVert_inj : Function.Injective toVert := by
      intro x y hxy
      cases x with
      | inl t₁ =>
        cases y with
        | inl t₂ => exact congrArg Sum.inl (eP.injective (Subtype.ext hxy))
        | inr p₂ =>
          exfalso; dsimp [toVert] at hxy
          exact Finset.disjoint_left.mp (hdisjP p₂.1) (hc_mem p₂.1 p₂.2) (by rw [← hxy]; exact (eP t₁).2)
      | inr p₁ =>
        cases y with
        | inl t₂ =>
          exfalso; dsimp [toVert] at hxy
          exact Finset.disjoint_left.mp (hdisjP p₁.1) (hc_mem p₁.1 p₁.2) (by rw [hxy]; exact (eP t₂).2)
        | inr p₂ =>
          dsimp [toVert] at hxy
          have hi : p₁.1 = p₂.1 := by
            by_contra hne
            exact Finset.disjoint_left.mp (hdisjC p₁.1 p₂.1 hne) (hc_mem p₁.1 p₁.2) (by rw [hxy]; exact hc_mem p₂.1 p₂.2)
          rcases p₁ with ⟨i₁, k₁⟩; rcases p₂ with ⟨i₂, k₂⟩
          dsimp at hi hxy; subst hi
          exact congrArg Sum.inr (congrArg (Sigma.mk i₁) (hc_inj i₁ hxy))
    have htoVert_surj : ∀ u ∈ P₀ ∪ C, ∃ x : SwitchIdx s m, toVert x = u := by
      intro u hu
      rcases Finset.mem_union.mp hu with huP | huC
      · exact ⟨Sum.inl (eP.symm ⟨u, huP⟩), congrArg Subtype.val (eP.apply_symm_apply ⟨u, huP⟩)⟩
      · rcases Finset.mem_biUnion.mp huC with ⟨i, _, hui⟩
        rcases hc_surj i u hui with ⟨k, rfl⟩
        exact ⟨Sum.inr ⟨i, k⟩, rfl⟩
    let eAll : SwitchIdx s m ≃ ((P₀ ∪ C : Finset V) : Set V) :=
      Equiv.ofBijective (fun x => ⟨toVert x, htoVert_mem x⟩)
        ⟨fun _ _ h => htoVert_inj (congrArg Subtype.val h),
         fun ⟨u, hu⟩ => by rcases htoVert_surj u hu with ⟨x, hx⟩; exact ⟨x, Subtype.ext hx⟩⟩
    let invV : V → V := fun u =>
      if hu : u ∈ P₀ ∪ C then (eAll (pairIdx hs2 hm (eAll.symm ⟨u, hu⟩))).1 else u
    have hinvV_apply : ∀ x : SwitchIdx s m, invV (toVert x) = toVert (pairIdx hs2 hm x) := by
      intro x
      dsimp [invV]
      simp only [htoVert_mem x, ↓reduceDIte]
      have hsymm : eAll.symm ⟨toVert x, htoVert_mem x⟩ = x := eAll.symm_apply_apply x
      rw [hsymm]; rfl
    have hinvV_invol : Function.Involutive invV := by
      intro u
      by_cases hu : u ∈ P₀ ∪ C
      · rcases htoVert_surj u hu with ⟨x, rfl⟩
        rw [hinvV_apply, hinvV_apply, pairIdx_involutive hs2 hm x]
      · simp only [invV, hu, ↓reduceDIte]
    have hinvV_mem : ∀ u ∈ P₀ ∪ C, invV u ∈ P₀ ∪ C ∧ invV u ≠ u := by
      intro u hu
      rcases htoVert_surj u hu with ⟨x, rfl⟩
      rw [hinvV_apply]
      exact ⟨htoVert_mem _, fun h => pairIdx_ne_self hs2 hm x (htoVert_inj h)⟩
    have hinvV_out : ∀ u ∉ P₀ ∪ C, invV u = u := fun u hu => by simp only [invV, hu, ↓reduceDIte]
    let Pair : SimpleGraph V := graphOfInv invV hinvV_invol
    have hPair_toVert : ∀ x : SwitchIdx s m, Pair.Adj (toVert x) (toVert (pairIdx hs2 hm x)) :=
      fun x => ⟨(hinvV_apply x).symm, fun h => pairIdx_ne_self hs2 hm x (htoVert_inj h.symm)⟩
    refine ⟨Pair, inferInstance, isPairingOn_graphOfInv (P₀ ∪ C) invV hinvV_invol hinvV_mem hinvV_out, ?_⟩
    intro Q _ Z hdisjZ hQsupp hQnonempty hQdeg1 hQdeg2 hQdeg0 hQpair hQacyc
      F_out _ U_out hP₀U hdisjU hFsupp hFdeg1 hFdeg2 hFdeg0 hFacyc
    have hdisj_QF : Spec.EdgeDisjoint Q F_out :=
      edgeDisjoint_of_nonempty_interior P₀ C Z U_out Q F_out hQsupp hQnonempty hdisjU hFsupp
    have hSw_le_Cyc : ∀ cfg u v, (swGraph hm c cfg).Adj u v → ∃ i, (Cyc i).Adj u v :=
      fun cfg u v ⟨i, h⟩ => ⟨i, hM_le_Cyc i (cfg i) h⟩
    have hdisj_QSw : ∀ cfg, Spec.EdgeDisjoint Q (swGraph hm c cfg) := fun cfg u v ⟨hQ, hSw⟩ => by
      rcases hSw_le_Cyc cfg u v hSw with ⟨i, hCyc⟩
      exact hQnonempty u v hQ
        ⟨Finset.mem_union_right P₀ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (hCycSupp i u v hCyc).1⟩),
         Finset.mem_union_right P₀ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (hCycSupp i u v hCyc).2⟩)⟩
    have hdisj_FSw : ∀ cfg, Spec.EdgeDisjoint F_out (swGraph hm c cfg) := fun cfg u v ⟨hF, hSw⟩ => by
      rcases hSw_le_Cyc cfg u v hSw with ⟨i, hCyc⟩
      exact Finset.disjoint_left.mp hdisjU (hFsupp u v hF).1
        (Finset.mem_union_left Z (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (hCycSupp i u v hCyc).1⟩))
    have hSw_deg_in : ∀ cfg u, u ∈ C → (swGraph hm c cfg).degree u = 1 := by
      intro cfg u huC
      rcases Finset.mem_biUnion.mp huC with ⟨i, _, hui⟩
      rcases hc_surj i u hui with ⟨k, rfl⟩
      have hnb : (swGraph hm c cfg).neighborFinset (c i k) =
          (switchMatching (hm i) (c i) (cfg i)).neighborFinset (c i k) := by
        ext v; rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
        refine ⟨fun ⟨j, hj⟩ => ?_, fun h => ⟨i, h⟩⟩
        have hji : j = i := by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisjC j i hne)
            (hCycSupp j _ v (hM_le_Cyc j (cfg j) hj)).1 (hc_mem i k)
        subst hji; exact hj
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, SimpleGraph.card_neighborFinset_eq_degree,
          switchMatching_degree (hm i) (c i) (hc_inj i) (cfg i)]
      simp only [Set.mem_range_self, ↓reduceIte]
    have hSw_deg_out : ∀ cfg u, u ∉ C → (swGraph hm c cfg).degree u = 0 := by
      intro cfg u huC
      have hemp : (swGraph hm c cfg).neighborFinset u = ∅ := by
        ext v; rw [SimpleGraph.mem_neighborFinset]; simp only [Finset.notMem_empty, iff_false]
        intro hSw; rcases hSw_le_Cyc cfg u v hSw with ⟨i, hCyc⟩
        exact huC (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (hCycSupp i u v hCyc).1⟩)
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hemp, Finset.card_empty]
    set V_all : Finset V := U_out ∪ C ∪ Z
    have hcV : ∀ i k, c i k ∈ V_all := fun i k =>
      Finset.mem_union_left Z (Finset.mem_union_right U_out
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hc_mem i k⟩))
    let Full : (Fin (s - 1) → Bool) → SimpleGraph V := fun cfg => Q ⊔ F_out ⊔ swGraph hm c cfg
    have hFull_supp : ∀ cfg u v, (Full cfg).Adj u v → u ∈ V_all ∧ v ∈ V_all := by
      intro cfg u v h
      rcases h with (hQ | hF) | hSw
      · have hsub : (P₀ ∪ C) ∪ Z ⊆ V_all := by
          intro x hx
          rcases Finset.mem_union.mp hx with h1 | hZ
          · rcases Finset.mem_union.mp h1 with hP | hC
            · exact Finset.mem_union_left Z (Finset.mem_union_left C (hP₀U hP))
            · exact Finset.mem_union_left Z (Finset.mem_union_right U_out hC)
          · exact Finset.mem_union_right (U_out ∪ C) hZ
        exact ⟨hsub (hQsupp u v hQ).1, hsub (hQsupp u v hQ).2⟩
      · exact ⟨Finset.mem_union_left Z (Finset.mem_union_left C (hFsupp u v hF).1),
               Finset.mem_union_left Z (Finset.mem_union_left C (hFsupp u v hF).2)⟩
      · rcases hSw_le_Cyc cfg u v hSw with ⟨i, hCyc⟩
        exact ⟨Finset.mem_union_left Z (Finset.mem_union_right U_out
                 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (hCycSupp i u v hCyc).1⟩)),
               Finset.mem_union_left Z (Finset.mem_union_right U_out
                 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (hCycSupp i u v hCyc).2⟩))⟩
    have hFull_deg : ∀ cfg u, u ∈ V_all → (Full cfg).degree u = 2 := by
      intro cfg u hu
      have hdisj_QFSw : Spec.EdgeDisjoint (Q ⊔ F_out) (swGraph hm c cfg) := by
        rintro x y ⟨hQ | hF, hSw⟩
        · exact hdisj_QSw cfg x y ⟨hQ, hSw⟩
        · exact hdisj_FSw cfg x y ⟨hF, hSw⟩
      dsimp [Full]
      rw [degree_sup_of_edgeDisjoint (Q ⊔ F_out) (swGraph hm c cfg) hdisj_QFSw u,
          degree_sup_of_edgeDisjoint Q F_out hdisj_QF u]
      by_cases huP : u ∈ P₀
      · have huC : u ∉ C := fun h => Finset.disjoint_left.mp hdisjU (hP₀U huP) (Finset.mem_union_left Z h)
        rw [hQdeg1 u (Finset.mem_union_left C huP), hFdeg1 u huP, hSw_deg_out cfg u huC]
      · by_cases huU : u ∈ U_out
        · have huC : u ∉ C := fun h => Finset.disjoint_left.mp hdisjU huU (Finset.mem_union_left Z h)
          have huZ : u ∉ Z := fun h => Finset.disjoint_left.mp hdisjU huU (Finset.mem_union_right C h)
          rw [hQdeg0 u (by simp [huP, huC, huZ]), hFdeg2 u (Finset.mem_sdiff.mpr ⟨huU, huP⟩),
              hSw_deg_out cfg u huC]
        · by_cases huC : u ∈ C
          · rw [hQdeg1 u (Finset.mem_union_right P₀ huC), hFdeg0 u huU, hSw_deg_in cfg u huC]
          · have huZ : u ∈ Z := by
              rcases Finset.mem_union.mp hu with h1 | hZ
              · rcases Finset.mem_union.mp h1 with hU | hC
                · exact (huU hU).elim
                · exact (huC hC).elim
              · exact hZ
            rw [hQdeg2 u huZ, hFdeg0 u huU, hSw_deg_out cfg u huC]
    have hQ_mirror : ∀ (i : Fin (s - 1)) (j : ℕ), (hj1 : 2 ≤ j) → (hj2 : j ≤ m i - 1) →
        Q.Reachable (c i ⟨j, by have := hm i; omega⟩)
                    (c i ⟨2 * m i - j, by have := hm i; omega⟩) := by
      intro i j hj1 hj2
      have hmi := hm i
      have hP := hPair_toVert (Sum.inr ⟨i, ⟨j, by omega⟩⟩)
      have hpair_eq : pairIdx hs2 hm (Sum.inr ⟨i, ⟨j, by omega⟩⟩) =
          Sum.inr ⟨i, ⟨2 * m i - j, by omega⟩⟩ := by
        simp only [pairIdx, show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ m i by omega,
          show j ≠ 2 * m i - 1 by omega, ↓reduceDIte]
      rw [hpair_eq] at hP
      exact hQpair _ _ hP
    -- Inductive processing of switches `0, ..., s - 2` starting from `cfg₀ = all false`.
    let cfg₀ : Fin (s - 1) → Bool := fun _ => false
    have hstep_ind : ∀ k : ℕ, k ≤ s - 1 →
        ∃ cfg : Fin (s - 1) → Bool,
          (∀ j : Fin (s - 1), k ≤ j.1 → cfg j = false) ∧
          (∀ x y : V, x ∈ V_all → y ∈ V_all → (Full cfg₀).Reachable x y → (Full cfg).Reachable x y) ∧
          (∀ j : Fin (s - 1), j.1 < k →
            (Full cfg).Reachable (c j ⟨0, by have := hm j; omega⟩)
                                 (c j ⟨m j, by have := hm j; omega⟩)) := by
      intro k
      induction k with
      | zero => intro _; exact ⟨cfg₀, fun _ _ => rfl, fun _ _ _ _ h => h, fun j hj => (Nat.not_lt_zero _ hj).elim⟩
      | succ k ih =>
        intro hk
        rcases ih (by omega) with ⟨cfg, hcfg_rem, hmono, hmerged⟩
        let idx : Fin (s - 1) := ⟨k, by omega⟩
        have hcfg_idx : cfg idx = false := hcfg_rem idx (le_refl k)
        by_cases hconn_idx : (Full cfg).Reachable
            (c idx ⟨0, by have := hm idx; omega⟩) (c idx ⟨m idx, by have := hm idx; omega⟩)
        · refine ⟨cfg, fun j hj => hcfg_rem j (by omega), hmono, fun j hj => ?_⟩
          by_cases hjk : j.1 < k
          · exact hmerged j hjk
          · rw [show j = idx from Fin.ext (by dsimp [idx]; omega)]; exact hconn_idx
        · let cfg' : Fin (s - 1) → Bool := Function.update cfg idx true
          let swOther : SimpleGraph V :=
            { Adj := fun u v => ∃ j : Fin (s - 1), j ≠ idx ∧ (switchMatching (hm j) (c j) (cfg j)).Adj u v
              symm := ⟨by rintro u v ⟨j, hj, h⟩; exact ⟨j, hj, h.symm⟩⟩
              loopless := ⟨by rintro u ⟨j, _, h⟩; exact (switchMatching (hm j) (c j) (cfg j)).loopless.irrefl u h⟩ }
          let : DecidableRel swOther.Adj := fun u v => by dsimp [swOther]; infer_instance
          let Base : SimpleGraph V := Q ⊔ F_out ⊔ swOther
          have hFull_cfg_eq : Full cfg = Base ⊔ evenCycleEvenMatching (c idx) := by
            ext u v
            simp only [Full, Base, SimpleGraph.sup_adj, swGraph, swOther]
            constructor
            · rintro ((hQ | hF) | ⟨j, hj⟩)
              · exact Or.inl (Or.inl (Or.inl hQ))
              · exact Or.inl (Or.inl (Or.inr hF))
              · by_cases hji : j = idx
                · subst hji; rw [hcfg_idx, switchMatching_false] at hj; exact Or.inr hj
                · exact Or.inl (Or.inr ⟨j, hji, hj⟩)
            · rintro (((hQ | hF) | ⟨j, _, hj⟩) | hM)
              · exact Or.inl (Or.inl hQ)
              · exact Or.inl (Or.inr hF)
              · exact Or.inr ⟨j, hj⟩
              · exact Or.inr ⟨idx, by rw [hcfg_idx, switchMatching_false]; exact hM⟩
          have hFull_cfg'_eq : Full cfg' = Base ⊔ evenCycleOddMatching (by have := hm idx; omega) (c idx) := by
            ext u v
            simp only [Full, Base, SimpleGraph.sup_adj, swGraph, swOther]
            constructor
            · rintro ((hQ | hF) | ⟨j, hj⟩)
              · exact Or.inl (Or.inl (Or.inl hQ))
              · exact Or.inl (Or.inl (Or.inr hF))
              · by_cases hji : j = idx
                · subst hji; simp only [cfg', Function.update_self, switchMatching_true] at hj; exact Or.inr hj
                · simp only [cfg', Function.update_of_ne hji] at hj; exact Or.inl (Or.inr ⟨j, hji, hj⟩)
            · rintro (((hQ | hF) | ⟨j, hji, hj⟩) | hM)
              · exact Or.inl (Or.inl hQ)
              · exact Or.inl (Or.inr hF)
              · exact Or.inr ⟨j, by simp only [cfg', Function.update_of_ne hji]; exact hj⟩
              · exact Or.inr ⟨idx, by simp only [cfg', Function.update_self, switchMatching_true]; exact hM⟩
          have hBase_le_Full : Base ≤ Full cfg := by rw [hFull_cfg_eq]; exact le_sup_left
          have hBase_supp : ∀ u v, Base.Adj u v → u ∈ V_all ∧ v ∈ V_all :=
            fun u v h => hFull_supp cfg u v (hBase_le_Full h)
          have hBase_disj_str : Spec.EdgeDisjoint Base (evenCycleEvenMatching (c idx)) := by
            rintro u v ⟨(hQ | hF) | ⟨j, hji, hj⟩, hM⟩
            · exact hdisj_QSw cfg u v ⟨hQ, ⟨idx, by rw [hcfg_idx, switchMatching_false]; exact hM⟩⟩
            · exact hdisj_FSw cfg u v ⟨hF, ⟨idx, by rw [hcfg_idx, switchMatching_false]; exact hM⟩⟩
            · exact Finset.disjoint_left.mp (hdisjC j idx hji)
                (hCycSupp j u v (hM_le_Cyc j (cfg j) hj)).1
                (hCycSupp idx u v (hM_le_Cyc idx false (by rw [switchMatching_false]; exact hM))).1
          have hBase_deg_eq : ∀ u ∈ V_all,
              Base.degree u + (evenCycleEvenMatching (c idx)).degree u = 2 := by
            intro u hu
            have h := hFull_deg cfg u hu
            have hsup := degree_sup_of_edgeDisjoint Base (evenCycleEvenMatching (c idx)) hBase_disj_str u
            have heq_deg : (Full cfg).degree u = (Base ⊔ evenCycleEvenMatching (c idx)).degree u := by
              simp only [← SimpleGraph.card_neighborSet_eq_degree]
              exact Fintype.card_congr (Equiv.subtypeEquivRight fun w => by rw [hFull_cfg_eq])
            omega
          have hBase_deg_out : ∀ u ∈ V_all, (∀ t : Fin (2 * m idx), c idx t ≠ u) → Base.degree u = 2 := by
            intro u hu hne
            have h := hBase_deg_eq u hu
            rw [evenCycleEvenMatching_degree (c idx) (hc_inj idx) u] at h
            have hnr : u ∉ Set.range (c idx) := fun ⟨t, ht⟩ => hne t ht
            simp only [hnr, ↓reduceIte] at h; omega
          have hBase_deg_in : ∀ t : Fin (2 * m idx), Base.degree (c idx t) = 1 := by
            intro t
            have h := hBase_deg_eq (c idx t) (hcV idx t)
            rw [evenCycleEvenMatching_degree (c idx) (hc_inj idx)] at h
            simp only [Set.mem_range_self, ↓reduceIte] at h; omega
          have hQ_le_Base : Q ≤ Base := le_trans le_sup_left le_sup_left
          have hflip := flip_single_switch_merges_and_preserves V_all (hm idx) (c idx) (hc_inj idx)
            (hcV idx) Base hBase_supp hBase_disj_str hBase_deg_out hBase_deg_in
            (fun j hj1 hj2 => (hQ_mirror idx j hj1 hj2).mono hQ_le_Base)
            (by rwa [← hFull_cfg_eq])
          rw [← hFull_cfg_eq, ← hFull_cfg'_eq] at hflip
          refine ⟨cfg', ?_, fun x y hx hy hxy => hflip.2 x y hx hy (hmono x y hx hy hxy), ?_⟩
          · intro j hj
            have hne : j ≠ idx := fun h => by subst h; dsimp [idx] at hj; omega
            simp only [cfg', Function.update_of_ne hne]; exact hcfg_rem j (by omega)
          · intro j hj
            by_cases hjk : j.1 < k
            · exact hflip.2 _ _ (hcV j _) (hcV j _) (hmerged j hjk)
            · rw [show j = idx from Fin.ext (by dsimp [idx]; omega)]; exact hflip.1
    rcases hstep_ind (s - 1) (le_refl _) with ⟨cfg_f, _, hmono_f, hmerged_f⟩
    refine ⟨swGraph hm c cfg_f, inferInstance, hSw_le_Cyc cfg_f, hSw_deg_in cfg_f, hSw_deg_out cfg_f,
      hFull_supp cfg_f, hFull_deg cfg_f, ?_⟩
    have hQ_le0 : Q ≤ Full cfg₀ := le_trans le_sup_left le_sup_left
    have hQ_lef : Q ≤ Full cfg_f := le_trans le_sup_left le_sup_left
    have hF_lef : F_out ≤ Full cfg_f := le_trans le_sup_right le_sup_left
    have hstr0 : ∀ i : Fin (s - 1),
        (Full cfg₀).Reachable (c i ⟨0, by have := hm i; omega⟩) (c i ⟨1, by have := hm i; omega⟩) ∧
        ∀ k : Fin (2 * m i), 2 ≤ k.1 →
          (Full cfg₀).Reachable (c i ⟨m i, by have := hm i; omega⟩) (c i k) := fun i =>
      gadget_straight_reach (hm i) (c i) (hc_inj i) (Full cfg₀)
        (fun _ _ h => Or.inr ⟨i, by rw [show cfg₀ i = false from rfl, switchMatching_false]; exact h⟩)
        (fun j hj1 hj2 => (hQ_mirror i j hj1 hj2).mono hQ_le0)
    have htoVert_V : ∀ x : SwitchIdx s m, toVert x ∈ V_all := fun x => by
      rcases Finset.mem_union.mp (htoVert_mem x) with hP | hC
      · exact Finset.mem_union_left Z (Finset.mem_union_left C (hP₀U hP))
      · exact Finset.mem_union_left Z (Finset.mem_union_right U_out hC)
    have hstrand_I_to_I1 : ∀ (r : ℕ) (hr : r < s - 1),
        (Full cfg₀).Reachable (toVert (Sum.inl ⟨2 * r, by omega⟩))
                              (c ⟨r, hr⟩ ⟨0, by have := hm ⟨r, hr⟩; omega⟩) := by
      intro r hr
      by_cases hr0 : r = 0
      · subst hr0
        have hP := hPair_toVert (Sum.inl ⟨0, by omega⟩)
        have heq : pairIdx hs2 hm (Sum.inl ⟨0, by omega⟩) =
            Sum.inr ⟨⟨0, hr⟩, ⟨0, by have := hm ⟨0, hr⟩; omega⟩⟩ := by simp [pairIdx]
        rw [heq] at hP; exact (hQpair _ _ hP).mono hQ_le0
      · let prev : Fin (s - 1) := ⟨r - 1, by omega⟩
        have hmp := hm prev
        have hP1 := hPair_toVert (Sum.inl ⟨2 * r, by omega⟩)
        have heq1 : pairIdx hs2 hm (Sum.inl ⟨2 * r, by omega⟩) =
            Sum.inr ⟨prev, ⟨m prev, by omega⟩⟩ := by
          simp only [pairIdx, show (2 * r) % 2 = 0 by omega, show (2 * r) / 2 ≠ 0 by omega, ↓reduceDIte]
          exact switchIdx_inr_eq (by dsimp [prev]; omega) (by
            have h : (⟨(2 * r) / 2 - 1, by omega⟩ : Fin (s - 1)) = prev := Fin.ext (by dsimp [prev]; omega)
            dsimp; rw [h])
        rw [heq1] at hP1
        have hstep1 : (Full cfg₀).Reachable (toVert (Sum.inl ⟨2 * r, by omega⟩))
            (c prev ⟨m prev, by omega⟩) := (hQpair _ _ hP1).mono hQ_le0
        have hstep2 := (hstr0 prev).2 ⟨2 * m prev - 1, by omega⟩ (by dsimp; omega)
        have hP3 := hPair_toVert (Sum.inr ⟨prev, ⟨2 * m prev - 1, by omega⟩⟩)
        have heq3 : pairIdx hs2 hm (Sum.inr ⟨prev, ⟨2 * m prev - 1, by omega⟩⟩) =
            Sum.inr ⟨⟨r, hr⟩, ⟨0, by have := hm ⟨r, hr⟩; omega⟩⟩ := by
          simp only [pairIdx, show 2 * m prev - 1 ≠ 0 by omega, show 2 * m prev - 1 ≠ 1 by omega,
            show 2 * m prev - 1 ≠ m prev by omega, show prev.1 + 1 < s - 1 by dsimp [prev]; omega,
            ↓reduceDIte]
          exact switchIdx_inr_eq (by dsimp [prev]; omega) rfl
        rw [heq3] at hP3
        exact (hstep1.trans hstep2).trans ((hQpair _ _ hP3).mono hQ_le0)
    have hstrand_I_to_I2 : ∀ (i : Fin (s - 1)),
        (Full cfg₀).Reachable (toVert (Sum.inl ⟨2 * (i.1 + 1), by omega⟩))
                              (c i ⟨m i, by have := hm i; omega⟩) := by
      intro i
      have hmi := hm i
      have hP := hPair_toVert (Sum.inl ⟨2 * (i.1 + 1), by omega⟩)
      have heq : pairIdx hs2 hm (Sum.inl ⟨2 * (i.1 + 1), by omega⟩) =
          Sum.inr ⟨i, ⟨m i, by omega⟩⟩ := by
        simp only [pairIdx, show (2 * (i.1 + 1)) % 2 = 0 by omega,
          show (2 * (i.1 + 1)) / 2 ≠ 0 by omega, ↓reduceDIte]
        exact switchIdx_inr_eq (by dsimp; omega) (by
          have h : (⟨(2 * (i.1 + 1)) / 2 - 1, by omega⟩ : Fin (s - 1)) = i := Fin.ext (by dsimp; omega)
          dsimp; rw [h])
      rw [heq] at hP; exact (hQpair _ _ hP).mono hQ_le0
    have hstrand_I_to_O : ∀ (r : ℕ) (hr : r < s),
        (Full cfg₀).Reachable (toVert (Sum.inl ⟨2 * r, by omega⟩))
                              (toVert (Sum.inl ⟨2 * r + 1, by omega⟩)) := by
      intro r hr
      by_cases hrlast : r < s - 1
      · have hP := hPair_toVert (Sum.inl ⟨2 * r + 1, by omega⟩)
        have heq : pairIdx hs2 hm (Sum.inl ⟨2 * r + 1, by omega⟩) =
            Sum.inr ⟨⟨r, hrlast⟩, ⟨1, by have := hm ⟨r, hrlast⟩; omega⟩⟩ := by
          simp only [pairIdx, show ¬ (2 * r + 1) % 2 = 0 by omega,
            show (2 * r + 1) / 2 < s - 1 by omega, ↓reduceDIte]
          exact switchIdx_inr_eq (by dsimp; omega) rfl
        rw [heq] at hP
        exact ((hstrand_I_to_I1 r hrlast).trans (hstr0 ⟨r, hrlast⟩).1).trans
          ((hQpair _ _ hP).mono hQ_le0).symm
      · let last : Fin (s - 1) := ⟨s - 2, by omega⟩
        have hml := hm last
        have h1 : (Full cfg₀).Reachable (toVert (Sum.inl ⟨2 * r, by omega⟩))
            (c last ⟨m last, by omega⟩) := by
          have h := hstrand_I_to_I2 last
          rwa [show (⟨2 * (last.1 + 1), by omega⟩ : Fin (2 * s)) = ⟨2 * r, by omega⟩ from
                Fin.ext (by dsimp [last]; omega)] at h
        have h2 := (hstr0 last).2 ⟨2 * m last - 1, by omega⟩ (by dsimp; omega)
        have hP := hPair_toVert (Sum.inl ⟨2 * r + 1, by omega⟩)
        have heq : pairIdx hs2 hm (Sum.inl ⟨2 * r + 1, by omega⟩) =
            Sum.inr ⟨last, ⟨2 * m last - 1, by omega⟩⟩ := by
          simp only [pairIdx, show ¬ (2 * r + 1) % 2 = 0 by omega,
            show ¬ (2 * r + 1) / 2 < s - 1 by omega, ↓reduceDIte]
          exact switchIdx_inr_eq (by dsimp [last]) (by dsimp [last])
        rw [heq] at hP
        exact (h1.trans h2).trans ((hQpair _ _ hP).mono hQ_le0).symm
    let root : V := toVert (Sum.inl ⟨0, by omega⟩)
    have hroot_reach_I : ∀ (r : ℕ) (hr : r < s),
        (Full cfg_f).Reachable root (toVert (Sum.inl ⟨2 * r, by omega⟩)) := by
      intro r
      induction r with
      | zero => intro _; exact .refl _
      | succ r ih =>
        intro hr
        have hr1 : r < s - 1 := by omega
        have h1 := ih (by omega)
        have h2 := hmono_f _ _ (htoVert_V (Sum.inl ⟨2 * r, by omega⟩))
          (htoVert_V (Sum.inr ⟨⟨r, hr1⟩, ⟨0, by have := hm ⟨r, hr1⟩; omega⟩⟩))
          (hstrand_I_to_I1 r hr1)
        have h3 := hmerged_f ⟨r, hr1⟩ (by omega)
        have h4 := hmono_f _ _
          (htoVert_V (Sum.inr ⟨⟨r, hr1⟩, ⟨m ⟨r, hr1⟩, by have := hm ⟨r, hr1⟩; omega⟩⟩))
          (htoVert_V (Sum.inl ⟨2 * (r + 1), by omega⟩))
          (hstrand_I_to_I2 ⟨r, hr1⟩).symm
        exact ((h1.trans h2).trans h3).trans h4
    have hroot_reach_PC : ∀ u ∈ P₀ ∪ C, (Full cfg_f).Reachable root u := by
      intro u hu
      rcases htoVert_surj u hu with ⟨x, rfl⟩
      cases x with
      | inl t =>
        by_cases hpar : t.1 % 2 = 0
        · have h := hroot_reach_I (t.1 / 2) (by omega)
          rwa [show (⟨2 * (t.1 / 2), by omega⟩ : Fin (2 * s)) = t from Fin.ext (by dsimp; omega)] at h
        · have h1 := hroot_reach_I (t.1 / 2) (by omega)
          have h2 := hmono_f _ _ (htoVert_V (Sum.inl ⟨2 * (t.1 / 2), by omega⟩))
            (htoVert_V (Sum.inl ⟨2 * (t.1 / 2) + 1, by omega⟩))
            (hstrand_I_to_O (t.1 / 2) (by omega))
          rw [show (⟨2 * (t.1 / 2) + 1, by omega⟩ : Fin (2 * s)) = t from Fin.ext (by dsimp; omega)] at h2
          exact h1.trans h2
      | inr p =>
        rcases p with ⟨i, k⟩
        have hmi := hm i
        by_cases hk0 : k.1 = 0
        · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0]
          exact (hroot_reach_I i.1 (by omega)).trans
            (hmono_f _ _ (htoVert_V (Sum.inl ⟨2 * i.1, by omega⟩))
              (htoVert_V (Sum.inr ⟨i, ⟨0, by omega⟩⟩)) (hstrand_I_to_I1 i.1 i.2))
        · by_cases hk1 : k.1 = 1
          · rw [show k = ⟨1, by omega⟩ from Fin.ext hk1]
            have h0 := (hroot_reach_I i.1 (by omega)).trans
              (hmono_f _ _ (htoVert_V (Sum.inl ⟨2 * i.1, by omega⟩))
                (htoVert_V (Sum.inr ⟨i, ⟨0, by omega⟩⟩)) (hstrand_I_to_I1 i.1 i.2))
            exact h0.trans (hmono_f _ _
              (htoVert_V (Sum.inr ⟨i, ⟨0, by omega⟩⟩))
              (htoVert_V (Sum.inr ⟨i, ⟨1, by omega⟩⟩)) (hstr0 i).1)
          · have hm_reach := (hroot_reach_I (i.1 + 1) (by omega)).trans
              (hmono_f _ _ (htoVert_V (Sum.inl ⟨2 * (i.1 + 1), by omega⟩))
                (htoVert_V (Sum.inr ⟨i, ⟨m i, by omega⟩⟩)) (hstrand_I_to_I2 i))
            exact hm_reach.trans (hmono_f _ _
              (htoVert_V (Sum.inr ⟨i, ⟨m i, by omega⟩⟩))
              (htoVert_V (Sum.inr ⟨i, k⟩)) ((hstr0 i).2 k (by omega)))
    have hroot_reach_all : ∀ u ∈ V_all, (Full cfg_f).Reachable root u := by
      intro u hu
      rcases Finset.mem_union.mp hu with hUC | hZ
      · rcases Finset.mem_union.mp hUC with hU | hC
        · rcases acyclic_reachable_from_deg_one F_out U_out P₀ hFsupp hFdeg1 hFdeg2 hFacyc
              u hU with ⟨a, haP, hFa⟩
          exact (hroot_reach_PC a (Finset.mem_union_left C haP)).trans (hFa.mono hF_lef)
        · exact hroot_reach_PC u (Finset.mem_union_right P₀ hC)
      · rcases acyclic_reachable_from_deg_one Q ((P₀ ∪ C) ∪ Z) (P₀ ∪ C) hQsupp hQdeg1
            (fun z hz => hQdeg2 z ((Finset.mem_union.mp (Finset.mem_sdiff.mp hz).1).resolve_left
              (Finset.mem_sdiff.mp hz).2))
            hQacyc u (Finset.mem_union_right (P₀ ∪ C) hZ) with ⟨a, haPC, hQa⟩
        exact (hroot_reach_PC a haPC).trans (hQa.mono hQ_lef)
    intro u v hu hv
    exact (hroot_reach_all u hu).symm.trans (hroot_reach_all v hv)
  · -- Case `s = 1`: `P₀ = {a, b}`, `C = ∅`, `Sw = ⊥`.
    have hs1 : s = 1 := by omega
    have hC_empty : C = ∅ := by
      ext u; simp only [C, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨i, _⟩; exact absurd i.2 (by omega)
    rcases Finset.card_eq_two.mp (by omega : P₀.card = 2) with ⟨a, b, hab, hP₀_eq⟩
    let inv1 : V → V := fun u => if u = a then b else if u = b then a else u
    have hinv1_invol : Function.Involutive inv1 := fun u => by dsimp [inv1]; split_ifs <;> grind
    have hinv1_mem : ∀ u ∈ P₀ ∪ C, inv1 u ∈ P₀ ∪ C ∧ inv1 u ≠ u := by
      intro u hu
      rw [hC_empty, Finset.union_empty, hP₀_eq, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      rcases hu with rfl | rfl
      · simp [inv1, hab.symm]
      · simp [inv1, hab, hab.symm]
    have hinv1_out : ∀ u ∉ P₀ ∪ C, inv1 u = u := by
      intro u hu
      rw [hC_empty, Finset.union_empty, hP₀_eq, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      simp [inv1, hu.1, hu.2]
    let Pair : SimpleGraph V := graphOfInv inv1 hinv1_invol
    refine ⟨Pair, inferInstance, isPairingOn_graphOfInv (P₀ ∪ C) inv1 hinv1_invol hinv1_mem hinv1_out, ?_⟩
    intro Q _ Z hdisjZ hQsupp hQnonempty hQdeg1 hQdeg2 hQdeg0 hQpair hQacyc
      F_out _ U_out hP₀U hdisjU hFsupp hFdeg1 hFdeg2 hFdeg0 hFacyc
    have hdisjQF : Spec.EdgeDisjoint Q F_out :=
      edgeDisjoint_of_nonempty_interior P₀ C Z U_out Q F_out hQsupp hQnonempty hdisjU hFsupp
    refine ⟨⊥, inferInstance, fun _ _ h => False.elim h,
      fun u hu => (by rw [hC_empty] at hu; exact (Finset.notMem_empty u hu).elim),
      fun u _ => by simp, ?_, ?_, ?_⟩
    · intro u v h
      rcases h with (hQ | hF) | hbot
      · have hsub : ∀ x, x ∈ (P₀ ∪ C) ∪ Z → x ∈ U_out ∪ C ∪ Z := fun x hx => by
          simp only [hC_empty, Finset.union_empty, Finset.mem_union] at hx ⊢
          rcases hx with hP | hZ
          · exact Or.inl (hP₀U hP)
          · exact Or.inr hZ
        exact ⟨hsub u (hQsupp u v hQ).1, hsub v (hQsupp u v hQ).2⟩
      · exact ⟨Finset.mem_union_left Z (Finset.mem_union_left C (hFsupp u v hF).1),
               Finset.mem_union_left Z (Finset.mem_union_left C (hFsupp u v hF).2)⟩
      · exact False.elim hbot
    · intro u hu
      have hbot_eq : Q ⊔ F_out ⊔ (⊥ : SimpleGraph V) = Q ⊔ F_out := sup_bot_eq _
      have hdeg_eq : (Q ⊔ F_out ⊔ (⊥ : SimpleGraph V)).degree u = (Q ⊔ F_out).degree u := by
        simp only [← SimpleGraph.card_neighborSet_eq_degree]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun w => by rw [hbot_eq])
      rw [hdeg_eq, degree_sup_of_edgeDisjoint Q F_out hdisjQF u]
      simp only [hC_empty, Finset.union_empty, Finset.empty_union] at hu hQdeg1 hQdeg0 hdisjU
      by_cases huP : u ∈ P₀
      · rw [hQdeg1 u huP, hFdeg1 u huP]
      · by_cases huU : u ∈ U_out
        · have huZ : u ∉ Z := fun h => Finset.disjoint_left.mp hdisjU huU h
          rw [hQdeg0 u (by simp [huP, huZ]), hFdeg2 u (Finset.mem_sdiff.mpr ⟨huU, huP⟩)]
        · have huZ : u ∈ Z := by
            rcases Finset.mem_union.mp hu with hU | hZ
            · exact (huU hU).elim
            · exact hZ
          rw [hQdeg2 u huZ, hFdeg0 u huU]
    · intro u v hu hv
      have hQ_le : Q ≤ Q ⊔ F_out ⊔ ⊥ := le_trans le_sup_left le_sup_left
      have hF_le : F_out ≤ Q ⊔ F_out ⊔ ⊥ := le_trans le_sup_right le_sup_left
      have hQab : (Q ⊔ F_out ⊔ ⊥).Reachable a b := (hQpair a b ⟨by simp [inv1], hab⟩).mono hQ_le
      have hreach_a : ∀ x ∈ U_out ∪ C ∪ Z, (Q ⊔ F_out ⊔ ⊥).Reachable a x := by
        intro x hx
        rw [hC_empty, Finset.union_empty] at hx
        rcases Finset.mem_union.mp hx with hU | hZ
        · rcases acyclic_reachable_from_deg_one F_out U_out P₀ hFsupp hFdeg1 hFdeg2 hFacyc
              x hU with ⟨p, hpP, hFp⟩
          rw [hP₀_eq, Finset.mem_insert, Finset.mem_singleton] at hpP
          rcases hpP with rfl | rfl
          · exact hFp.mono hF_le
          · exact hQab.trans (hFp.mono hF_le)
        · rcases acyclic_reachable_from_deg_one Q ((P₀ ∪ C) ∪ Z) (P₀ ∪ C) hQsupp hQdeg1
              (fun z hz => hQdeg2 z ((Finset.mem_union.mp (Finset.mem_sdiff.mp hz).1).resolve_left
                (Finset.mem_sdiff.mp hz).2))
              hQacyc x (Finset.mem_union_right (P₀ ∪ C) hZ) with ⟨p, hpPC, hQp⟩
          rw [hC_empty, Finset.union_empty, hP₀_eq, Finset.mem_insert, Finset.mem_singleton] at hpPC
          rcases hpPC with rfl | rfl
          · exact hQp.mono hQ_le
          · exact hQab.trans (hQp.mono hQ_le)
      exact (hreach_a u hu).symm.trans (hreach_a v hv)

end Conjectures.Erdos.P585
