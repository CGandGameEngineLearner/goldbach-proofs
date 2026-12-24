import Mathlib

namespace Conjectures.Erdos.P585

open Finset

/-!
# Section 3 Auxiliary Block Counting, BFS Volume, and Parameter Margins

This file formalizes the remaining deterministic combinatorics and parameter arithmetic from
Section 3 (pp. 3-4) of Wang and Yu (Erdos Problem 585):
1. `card_connected_subsets_le`, `card_connected_4subsets_le`, `sec3_good_labels_count`:
   Counting connected b-subsets in bounded-degree graphs, good-label survival count under
   K_{4,4}-freeness, and the resulting connected-component block size bound (at most 3).
2. `bfs_ball_card_le`:
   BFS ball volume upper bound `(r + 1)^g` in graphs of maximum degree at most `r`.
3. `sec3_moderate_deg_margin`, `sec3_rao_param_margin`, `sec3_block_cycle_expectation_margin`:
   Exact asymptotic parameter comparison inequalities for moderate degrees, Rao sunflowers,
   and violating-cycle expectations.
-/

section ConnectedSubsetsAndBlocks

private lemma walk_lift_induce {V : Type*} {G : SimpleGraph V} {S T : Finset V}
    {a b : ↑(S : Set V)} (p : (G.induce (S : Set V)).Walk a b)
    (hp : ∀ z ∈ p.support, z.1 ∈ T) :
    Nonempty ((G.induce (T : Set V)).Walk
      ⟨a.1, hp a (SimpleGraph.Walk.start_mem_support p)⟩
      ⟨b.1, hp b (SimpleGraph.Walk.end_mem_support p)⟩) := by
  induction p with
  | nil => exact ⟨SimpleGraph.Walk.nil⟩
  | @cons u v w hadj q ih =>
    have hq : ∀ z ∈ q.support, z.1 ∈ T :=
      fun z hz => hp z (List.mem_cons_of_mem u hz)
    obtain ⟨q'⟩ := ih hq
    have hadj' :
        (G.induce (T : Set V)).Adj
          ⟨u.1, hp u (SimpleGraph.Walk.start_mem_support (SimpleGraph.Walk.cons hadj q))⟩
          ⟨v.1, hq v (SimpleGraph.Walk.start_mem_support q)⟩ := hadj
    exact ⟨SimpleGraph.Walk.cons hadj' q'⟩

private lemma exists_edge_across_cut {W : Type*} {H : SimpleGraph W}
    (hconn : H.Connected) (P : W → Prop) [DecidablePred P]
    {x₀ y₀ : W} (hx₀ : P x₀) (hy₀ : ¬ P y₀) :
    ∃ x y : W, P x ∧ ¬ P y ∧ H.Adj x y := by
  obtain ⟨p⟩ := hconn x₀ y₀
  induction p with
  | nil => exact absurd hx₀ hy₀
  | @cons u v w hadj q ih =>
    by_cases hv : P v
    · exact ih hv hy₀
    · exact ⟨u, v, hx₀, hv, hadj⟩

private lemma exists_removable_connected_vertex {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {S : Finset V} (hS : 2 ≤ S.card)
    (hconn : (G.induce (S : Set V)).Connected) :
    ∃ v ∈ S, ∃ u ∈ S.erase v, G.Adj u v ∧ (G.induce ((S.erase v : Finset V) : Set V)).Connected := by
  classical
  let H : SimpleGraph ↑(S : Set V) := G.induce (S : Set V)
  obtain ⟨r⟩ := hconn.nonempty
  obtain ⟨v, -, hvmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset ↑(S : Set V)) (fun x => H.dist r x)
      ⟨r, Finset.mem_univ r⟩
  have hv_ne_r : v ≠ r := by
    have hne_erase : (S.erase r.1).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_erase_of_mem r.2]; omega)
    obtain ⟨w0, hw0⟩ := hne_erase
    let w : ↑(S : Set V) := ⟨w0, Finset.mem_of_mem_erase hw0⟩
    have hw_ne : w ≠ r := fun h => (Finset.mem_erase.mp hw0).1 (congrArg Subtype.val h)
    have hw_pos : 0 < H.dist r w := by
      have hne0 : H.dist r w ≠ 0 :=
        SimpleGraph.dist_ne_zero_iff_ne_and_reachable.mpr ⟨Ne.symm hw_ne, hconn r w⟩
      omega
    have hv_ge : H.dist r w ≤ H.dist r v := hvmax w (Finset.mem_univ w)
    intro hEq
    subst hEq
    rw [SimpleGraph.dist_self] at hv_ge
    omega
  have hneighbor : ∃ u ∈ S.erase v.1, G.Adj u v.1 := by
    obtain ⟨p⟩ := hconn v r
    cases p with
    | nil => exact absurd rfl hv_ne_r
    | @cons _ u _ hadj _ =>
      have huv_ne : u.1 ≠ v.1 := fun h => G.ne_of_adj hadj h.symm
      exact ⟨u.1, Finset.mem_erase.mpr ⟨huv_ne, u.2⟩, (G.adj_comm _ _).mp hadj⟩
  obtain ⟨u, hu_mem, huv_adj⟩ := hneighbor
  refine ⟨v.1, v.2, u, hu_mem, huv_adj, ?_⟩
  have hr_mem : r.1 ∈ S.erase v.1 :=
    Finset.mem_erase.mpr ⟨fun h => hv_ne_r (Subtype.ext h.symm), r.2⟩
  let r' : ↑((S.erase v.1 : Finset V) : Set V) := ⟨r.1, hr_mem⟩
  have hreach_from_r : ∀ x : ↑((S.erase v.1 : Finset V) : Set V),
      (G.induce ((S.erase v.1 : Finset V) : Set V)).Reachable r' x := by
    intro x
    let x' : ↑(S : Set V) := ⟨x.1, Finset.mem_of_mem_erase x.2⟩
    have hx'_ne_v : x' ≠ v := fun h => (Finset.mem_erase.mp x.2).1 (congrArg Subtype.val h)
    obtain ⟨p, hp_len⟩ := hconn.exists_walk_length_eq_dist r x'
    change p.length = H.dist r x' at hp_len
    have hv_not_supp : v ∉ p.support := by
      intro hv_supp
      let p₁ := p.takeUntil v hv_supp
      let p₂ := p.dropUntil v hv_supp
      have hlen_sum : p₁.length + p₂.length = p.length := by
        rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec]
      have hwalk_pos : ∀ {a b : ↑(S : Set V)} (q : H.Walk a b), a ≠ b → 0 < q.length := by
        intro a b q hab
        cases q with
        | nil => exact absurd rfl hab
        | cons _ _ => simp
      have hp₂_pos : 0 < p₂.length := hwalk_pos p₂ hx'_ne_v.symm
      have hdist_le : H.dist r v ≤ p₁.length := SimpleGraph.dist_le p₁
      have hmax_v : H.dist r x' ≤ H.dist r v := hvmax x' (Finset.mem_univ x')
      omega
    have hsupp_in : ∀ z ∈ p.support, z.1 ∈ S.erase v.1 := by
      intro z hz
      refine Finset.mem_erase.mpr ⟨?_, z.2⟩
      intro hzv
      exact hv_not_supp (Subtype.ext hzv ▸ hz)
    obtain ⟨p'⟩ := walk_lift_induce (T := S.erase v.1) p hsupp_in
    exact ⟨p'⟩
  have : Nonempty ↑((S.erase v.1 : Finset V) : Set V) := ⟨r'⟩
  exact ⟨fun x y => (hreach_from_r x).symm.trans (hreach_from_r y)⟩

/-- The finset of `b`-element subsets of `V` inducing a connected subgraph of `G`. -/
noncomputable def connectedSubsets {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (b : ℕ) : Finset (Finset V) := by
  classical
  exact (Finset.univ : Finset (Finset V)).filter
    (fun S => S.card = b ∧ (G.induce (S : Set V)).Connected)

private lemma card_connectedSubsets_succ_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (hΔ : ∀ v : V, G.degree v ≤ Δ) :
    ∀ k : ℕ, (connectedSubsets G (k + 1)).card ≤ Nat.factorial k * Fintype.card V * Δ ^ k := by
  classical
  intro k
  induction k with
  | zero =>
    have hsub : connectedSubsets G 1 ⊆ (Finset.univ : Finset V).image (fun v => ({v} : Finset V)) := by
      intro S hS
      simp only [connectedSubsets, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hS.1
      exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
    calc
      (connectedSubsets G 1).card
          ≤ ((Finset.univ : Finset V).image (fun v => ({v} : Finset V))).card :=
        Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset V).card := Finset.card_image_le
      _ = Nat.factorial 0 * Fintype.card V * Δ ^ 0 := by simp
  | succ k ih =>
    have hsub :
        connectedSubsets G (k + 2) ⊆
          (connectedSubsets G (k + 1)).biUnion
            (fun T => T.biUnion (fun u => (G.neighborFinset u).image (fun v => insert v T))) := by
      intro S hS
      simp only [connectedSubsets, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      obtain ⟨v, hvS, u, hu_erase, huv, hconn_erase⟩ :=
        exists_removable_connected_vertex G (by omega : 2 ≤ S.card) hS.2
      refine Finset.mem_biUnion.mpr ⟨S.erase v, ?_, ?_⟩
      · simp only [connectedSubsets, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by rw [Finset.card_erase_of_mem hvS, hS.1]; omega, hconn_erase⟩
      · refine Finset.mem_biUnion.mpr ⟨u, hu_erase, ?_⟩
        refine Finset.mem_image.mpr ⟨v, (SimpleGraph.mem_neighborFinset G u v).mpr huv, ?_⟩
        exact Finset.insert_erase hvS
    have hstep :
        (connectedSubsets G (k + 2)).card ≤ (connectedSubsets G (k + 1)).card * ((k + 1) * Δ) := by
      calc
        (connectedSubsets G (k + 2)).card
            ≤ ((connectedSubsets G (k + 1)).biUnion
                (fun T => T.biUnion
                  (fun u => (G.neighborFinset u).image (fun v => insert v T)))).card :=
          Finset.card_le_card hsub
        _ ≤ ∑ T ∈ connectedSubsets G (k + 1),
              (T.biUnion (fun u => (G.neighborFinset u).image (fun v => insert v T))).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ T ∈ connectedSubsets G (k + 1),
              ∑ u ∈ T, ((G.neighborFinset u).image (fun v => insert v T)).card :=
          Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)
        _ ≤ ∑ T ∈ connectedSubsets G (k + 1), ∑ u ∈ T, (G.neighborFinset u).card :=
          Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ => Finset.card_image_le))
        _ ≤ ∑ T ∈ connectedSubsets G (k + 1), ∑ _u ∈ T, Δ := by
          refine Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun u _ => ?_))
          rw [SimpleGraph.card_neighborFinset_eq_degree]
          exact hΔ u
        _ = ∑ T ∈ connectedSubsets G (k + 1), T.card * Δ := by simp
        _ = ∑ _T ∈ connectedSubsets G (k + 1), (k + 1) * Δ := by
          refine Finset.sum_congr rfl (fun T hT => ?_)
          simp only [connectedSubsets, Finset.mem_filter, Finset.mem_univ, true_and] at hT
          rw [hT.1]
        _ = (connectedSubsets G (k + 1)).card * ((k + 1) * Δ) := by simp
    calc
      (connectedSubsets G (k + 2)).card
          ≤ (connectedSubsets G (k + 1)).card * ((k + 1) * Δ) := hstep
      _ ≤ (Nat.factorial k * Fintype.card V * Δ ^ k) * ((k + 1) * Δ) :=
        Nat.mul_le_mul_right ((k + 1) * Δ) ih
      _ = Nat.factorial (k + 1) * Fintype.card V * Δ ^ (k + 1) := by
        rw [Nat.factorial_succ, pow_succ]
        ring

/-- General connected `b`-subset counting bound: in a finite graph on `N` vertices of maximum
degree at most `Δ`, the number of `b`-element subsets (`b ≥ 1`) inducing a connected subgraph is
at most `(b - 1)! * N * Δ^(b - 1)`. -/
theorem card_connected_subsets_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ b : ℕ) (hb : 1 ≤ b)
    (hΔ : ∀ v : V, G.degree v ≤ Δ) :
    (connectedSubsets G b).card ≤ Nat.factorial (b - 1) * Fintype.card V * Δ ^ (b - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
  simpa using card_connectedSubsets_succ_le G Δ hΔ k

/-- Section 3 p. 4 connected 4-subset counting bound: in a finite graph on `N` vertices of
maximum degree at most `Δ`, there are at most `16 * N * Δ^3` (in fact at most `6 * N * Δ^3`)
connected 4-subsets. -/
theorem card_connected_4subsets_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ) (hΔ : ∀ v : V, G.degree v ≤ Δ) :
    (connectedSubsets G 4).card ≤ 16 * Fintype.card V * Δ ^ 3 := by
  have h6 := card_connected_subsets_le G Δ 4 (by omega) hΔ
  have hfact : Nat.factorial (4 - 1) = 6 := by decide
  rw [hfact] at h6
  have hle : 6 * Fintype.card V * Δ ^ 3 ≤ 16 * Fintype.card V * Δ ^ 3 := by
    have : 6 * (Fintype.card V * Δ ^ 3) ≤ 16 * (Fintype.card V * Δ ^ 3) :=
      Nat.mul_le_mul_right _ (by omega)
    linarith
  exact le_trans h6 hle

private lemma exists_connected_subset_of_card_le {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {A : Finset V} (hconn : (G.induce (A : Set V)).Connected)
    (k : ℕ) (hk1 : 1 ≤ k) (hkA : k ≤ A.card) :
    ∃ S ⊆ A, S.card = k ∧ (G.induce (S : Set V)).Connected := by
  classical
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      obtain ⟨a⟩ := hconn.nonempty
      refine ⟨{a.1}, Finset.singleton_subset_iff.mpr a.2, Finset.card_singleton a.1, ?_⟩
      have : Nonempty ↑(({a.1} : Finset V) : Set V) := ⟨⟨a.1, Finset.mem_singleton_self a.1⟩⟩
      refine ⟨fun x y => ?_⟩
      have hxy : x = y := Subtype.ext (by
        have hx : x.1 = a.1 := Finset.mem_singleton.mp x.2
        have hy : y.1 = a.1 := Finset.mem_singleton.mp y.2
        rw [hx, hy])
      rw [hxy]
    · obtain ⟨S, hSA, hScard, hSconn⟩ := ih (by omega) (by omega)
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x₀, hx₀S⟩ := hSne
      have hnot_sub : ¬ A ⊆ S := by
        intro hAS
        have := Finset.card_le_card hAS
        omega
      obtain ⟨y₀, hy₀A, hy₀nS⟩ := Finset.not_subset.mp hnot_sub
      obtain ⟨u, v, huS, hvnS, huv⟩ :=
        exists_edge_across_cut hconn (fun z : ↑(A : Set V) => z.1 ∈ S)
          (x₀ := ⟨x₀, hSA hx₀S⟩) (y₀ := ⟨y₀, hy₀A⟩) hx₀S hy₀nS
      refine ⟨insert v.1 S, Finset.insert_subset_iff.mpr ⟨v.2, hSA⟩,
        by rw [Finset.card_insert_of_notMem hvnS, hScard], ?_⟩
      let u' : ↑((insert v.1 S : Finset V) : Set V) := ⟨u.1, Finset.mem_insert_of_mem huS⟩
      have hreach_u : ∀ z : ↑((insert v.1 S : Finset V) : Set V),
          (G.induce ((insert v.1 S : Finset V) : Set V)).Reachable z u' := by
        intro z
        rcases Finset.mem_insert.mp z.2 with hzv | hzS
        · have hadj : (G.induce ((insert v.1 S : Finset V) : Set V)).Adj z u' := by
            show G.Adj z.1 u.1
            rw [hzv]
            exact (G.adj_comm _ _).mp huv
          exact hadj.reachable
        · obtain ⟨p⟩ := hSconn ⟨z.1, hzS⟩ ⟨u.1, huS⟩
          obtain ⟨p'⟩ :=
            walk_lift_induce (T := insert v.1 S) p (fun w _ => Finset.mem_insert_of_mem w.2)
          exact ⟨p'⟩
      have : Nonempty ↑((insert v.1 S : Finset V) : Set V) := ⟨u'⟩
      exact ⟨fun x y => (hreach_u x).trans (hreach_u y).symm⟩

open Classical in
/-- If a vertex subset `A` contains no connected 4-subset of `G`, then every connected component
of the induced subgraph `G.induce A` has cardinality at most 3. -/
theorem connectedComponent_card_le_three_of_no_conn4 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V)
    (hno4 : ∀ S ∈ connectedSubsets G 4, ¬ S ⊆ A)
    (c : (G.induce (A : Set V)).ConnectedComponent) :
    (Finset.univ.filter (fun x : ↑(A : Set V) =>
      (G.induce (A : Set V)).connectedComponentMk x = c)).card ≤ 3 := by
  let compFinset : Finset ↑(A : Set V) :=
    Finset.univ.filter (fun x : ↑(A : Set V) => (G.induce (A : Set V)).connectedComponentMk x = c)
  let C : Finset V := compFinset.image Subtype.val
  have hC_card : C.card = compFinset.card :=
    Finset.card_image_of_injective compFinset Subtype.val_injective
  have hC_sub : C ⊆ A := by
    intro v hv
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
    exact x.2
  have hC_conn : (G.induce (C : Set V)).Connected := by
    obtain ⟨x₀, hx₀⟩ := c.nonempty_supp
    have hx₀_mem : x₀ ∈ compFinset := by
      simp only [compFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hx₀
    have hx₀C : x₀.1 ∈ C := Finset.mem_image.mpr ⟨x₀, hx₀_mem, rfl⟩
    have : Nonempty ↑(C : Set V) := ⟨⟨x₀.1, hx₀C⟩⟩
    refine ⟨fun a b => ?_⟩
    obtain ⟨a', ha'_comp, ha'_eq⟩ := Finset.mem_image.mp a.2
    obtain ⟨b', hb'_comp, hb'_eq⟩ := Finset.mem_image.mp b.2
    simp only [compFinset, Finset.mem_filter, Finset.mem_univ, true_and] at ha'_comp hb'_comp
    have hreach : (G.induce (A : Set V)).Reachable a' b' :=
      SimpleGraph.ConnectedComponent.exact (ha'_comp.trans hb'_comp.symm)
    obtain ⟨p⟩ := hreach
    have hp_in : ∀ z ∈ p.support, z.1 ∈ C := by
      intro z hz
      refine Finset.mem_image.mpr ⟨z, ?_, rfl⟩
      simp only [compFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      have hrz : (G.induce (A : Set V)).Reachable a' z := ⟨p.takeUntil z hz⟩
      rw [← ha'_comp]
      exact (SimpleGraph.ConnectedComponent.sound hrz).symm
    obtain ⟨p'⟩ := walk_lift_induce (T := C) p hp_in
    have ha_sub : (⟨a'.1, hp_in a' (SimpleGraph.Walk.start_mem_support p)⟩ : ↑(C : Set V)) = a :=
      Subtype.ext ha'_eq
    have hb_sub : (⟨b'.1, hp_in b' (SimpleGraph.Walk.end_mem_support p)⟩ : ↑(C : Set V)) = b :=
      Subtype.ext hb'_eq
    rw [ha_sub, hb_sub] at p'
    exact ⟨p'⟩
  by_contra hgt
  push Not at hgt
  change 3 < compFinset.card at hgt
  have h4le : 4 ≤ C.card := by omega
  obtain ⟨S, hSC, hScard, hSconn⟩ := exists_connected_subset_of_card_le G hC_conn 4 (by omega) h4le
  have hSmem : S ∈ connectedSubsets G 4 := by
    simp only [connectedSubsets, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hScard, hSconn⟩
  exact hno4 S hSmem (Finset.Subset.trans hSC hC_sub)

open Classical in
/-- Section 3 p. 4 good-label survival count: given finite labels `L` with associated vertex sets
`N : L → Finset V`, if every connected 4-set of `G` lies in at most 3 labels, then at least
`|L| - 3 * |connectedSubsets G 4|` labels contain no connected 4-set (and hence every connected
component of `G.induce (N ℓ)` has size at most 3). -/
theorem sec3_good_labels_count {V L : Type*} [Fintype V] [DecidableEq V]
    [Fintype L] [DecidableEq L]
    (G : SimpleGraph V) (N : L → Finset V)
    (hK44 : ∀ S ∈ connectedSubsets G 4, (Finset.univ.filter (fun ℓ : L => S ⊆ N ℓ)).card ≤ 3) :
    ∃ good : Finset L,
      Fintype.card L - 3 * (connectedSubsets G 4).card ≤ good.card ∧
      (∀ ℓ ∈ good, ∀ S ∈ connectedSubsets G 4, ¬ S ⊆ N ℓ) ∧
      (∀ ℓ ∈ good, ∀ c : (G.induce (N ℓ : Set V)).ConnectedComponent,
        (Finset.univ.filter (fun x : ↑(N ℓ : Set V) =>
          (G.induce (N ℓ : Set V)).connectedComponentMk x = c)).card ≤ 3) := by
  let bad : Finset L := Finset.univ.filter (fun ℓ : L => ∃ S ∈ connectedSubsets G 4, S ⊆ N ℓ)
  let good : Finset L := Finset.univ.filter (fun ℓ : L => ¬ ∃ S ∈ connectedSubsets G 4, S ⊆ N ℓ)
  have hbad_sub :
      bad ⊆ (connectedSubsets G 4).biUnion
        (fun S => Finset.univ.filter (fun ℓ : L => S ⊆ N ℓ)) := by
    intro ℓ hℓ
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
    obtain ⟨S, hS, hSN⟩ := hℓ
    refine Finset.mem_biUnion.mpr ⟨S, hS, ?_⟩
    simp [hSN]
  have hbad_card : bad.card ≤ 3 * (connectedSubsets G 4).card := by
    calc
      bad.card
          ≤ ((connectedSubsets G 4).biUnion
              (fun S => Finset.univ.filter (fun ℓ : L => S ⊆ N ℓ))).card :=
        Finset.card_le_card hbad_sub
      _ ≤ ∑ S ∈ connectedSubsets G 4, (Finset.univ.filter (fun ℓ : L => S ⊆ N ℓ)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _S ∈ connectedSubsets G 4, 3 := Finset.sum_le_sum hK44
      _ = 3 * (connectedSubsets G 4).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsplit : bad.card + good.card = Fintype.card L := by
    simpa [bad, good] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset L))
        (p := fun ℓ : L => ∃ S ∈ connectedSubsets G 4, S ⊆ N ℓ)
  refine ⟨good, by omega, ?_, ?_⟩
  · intro ℓ hℓ S hS hSN
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
    exact hℓ ⟨S, hS, hSN⟩
  · intro ℓ hℓ c
    refine connectedComponent_card_le_three_of_no_conn4 G (N ℓ) ?_ c
    intro S hS hSN
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
    exact hℓ ⟨S, hS, hSN⟩

end ConnectedSubsetsAndBlocks

section BfsBallVolume

open Classical in
/-- Section 3 p. 3 BFS ball volume upper bound: in a finite graph of maximum degree at most `r`,
the closed ball of radius `g` around any vertex `v₀` has cardinality at most `(r + 1)^g`. -/
theorem bfs_ball_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ)
    (hr : ∀ v : V, G.degree v ≤ r) (v₀ : V) (g : ℕ) :
    (Finset.univ.filter (fun v : V => G.edist v₀ v ≤ (g : ℕ∞))).card ≤ (r + 1) ^ g := by
  induction g with
  | zero =>
    have hball0 :
        Finset.univ.filter (fun v : V => G.edist v₀ v ≤ ((0 : ℕ) : ℕ∞)) = {v₀} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Nat.cast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff]
      exact eq_comm
    rw [hball0, Finset.card_singleton, pow_zero]
  | succ g ih =>
    let Bg : Finset V := Finset.univ.filter (fun v : V => G.edist v₀ v ≤ (g : ℕ∞))
    let Bg1 : Finset V := Finset.univ.filter (fun v : V => G.edist v₀ v ≤ ((g + 1 : ℕ) : ℕ∞))
    have hsub : Bg1 ⊆ Bg.biUnion (fun u => insert u (G.neighborFinset u)) := by
      intro v hv
      simp only [Bg1, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hne_top : G.edist v₀ v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top (g + 1)) hv
      obtain ⟨p, hp_len⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne_top
      have hp_le : p.length ≤ g + 1 := by
        have h1 : (p.length : ℕ∞) ≤ ((g + 1 : ℕ) : ℕ∞) := hp_len.symm ▸ hv
        exact Nat.cast_le.mp h1
      cases hrev : p.reverse with
      | nil =>
        refine Finset.mem_biUnion.mpr ⟨v₀, ?_, Finset.mem_insert_self v₀ _⟩
        simp [Bg]
      | @cons _ u _ hadj q =>
        have hq_len : q.length ≤ g := by
          have h1 : p.reverse.length = q.length + 1 := by rw [hrev]; rfl
          rw [SimpleGraph.Walk.length_reverse] at h1
          omega
        have hu_mem : u ∈ Bg := by
          simp only [Bg, Finset.mem_filter, Finset.mem_univ, true_and]
          calc
            G.edist v₀ u ≤ (q.reverse.length : ℕ∞) := SimpleGraph.edist_le q.reverse
            _ = (q.length : ℕ∞) := by rw [SimpleGraph.Walk.length_reverse]
            _ ≤ (g : ℕ∞) := Nat.cast_le.mpr hq_len
        refine Finset.mem_biUnion.mpr ⟨u, hu_mem, ?_⟩
        exact Finset.mem_insert_of_mem
          ((SimpleGraph.mem_neighborFinset G u v).mpr ((G.adj_comm _ _).mp hadj))
    calc
      Bg1.card
          ≤ (Bg.biUnion (fun u => insert u (G.neighborFinset u))).card := Finset.card_le_card hsub
      _ ≤ ∑ u ∈ Bg, (insert u (G.neighborFinset u)).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ Bg, (r + 1) := by
        refine Finset.sum_le_sum (fun u _ => ?_)
        have hcard_ins : (insert u (G.neighborFinset u)).card ≤ (G.neighborFinset u).card + 1 :=
          Finset.card_insert_le u (G.neighborFinset u)
        rw [SimpleGraph.card_neighborFinset_eq_degree] at hcard_ins
        have hru := hr u
        omega
      _ = Bg.card * (r + 1) := by simp
      _ ≤ (r + 1) ^ g * (r + 1) := Nat.mul_le_mul_right (r + 1) ih
      _ = (r + 1) ^ (g + 1) := by rw [pow_succ]

end BfsBallVolume

section Section3ParameterMargins

/-- Section 3 p. 3 moderate-degree margin: for `L ≥ 240^240` and `j = ⌊L^(1/60)⌋`,
`j^2 * log L < L^(1/24)`. -/
theorem sec3_moderate_deg_margin (L : ℝ) (hL : (240 : ℝ) ^ (240 : ℕ) ≤ L) :
    let j : ℕ := Nat.floor (L ^ ((1 : ℝ) / 60))
    (j : ℝ) ^ 2 * Real.log L < L ^ ((1 : ℝ) / 24) := by
  intro j
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hL_nonneg : 0 ≤ L := le_of_lt hL_pos
  have hj_le : (j : ℝ) ≤ L ^ ((1 : ℝ) / 60) :=
    Nat.floor_le (Real.rpow_nonneg hL_nonneg _)
  have hj_sq : (j : ℝ) ^ 2 ≤ L ^ ((1 : ℝ) / 30) := by
    calc
      (j : ℝ) ^ 2 ≤ (L ^ ((1 : ℝ) / 60)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg j) hj_le 2
      _ = (L ^ ((1 : ℝ) / 60)) ^ ((2 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
      _ = L ^ (((1 : ℝ) / 60) * 2) := by rw [← Real.rpow_mul hL_nonneg]; norm_num
      _ = L ^ ((1 : ℝ) / 30) := by norm_num
  have hL_240 : (240 : ℝ) ≤ L ^ ((1 : ℝ) / 240) := by
    calc
      (240 : ℝ) = ((240 : ℝ) ^ (240 : ℕ)) ^ ((1 : ℝ) / 240) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      _ ≤ L ^ ((1 : ℝ) / 240) :=
        Real.rpow_le_rpow (by positivity) hL (by norm_num)
  have hlog_lt : Real.log L < L ^ ((1 : ℝ) / 120) := by
    have hy_pos : 0 < L ^ ((1 : ℝ) / 240) := Real.rpow_pos_of_pos hL_pos _
    have hlog_y : Real.log (L ^ ((1 : ℝ) / 240)) ≤ L ^ ((1 : ℝ) / 240) - 1 :=
      Real.log_le_sub_one_of_pos hy_pos
    have hlog_eq : Real.log (L ^ ((1 : ℝ) / 240)) = ((1 : ℝ) / 240) * Real.log L :=
      Real.log_rpow hL_pos _
    have h1 : Real.log L < 240 * L ^ ((1 : ℝ) / 240) := by linarith
    have h2 : 240 * L ^ ((1 : ℝ) / 240) ≤ L ^ ((1 : ℝ) / 240) * L ^ ((1 : ℝ) / 240) :=
      mul_le_mul_of_nonneg_right hL_240 (le_of_lt hy_pos)
    have h3 : L ^ ((1 : ℝ) / 240) * L ^ ((1 : ℝ) / 240) = L ^ ((1 : ℝ) / 120) := by
      rw [← Real.rpow_add hL_pos]
      norm_num
    linarith
  have hL_ge_one : 1 ≤ L := le_trans (by norm_num) hL
  have hlog_nonneg : 0 ≤ Real.log L := Real.log_nonneg hL_ge_one
  have hL30_pos : 0 < L ^ ((1 : ℝ) / 30) := Real.rpow_pos_of_pos hL_pos _
  have hprod_eq : L ^ ((1 : ℝ) / 30) * L ^ ((1 : ℝ) / 120) = L ^ ((1 : ℝ) / 24) := by
    rw [← Real.rpow_add hL_pos]
    norm_num
  calc
    (j : ℝ) ^ 2 * Real.log L ≤ L ^ ((1 : ℝ) / 30) * Real.log L :=
      mul_le_mul_of_nonneg_right hj_sq hlog_nonneg
    _ < L ^ ((1 : ℝ) / 30) * L ^ ((1 : ℝ) / 120) :=
      mul_lt_mul_of_pos_left hlog_lt hL30_pos
    _ = L ^ ((1 : ℝ) / 24) := hprod_eq

/-- Section 3 pp. 3-4 Rao sunflower parameter margin: for `L ≥ 2`, `q = 2^(L^4)`, `u = 2^(L^6)`,
and `1 ≤ l ≤ 2^(2^L)`, we have `log (q * log (q * l)) < log u`. -/
theorem sec3_rao_param_margin (L l : ℝ) (hL : 2 ≤ L) (hl1 : 1 ≤ l)
    (hl : l ≤ (2 : ℝ) ^ ((2 : ℝ) ^ L)) :
    let q : ℝ := (2 : ℝ) ^ (L ^ 4)
    let u : ℝ := (2 : ℝ) ^ (L ^ 6)
    Real.log (q * Real.log (q * l)) < Real.log u := by
  intro q u
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le_one : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog2_gt_half : (1 : ℝ) / 2 < Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hL4_pos : 0 < L ^ 4 := by positivity
  have hql_gt_one : 1 < q * l := by
    have hq_gt_one : 1 < q := Real.one_lt_rpow (by norm_num) hL4_pos
    nlinarith
  have hlog_ql_pos : 0 < Real.log (q * l) := Real.log_pos hql_gt_one
  have hql_le : q * l ≤ (2 : ℝ) ^ (L ^ 4 + (2 : ℝ) ^ L) := by
    have hmul : q * l ≤ q * (2 : ℝ) ^ ((2 : ℝ) ^ L) :=
      mul_le_mul_of_nonneg_left hl (le_of_lt hq_pos)
    have hrpow : q * (2 : ℝ) ^ ((2 : ℝ) ^ L) = (2 : ℝ) ^ (L ^ 4 + (2 : ℝ) ^ L) := by
      dsimp only [q]
      rw [← Real.rpow_add (by norm_num)]
    linarith
  have hlog_ql_le : Real.log (q * l) ≤ L ^ 4 + (2 : ℝ) ^ L := by
    have h1 : Real.log (q * l) ≤ Real.log ((2 : ℝ) ^ (L ^ 4 + (2 : ℝ) ^ L)) :=
      Real.log_le_log (by linarith) hql_le
    rw [Real.log_rpow (by norm_num)] at h1
    have hsum_nonneg : 0 ≤ L ^ 4 + (2 : ℝ) ^ L := by positivity
    nlinarith
  have hL4_exp : L ^ 4 ≤ Real.exp (4 * L) := by
    have hL_exp : L ≤ Real.exp L := by
      have h := Real.add_one_le_exp L
      linarith
    calc
      L ^ 4 ≤ (Real.exp L) ^ 4 := pow_le_pow_left₀ (by linarith) hL_exp 4
      _ = Real.exp ((4 : ℕ) * L) := (Real.exp_nat_mul L 4).symm
      _ = Real.exp (4 * L) := by norm_num
  have h2L_exp : (2 : ℝ) ^ L ≤ Real.exp (4 * L) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hsum_exp : L ^ 4 + (2 : ℝ) ^ L ≤ Real.exp (4 * L + 1) := by
    have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by
      have h := Real.add_one_le_exp (1 : ℝ)
      linarith
    calc
      L ^ 4 + (2 : ℝ) ^ L ≤ Real.exp (4 * L) + Real.exp (4 * L) := by linarith
      _ = 2 * Real.exp (4 * L) := by ring
      _ ≤ Real.exp 1 * Real.exp (4 * L) :=
        mul_le_mul_of_nonneg_right h2_le_e (le_of_lt (Real.exp_pos _))
      _ = Real.exp (4 * L + 1) := by rw [← Real.exp_add]; ring_nf
  have hlog_log_le : Real.log (Real.log (q * l)) ≤ 4 * L + 1 := by
    calc
      Real.log (Real.log (q * l)) ≤ Real.log (Real.exp (4 * L + 1)) :=
        Real.log_le_log hlog_ql_pos (le_trans hlog_ql_le hsum_exp)
      _ = 4 * L + 1 := Real.log_exp _
  have hlhs_eq : Real.log (q * Real.log (q * l)) = L ^ 4 * Real.log 2 + Real.log (Real.log (q * l)) := by
    rw [Real.log_mul (ne_of_gt hq_pos) (ne_of_gt hlog_ql_pos)]
    dsimp only [q]
    rw [Real.log_rpow (by norm_num)]
  have hrhs_eq : Real.log u = L ^ 6 * Real.log 2 := by
    dsimp only [u]
    rw [Real.log_rpow (by norm_num)]
  rw [hlhs_eq, hrhs_eq]
  have hpoly : 2 * (4 * L + 1) < L ^ 6 - L ^ 4 := by
    have hL2 : 4 ≤ L ^ 2 := by nlinarith
    have hL3 : 8 ≤ L ^ 3 := by nlinarith
    have hL4 : 16 ≤ L ^ 4 := by nlinarith
    have hL5 : 32 ≤ L ^ 5 := by nlinarith
    nlinarith
  nlinarith

/-- Exact Section 3 p. 4 term simplification for violating cycles of length `2j` (`b = 4`). -/
theorem sec3_block_cycle_term_eq (N : ℕ) (h q : ℝ) (hq : 0 < q) (j : ℕ) (hj : 1 ≤ j) :
    (N : ℝ) * (h * q) ^ (j - 1) * q ^ ((3 : ℝ) / 4) * (h / q) ^ j =
      (N : ℝ) * q ^ (-(1 : ℝ) / 4) * h ^ (2 * j - 1) := by
  have hq_ne : q ≠ 0 := ne_of_gt hq
  have hq_pow : q ^ (j - 1) * q ^ ((3 : ℝ) / 4) / q ^ j = q ^ (-(1 : ℝ) / 4) := by
    have h1 : q ^ (j - 1) / q ^ j = q ^ (-(1 : ℝ)) := by
      have hj_eq : j = (j - 1) + 1 := by omega
      conv_lhs => rhs; rw [hj_eq, pow_succ]
      rw [Real.rpow_neg_one]
      field_simp [hq_ne]
    calc
      q ^ (j - 1) * q ^ ((3 : ℝ) / 4) / q ^ j
          = (q ^ (j - 1) / q ^ j) * q ^ ((3 : ℝ) / 4) := by ring
      _ = q ^ (-(1 : ℝ)) * q ^ ((3 : ℝ) / 4) := by rw [h1]
      _ = q ^ (-(1 : ℝ) + (3 : ℝ) / 4) := (Real.rpow_add hq _ _).symm
      _ = q ^ (-(1 : ℝ) / 4) := by norm_num
  have hh_pow : h ^ (j - 1) * h ^ j = h ^ (2 * j - 1) := by
    rw [← pow_add]
    congr 1
    omega
  calc
    (N : ℝ) * (h * q) ^ (j - 1) * q ^ ((3 : ℝ) / 4) * (h / q) ^ j
        = (N : ℝ) * (h ^ (j - 1) * h ^ j) * (q ^ (j - 1) * q ^ ((3 : ℝ) / 4) / q ^ j) := by
      rw [mul_pow, div_pow]
      ring
    _ = (N : ℝ) * h ^ (2 * j - 1) * q ^ (-(1 : ℝ) / 4) := by rw [hh_pow, hq_pow]
    _ = (N : ℝ) * q ^ (-(1 : ℝ) / 4) * h ^ (2 * j - 1) := by ring

private lemma geom_odd_pow_sum_le (h : ℝ) (hh : 2 ≤ h) :
    ∀ m : ℕ, ∑ j ∈ Finset.Icc 2 m, h ^ (2 * j - 1) ≤ h ^ (2 * m) := by
  intro m
  induction m with
  | zero =>
    simp
  | succ m ih =>
    by_cases hm : m < 1
    · have hm0 : m = 0 := by omega
      subst hm0
      have hIcc : Finset.Icc 2 1 = ∅ := by decide
      rw [hIcc, Finset.sum_empty]
      positivity
    · have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m + 1 ∉ Finset.Icc 2 m := by
        simp only [Finset.mem_Icc]
        omega
      rw [hIcc, Finset.sum_insert hnotmem]
      have hexp : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [hexp]
      have h2m_nonneg : 0 ≤ h ^ (2 * m) := by positivity
      have hquad : 1 + h ≤ h ^ 2 := by nlinarith
      calc
        h ^ (2 * m + 1) + ∑ j ∈ Finset.Icc 2 m, h ^ (2 * j - 1)
            ≤ h ^ (2 * m + 1) + h ^ (2 * m) := by linarith
        _ = h ^ (2 * m) * (1 + h) := by rw [pow_succ]; ring
        _ ≤ h ^ (2 * m) * h ^ 2 := mul_le_mul_of_nonneg_left hquad h2m_nonneg
        _ = h ^ (2 * (m + 1)) := by rw [← pow_add, show 2 * m + 2 = 2 * (m + 1) by omega]

/-- Section 3 p. 4 violating-cycle geometric sum bound: whenever `h ≥ 2`, `q > 0`, `ε > 0`, and
`g₀ * log h + log (1 / ε) ≤ log q / 4`, the violating-cycle geometric sum
`∑_{2 ≤ j ≤ g₀/2} h^(2j-1) * q^(-1/4)` is at most `ε`. -/
theorem sec3_block_cycle_expectation_margin (g₀ : ℕ) (h q ε : ℝ)
    (hh : 2 ≤ h) (hq : 0 < q) (hε : 0 < ε)
    (hmargin : (g₀ : ℝ) * Real.log h + Real.log (1 / ε) ≤ Real.log q / 4) :
    ∑ j ∈ Finset.Icc 2 (g₀ / 2), h ^ (2 * j - 1) * q ^ (-(1 : ℝ) / 4) ≤ ε := by
  have hh_pos : 0 < h := by linarith
  have hq_rpow_pos : 0 < q ^ (-(1 : ℝ) / 4) := Real.rpow_pos_of_pos hq _
  have hsum_le : ∑ j ∈ Finset.Icc 2 (g₀ / 2), h ^ (2 * j - 1) ≤ h ^ g₀ := by
    calc
      ∑ j ∈ Finset.Icc 2 (g₀ / 2), h ^ (2 * j - 1) ≤ h ^ (2 * (g₀ / 2)) :=
        geom_odd_pow_sum_le h hh (g₀ / 2)
      _ ≤ h ^ g₀ := pow_le_pow_right₀ (by linarith) (by omega)
  have hprod_le : h ^ g₀ * q ^ (-(1 : ℝ) / 4) ≤ ε := by
    have hlog_lhs : Real.log (h ^ g₀ * q ^ (-(1 : ℝ) / 4)) = (g₀ : ℝ) * Real.log h - Real.log q / 4 := by
      rw [Real.log_mul (ne_of_gt (pow_pos hh_pos g₀)) (ne_of_gt hq_rpow_pos),
        Real.log_pow, Real.log_rpow hq]
      ring
    have hlog_inv : Real.log (1 / ε) = -Real.log ε := by
      rw [one_div, Real.log_inv]
    have hlog_le : Real.log (h ^ g₀ * q ^ (-(1 : ℝ) / 4)) ≤ Real.log ε := by
      rw [hlog_lhs]
      rw [hlog_inv] at hmargin
      linarith
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log (mul_pos (pow_pos hh_pos g₀) hq_rpow_pos), Real.exp_log hε] at hexp
    exact hexp
  calc
    ∑ j ∈ Finset.Icc 2 (g₀ / 2), h ^ (2 * j - 1) * q ^ (-(1 : ℝ) / 4)
        = (∑ j ∈ Finset.Icc 2 (g₀ / 2), h ^ (2 * j - 1)) * q ^ (-(1 : ℝ) / 4) := by
      rw [Finset.sum_mul]
    _ ≤ h ^ g₀ * q ^ (-(1 : ℝ) / 4) :=
      mul_le_mul_of_nonneg_right hsum_le (le_of_lt hq_rpow_pos)
    _ ≤ ε := hprod_le

/-- Full Section 3 p. 4 violating-cycle expected count bound scaled by `N`. -/
theorem sec3_block_cycle_expectation_N (N g₀ : ℕ) (h q ε : ℝ)
    (hh : 2 ≤ h) (hq : 0 < q) (hε : 0 < ε)
    (hmargin : (g₀ : ℝ) * Real.log h + Real.log (1 / ε) ≤ Real.log q / 4) :
    ∑ j ∈ Finset.Icc 2 (g₀ / 2), (N : ℝ) * (h * q) ^ (j - 1) * q ^ ((3 : ℝ) / 4) * (h / q) ^ j ≤
      ε * (N : ℝ) := by
  have hcongr :
      ∑ j ∈ Finset.Icc 2 (g₀ / 2), (N : ℝ) * (h * q) ^ (j - 1) * q ^ ((3 : ℝ) / 4) * (h / q) ^ j =
        (N : ℝ) * ∑ j ∈ Finset.Icc 2 (g₀ / 2), h ^ (2 * j - 1) * q ^ (-(1 : ℝ) / 4) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj1 : 1 ≤ j := by
      have := (Finset.mem_Icc.mp hj).1
      omega
    rw [sec3_block_cycle_term_eq N h q hq j hj1]
    ring
  rw [hcongr]
  have hm := sec3_block_cycle_expectation_margin g₀ h q ε hh hq hε hmargin
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  nlinarith

end Section3ParameterMargins

end Conjectures.Erdos.P585
