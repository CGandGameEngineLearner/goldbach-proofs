import Mathlib

/-!
# Cycles, Alternating Switches, Non-Reversible Lazy Contraction, and Oriented Degeneracy

Self-contained Mathlib formalization of core graph-theoretic and Markov-chain components
for Erdos Problem 585 (Wang-Yu):

1. Connected 2-regular finite graphs contain a Hamiltonian `SimpleGraph.Walk.IsCycle`
   (`exists_hamilton_cycle_of_connected_two_regular`).
2. Even-cycle alternating switches preserve 2-regular spanning subgraphs
   (`symmDiff_matching_switch_degree`, `alternating_even_cycle_switch`), 4-cycle switches
   across distinct components strictly reduce connected component count
   (`two_regular_switch_merges_components`), and iterative component-reducing switches
   yield a Hamiltonian cycle (`exists_hamilton_cycle_of_two_regular_switches`,
   `exists_hamilton_cycle_of_four_cycle_switches`).
3. Non-reversible lazy variance contraction (`lazy_variance_contraction`) and non-reversible
   L2-to-pointwise mixing bounds (`nonreversible_pointwise_mixing_bound`,
   `nonreversible_mixing_two_sided`, `nonreversible_mixing_of_spectral_gap`) from Section 6.
4. Bounded-outdegree orientations imply 2r-degeneracy (`induced_twice_edges_le_of_outdegree_le`,
   `exists_deg_le_two_mul_of_outdegree_le`, `exists_induced_deg_le_two_mul_of_outdegree_le`)
   and the exact Claim 3.1 forward/backward cycle-step exponent bounds
   (`cycle_orientation_forward_majority`, `walk_orientation_forward_majority`,
   `claim31_cycle_exponent_even`, `claim31_cycle_exponent_odd`,
   `claim31_cycle_exponent_bound`, `claim31_rpow_bound`).
-/

namespace Conjectures.Erdos.P585

open scoped BigOperators symmDiff

/-! ### Section 1: Connected 2-Regular Finite Graphs Have a Hamiltonian Cycle -/

section TwoRegularHamilton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Directed edges of a simple graph `H`. -/
abbrev TwoRegDirEdge (H : SimpleGraph V) := { e : V × V // H.Adj e.1 e.2 }

/-- In a 2-regular graph, erasing one neighbor `w` from `H.neighborFinset v` leaves a singleton. -/
lemma card_erase_neighborFinset_eq_one
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hreg : ∀ v : V, H.degree v = 2) {v w : V} (hvw : H.Adj v w) :
    ((H.neighborFinset v).erase w).card = 1 := by
  have hw : w ∈ H.neighborFinset v := (H.mem_neighborFinset v w).2 hvw
  rw [Finset.card_erase_of_mem hw, H.card_neighborFinset_eq_degree, hreg v]

/-- In a 2-regular graph, given `H.Adj v w`, there exists a unique neighbor `z ≠ w` of `v`. -/
lemma exists_unique_other_neighbor
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hreg : ∀ v : V, H.degree v = 2) {v w : V} (hvw : H.Adj v w) :
    ∃ z : V, H.Adj v z ∧ z ≠ w ∧ ∀ y : V, H.Adj v y → y = w ∨ y = z := by
  have hcard := card_erase_neighborFinset_eq_one H hreg hvw
  rcases Finset.card_eq_one.mp hcard with ⟨z, hz⟩
  have hz_mem : z ∈ (H.neighborFinset v).erase w := by rw [hz]; exact Finset.mem_singleton_self z
  have hz_ne : z ≠ w := (Finset.mem_erase.mp hz_mem).1
  have hz_adj : H.Adj v z := (H.mem_neighborFinset v z).1 (Finset.mem_erase.mp hz_mem).2
  refine ⟨z, hz_adj, hz_ne, fun y hy => ?_⟩
  by_cases hyw : y = w
  · exact Or.inl hyw
  · right
    have hy_mem : y ∈ (H.neighborFinset v).erase w :=
      Finset.mem_erase.mpr ⟨hyw, (H.mem_neighborFinset v y).2 hy⟩
    rw [hz] at hy_mem
    exact Finset.mem_singleton.mp hy_mem

/-- In a 2-regular graph, two distinct neighbors of `v` exhaust all neighbors of `v`. -/
lemma adj_eq_or_eq_of_two_regular
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hreg : ∀ v : V, H.degree v = 2) {v w₁ w₂ y : V}
    (hw₁ : H.Adj v w₁) (hw₂ : H.Adj v w₂) (hne : w₁ ≠ w₂) (hy : H.Adj v y) :
    y = w₁ ∨ y = w₂ := by
  rcases exists_unique_other_neighbor H hreg hw₁ with ⟨z, _, _, hall⟩
  rcases hall w₂ hw₂ with rfl | rfl
  · exact (hne rfl).elim
  · exact hall y hy

/-- Choose the unique neighbor of `v` other than `w` in a 2-regular graph. -/
noncomputable def twoRegOther
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hreg : ∀ v : V, H.degree v = 2) {v w : V} (hvw : H.Adj v w) : V :=
  Classical.choose (exists_unique_other_neighbor H hreg hvw)

lemma twoRegOther_adj
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hreg : ∀ v : V, H.degree v = 2) {v w : V} (hvw : H.Adj v w) :
    H.Adj v (twoRegOther H hreg hvw) :=
  (Classical.choose_spec (exists_unique_other_neighbor H hreg hvw)).1

lemma twoRegOther_ne
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hreg : ∀ v : V, H.degree v = 2) {v w : V} (hvw : H.Adj v w) :
    twoRegOther H hreg hvw ≠ w :=
  (Classical.choose_spec (exists_unique_other_neighbor H hreg hvw)).2.1

lemma twoRegOther_eq_of_adj_ne
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hreg : ∀ v : V, H.degree v = 2) {v w y : V} (hvw : H.Adj v w)
    (hvy : H.Adj v y) (hyw : y ≠ w) :
    y = twoRegOther H hreg hvw := by
  have hall := (Classical.choose_spec (exists_unique_other_neighbor H hreg hvw)).2.2
  rcases hall y hvy with rfl | h
  · exact (hyw rfl).elim
  · exact h

/-- Non-backtracking step on directed edges of a 2-regular graph. -/
noncomputable def twoRegStep
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hreg : ∀ v : V, H.degree v = 2) (e : TwoRegDirEdge H) : TwoRegDirEdge H :=
  ⟨(e.1.2, twoRegOther H hreg e.2.symm), twoRegOther_adj H hreg e.2.symm⟩

/-- Reversal of a directed edge. -/
def twoRegRev (H : SimpleGraph V) (e : TwoRegDirEdge H) : TwoRegDirEdge H :=
  ⟨(e.1.2, e.1.1), e.2.symm⟩

lemma twoRegStep_fst
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hreg : ∀ v : V, H.degree v = 2) (e : TwoRegDirEdge H) :
    (twoRegStep H hreg e).1.1 = e.1.2 := rfl

lemma twoRegStep_snd_ne_fst
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hreg : ∀ v : V, H.degree v = 2) (e : TwoRegDirEdge H) :
    (twoRegStep H hreg e).1.2 ≠ e.1.1 :=
  twoRegOther_ne H hreg e.2.symm

lemma twoRegStep_injective
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hreg : ∀ v : V, H.degree v = 2) :
    Function.Injective (twoRegStep H hreg) := by
  intro e₁ e₂ heq
  have h1 : e₁.1.2 = e₂.1.2 := congrArg (fun x => x.1.1) heq
  have h2 : twoRegOther H hreg e₁.2.symm = twoRegOther H hreg e₂.2.symm :=
    congrArg (fun x => x.1.2) heq
  rcases e₁ with ⟨⟨a₁, b₁⟩, h₁⟩
  rcases e₂ with ⟨⟨a₂, b₂⟩, h₂⟩
  dsimp at h1 h2
  subst h1
  have hne : a₁ ≠ twoRegOther H hreg h₂.symm := by
    rw [← h2]
    exact (twoRegOther_ne H hreg h₁.symm).symm
  have ha : a₁ = a₂ := by
    have hcases := adj_eq_or_eq_of_two_regular H hreg h₂.symm
      (twoRegOther_adj H hreg h₂.symm) (twoRegOther_ne H hreg h₂.symm).symm h₁.symm
    rcases hcases with rfl | hEq
    · rfl
    · exact (hne hEq).elim
  subst ha
  rfl

lemma twoRegStep_rev_step
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hreg : ∀ v : V, H.degree v = 2) (e : TwoRegDirEdge H) :
    twoRegStep H hreg (twoRegRev H (twoRegStep H hreg e)) = twoRegRev H e := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · dsimp [twoRegStep, twoRegRev]
    symm
    exact twoRegOther_eq_of_adj_ne H hreg
      (twoRegOther_adj H hreg e.2.symm) e.2.symm (twoRegOther_ne H hreg e.2.symm).symm

omit [Fintype V] [DecidableEq V] in
lemma twoRegRev_ne_self (H : SimpleGraph V) (e : TwoRegDirEdge H) :
    twoRegRev H e ≠ e := by
  intro h
  have h1 : e.1.2 = e.1.1 := congrArg (fun x => x.1.1) h
  exact e.2.ne h1.symm

lemma twoRegStep_ne_rev
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hreg : ∀ v : V, H.degree v = 2) (e : TwoRegDirEdge H) :
    twoRegStep H hreg e ≠ twoRegRev H e := by
  intro h
  have h2 : (twoRegStep H hreg e).1.2 = e.1.1 := congrArg (fun x => x.1.2) h
  exact twoRegStep_snd_ne_fst H hreg e h2

/-- Iterating the non-backtracking step can never reverse a directed edge. -/
lemma twoRegStep_iterate_ne_rev
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hreg : ∀ v : V, H.degree v = 2) :
    ∀ (m : ℕ) (e : TwoRegDirEdge H), (twoRegStep H hreg)^[m] e ≠ twoRegRev H e := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro e
    match m with
    | 0 =>
      simpa using (twoRegRev_ne_self H e).symm
    | 1 =>
      simpa using twoRegStep_ne_rev H hreg e
    | k + 2 =>
      intro heq
      have hstep : (twoRegStep H hreg)^[k + 2] e =
          twoRegStep H hreg ((twoRegStep H hreg)^[k] (twoRegStep H hreg e)) := by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
      rw [hstep, ← twoRegStep_rev_step H hreg e] at heq
      have hinj := twoRegStep_injective H hreg heq
      exact ih k (by omega) (twoRegStep H hreg e) hinj

/-- Walk of length `d` along consecutive non-backtracking steps starting at step `k`. -/
noncomputable def twoRegWalk
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hreg : ∀ v : V, H.degree v = 2) (e₀ : TwoRegDirEdge H) :
    ∀ (k d : ℕ),
      H.Walk (((twoRegStep H hreg)^[k] e₀).1.1)
             (((twoRegStep H hreg)^[k + d] e₀).1.1)
  | k, 0 => SimpleGraph.Walk.nil
  | k, d + 1 =>
    have hadj : H.Adj (((twoRegStep H hreg)^[k] e₀).1.1)
                      (((twoRegStep H hreg)^[k + 1] e₀).1.1) := by
      rw [Function.iterate_succ_apply', twoRegStep_fst]
      exact ((twoRegStep H hreg)^[k] e₀).2
    have hidx : k + 1 + d = k + (d + 1) := by omega
    SimpleGraph.Walk.cons hadj ((twoRegWalk H hreg e₀ (k + 1) d).copy rfl (by rw [hidx]))

lemma twoRegWalk_length
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hreg : ∀ v : V, H.degree v = 2) (e₀ : TwoRegDirEdge H) (k d : ℕ) :
    (twoRegWalk H hreg e₀ k d).length = d := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih =>
    rw [twoRegWalk, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_copy, ih]

lemma twoRegWalk_support
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hreg : ∀ v : V, H.degree v = 2) (e₀ : TwoRegDirEdge H) (k d : ℕ) :
    (twoRegWalk H hreg e₀ k d).support =
      (List.range (d + 1)).map (fun i => ((twoRegStep H hreg)^[k + i] e₀).1.1) := by
  induction d generalizing k with
  | zero =>
    simp [twoRegWalk]
  | succ d ih =>
    rw [twoRegWalk, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_copy, ih]
    conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    dsimp
    rw [show k + 1 + i = k + (i + 1) by omega]

/-- In a finite 2-regular graph, every directed edge `(a, b)` starts a simple cycle
    `cons hab q` spanning the connected component of `a`, with `s(a, b) ∉ q.edges`. -/
theorem exists_cycle_spanning_component_of_two_regular_edge
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hreg : ∀ v : V, H.degree v = 2) {a b : V} (hab : H.Adj a b) :
    ∃ (q : H.Walk b a),
      (SimpleGraph.Walk.cons hab q).IsCycle ∧
      s(a, b) ∉ q.edges ∧
      ∀ x : V, x ∈ (SimpleGraph.Walk.cons hab q).support ↔ H.Reachable a x := by
  let step := twoRegStep H hreg
  let e₀ : TwoRegDirEdge H := ⟨(a, b), hab⟩
  let vert : ℕ → V := fun k => (step^[k] e₀).1.1
  have hvert0 : vert 0 = a := rfl
  have hstep_snd : ∀ k : ℕ, (step^[k] e₀).1.2 = vert (k + 1) := by
    intro k
    change (step^[k] e₀).1.2 = (step^[k + 1] e₀).1.1
    rw [Function.iterate_succ_apply']
    rfl
  have hvert1 : vert 1 = b := by
    rw [← hstep_snd 0]
    rfl
  have hvert_adj : ∀ k : ℕ, H.Adj (vert k) (vert (k + 1)) := by
    intro k
    rw [← hstep_snd k]
    exact (step^[k] e₀).2
  have hvert_nonback : ∀ k : ℕ, vert (k + 2) ≠ vert k := by
    intro k
    rw [← hstep_snd (k + 1)]
    have h1 : step^[k + 1] e₀ = step (step^[k] e₀) := Function.iterate_succ_apply' step k e₀
    rw [h1]
    exact twoRegStep_snd_ne_fst H hreg (step^[k] e₀)
  have hex_ret : ∃ m : ℕ, 0 < m ∧ vert m = a := by
    rcases Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => step^[k] e₀) with ⟨k₁, k₂, hne, heq⟩
    have hstep_inj : Function.Injective step := twoRegStep_injective H hreg
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨k₂ - k₁, Nat.sub_pos_of_lt hlt, ?_⟩
      have hdecomp : step^[k₂] e₀ = step^[k₁] (step^[k₂ - k₁] e₀) := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt)]
      rw [hdecomp] at heq
      have hback : e₀ = step^[k₂ - k₁] e₀ := hstep_inj.iterate k₁ heq
      exact congrArg (fun x => x.1.1) hback.symm
    · refine ⟨k₁ - k₂, Nat.sub_pos_of_lt hgt, ?_⟩
      have hdecomp : step^[k₁] e₀ = step^[k₂] (step^[k₁ - k₂] e₀) := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hgt)]
      rw [hdecomp] at heq
      have hback : step^[k₁ - k₂] e₀ = e₀ := hstep_inj.iterate k₂ heq
      exact congrArg (fun x => x.1.1) hback
  classical
  let n : ℕ := Nat.find hex_ret
  have hn_pos : 0 < n := (Nat.find_spec hex_ret).1
  have hn_eq : vert n = a := (Nat.find_spec hex_ret).2
  have hn_min : ∀ m : ℕ, 0 < m → m < n → vert m ≠ a := by
    intro m hm_pos hm_lt hm_eq
    exact Nat.find_min hex_ret hm_lt ⟨hm_pos, hm_eq⟩
  have hn_ge3 : 3 ≤ n := by
    have h1 : n ≠ 1 := by
      intro hn1
      have : b = a := by rw [← hvert1, ← hn1, hn_eq]
      exact hab.ne this.symm
    have h2 : n ≠ 2 := by
      intro hn2
      have hnb := hvert_nonback 0
      rw [show (0 : ℕ) + 2 = n by omega, hn_eq, hvert0] at hnb
      exact hnb rfl
    omega
  have hvert_inj : ∀ i j : ℕ, i < j → j < n → vert i ≠ vert j := by
    by_contra hnot
    push Not at hnot
    have hex_dup : ∃ i : ℕ, ∃ j : ℕ, i < j ∧ j < n ∧ vert i = vert j := hnot
    set i₀ : ℕ := Nat.find hex_dup
    rcases Nat.find_spec hex_dup with ⟨j₀, hi₀j₀, hj₀n, hveq⟩
    have hi₀_min : ∀ i' j' : ℕ, i' < i₀ → i' < j' → j' < n → vert i' ≠ vert j' := by
      intro i' j' hi' hij' hj'n hEq
      exact Nat.find_min hex_dup hi' ⟨j', hij', hj'n, hEq⟩
    have hi₀_pos : 0 < i₀ := by
      by_contra h0
      have hi0 : Nat.find hex_dup = 0 := by omega
      rw [hi0] at hi₀j₀ hveq
      exact hn_min j₀ hi₀j₀ hj₀n (by rw [← hveq, hvert0])
    let i' := i₀ - 1
    let j' := j₀ - 1
    have hi'_eq : i' + 1 = i₀ := by omega
    have hj'_eq : j' + 1 = j₀ := by omega
    have hv_eq : vert (i' + 1) = vert (j' + 1) := by rw [hi'_eq, hj'_eq]; exact hveq
    have hnb_i : vert i' ≠ vert (i' + 2) := (hvert_nonback i').symm
    have hadj_j1 : H.Adj (vert (i' + 1)) (vert j') := by
      rw [hv_eq]
      exact (hvert_adj j').symm
    have hadj_j2 : H.Adj (vert (i' + 1)) (vert (j' + 2)) := by
      rw [hv_eq]
      exact hvert_adj (j' + 1)
    have hnb_j : vert j' ≠ vert (j' + 2) := (hvert_nonback j').symm
    have hcase1 := adj_eq_or_eq_of_two_regular H hreg (hvert_adj i').symm
      (hvert_adj (i' + 1)) hnb_i hadj_j1
    have hcase2 := adj_eq_or_eq_of_two_regular H hreg (hvert_adj i').symm
      (hvert_adj (i' + 1)) hnb_i hadj_j2
    rcases hcase1 with hji | hji2
    · exact hi₀_min i' j' (by omega) (by omega) (by omega) hji.symm
    · rcases hcase2 with hj2i | hj2i2
      · by_cases hlt : j' + 2 < n
        · exact hi₀_min i' (j' + 2) (by omega) (by omega) hlt hj2i.symm
        · have hj2n : j' + 2 = n := by omega
          have hvi'_a : vert i' = a := by rw [← hj2i, hj2n, hn_eq]
          have hi'_zero : i' = 0 := by
            by_contra hne0
            exact hn_min i' (by omega) (by omega) hvi'_a
          have hi₀1 : i₀ = 1 := by omega
          have hj₀_pred : j₀ = n - 1 := by omega
          have hrev_eq : step^[n - 1] e₀ = twoRegRev H e₀ := by
            apply Subtype.ext
            apply Prod.ext
            · change vert (n - 1) = b
              have hvi0 : vert i₀ = b := by rw [hi₀1, hvert1]
              rw [← hj₀_pred, ← hveq, hvi0]
            · change (step^[n - 1] e₀).1.2 = a
              rw [hstep_snd (n - 1), show n - 1 + 1 = n by omega, hn_eq]
          exact twoRegStep_iterate_ne_rev H hreg (n - 1) e₀ hrev_eq
      · exact hnb_j (hji2.trans hj2i2.symm)
  have h1n : 1 + (n - 1) = n := by omega
  have hvert1' : ((twoRegStep H hreg)^[1] e₀).1.1 = b := hvert1
  have hn_eq' : ((twoRegStep H hreg)^[1 + (n - 1)] e₀).1.1 = a := by
    rw [h1n]
    exact hn_eq
  let q : H.Walk b a := (twoRegWalk H hreg e₀ 1 (n - 1)).copy hvert1' hn_eq'
  let p : H.Walk a a := SimpleGraph.Walk.cons hab q
  have hq_support : q.support = (List.range n).map (fun i => vert (1 + i)) := by
    change ((twoRegWalk H hreg e₀ 1 (n - 1)).copy hvert1' hn_eq').support = _
    rw [SimpleGraph.Walk.support_copy, twoRegWalk_support]
    have hsucc : n - 1 + 1 = n := by omega
    rw [hsucc]
  have hp_len : p.length = n := by
    have hq_len : q.length = n - 1 := by
      change ((twoRegWalk H hreg e₀ 1 (n - 1)).copy hvert1' hn_eq').length = n - 1
      rw [SimpleGraph.Walk.length_copy, twoRegWalk_length]
    change (SimpleGraph.Walk.cons hab q).length = n
    rw [SimpleGraph.Walk.length_cons, hq_len]
    omega
  have hq_nodup : q.support.Nodup := by
    rw [hq_support, List.nodup_map_iff_inj_on List.nodup_range]
    intro x hx y hy hxy
    rw [List.mem_range] at hx hy
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · by_cases hy_last : 1 + y = n
      · have hxa : vert (1 + x) = a := by rw [hxy, hy_last, hn_eq]
        exact hn_min (1 + x) (by omega) (by omega) hxa
      · exact hvert_inj (1 + x) (1 + y) (by omega) (by omega) hxy
    · by_cases hx_last : 1 + x = n
      · have hya : vert (1 + y) = a := by rw [← hxy, hx_last, hn_eq]
        exact hn_min (1 + y) (by omega) (by omega) hya
      · exact hvert_inj (1 + y) (1 + x) (by omega) (by omega) hxy.symm
  have hp_cycle : p.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, by rw [hp_len]; exact hn_ge3⟩
    rw [SimpleGraph.Walk.isPath_def,
      SimpleGraph.Walk.support_tail_of_not_nil p SimpleGraph.Walk.not_nil_cons]
    exact hq_nodup
  have hnot_mem : s(a, b) ∉ q.edges := by
    have htrail := hp_cycle.isTrail.edges_nodup
    change (s(a, b) :: q.edges).Nodup at htrail
    exact (List.nodup_cons.mp htrail).1
  have hmem_vert : ∀ k : ℕ, k ≤ n → vert k ∈ p.support := by
    intro k hk
    change vert k ∈ a :: q.support
    rw [List.mem_cons]
    by_cases hk0 : k = 0
    · left; rw [hk0, hvert0]
    · right
      rw [hq_support, List.mem_map]
      refine ⟨k - 1, List.mem_range.mpr (by omega), ?_⟩
      congr 1
      omega
  have hclosed : ∀ v w : V, v ∈ p.support → H.Adj v w → w ∈ p.support := by
    intro v w hv hvw
    have hv_ex : ∃ k : ℕ, k < n ∧ vert k = v := by
      change v ∈ a :: q.support at hv
      rw [List.mem_cons] at hv
      rcases hv with rfl | hvq
      · exact ⟨0, hn_pos, hvert0⟩
      · rw [hq_support, List.mem_map] at hvq
        rcases hvq with ⟨i, hi, rfl⟩
        rw [List.mem_range] at hi
        by_cases hlast : 1 + i = n
        · exact ⟨0, hn_pos, by rw [hlast, hn_eq, hvert0]⟩
        · exact ⟨1 + i, by omega, rfl⟩
    rcases hv_ex with ⟨k, hk, rfl⟩
    by_cases hk0 : k = 0
    · subst hk0
      have hnb1 : H.Adj (vert 0) (vert 1) := hvert_adj 0
      have hnb2 : H.Adj (vert 0) (vert (n - 1)) := by
        have := (hvert_adj (n - 1)).symm
        rwa [show n - 1 + 1 = n by omega, hn_eq, ← hvert0] at this
      have hne12 : vert 1 ≠ vert (n - 1) := hvert_inj 1 (n - 1) (by omega) (by omega)
      rcases adj_eq_or_eq_of_two_regular H hreg hnb1 hnb2 hne12 hvw with rfl | rfl
      · exact hmem_vert 1 (by omega)
      · exact hmem_vert (n - 1) (by omega)
    · have hnb1 : H.Adj (vert k) (vert (k - 1)) := by
        have := (hvert_adj (k - 1)).symm
        rwa [show k - 1 + 1 = k by omega] at this
      have hnb2 : H.Adj (vert k) (vert (k + 1)) := hvert_adj k
      have hne12 : vert (k - 1) ≠ vert (k + 1) := by
        have := (hvert_nonback (k - 1)).symm
        rwa [show k - 1 + 2 = k + 1 by omega] at this
      rcases adj_eq_or_eq_of_two_regular H hreg hnb1 hnb2 hne12 hvw with rfl | rfl
      · exact hmem_vert (k - 1) (by omega)
      · exact hmem_vert (k + 1) (by omega)
  refine ⟨q, hp_cycle, hnot_mem, fun x => ⟨fun hx => ?_, fun hreach => ?_⟩⟩
  · exact (p.takeUntil x hx).reachable
  · rcases hreach with ⟨w⟩
    have hstart : a ∈ p.support := by
      dsimp [p]; simp
    have hwalk_mem : ∀ {y z : V} (r : H.Walk y z), y ∈ p.support → z ∈ p.support := by
      intro y z r hy
      induction r with
      | nil => exact hy
      | cons h _ ih => exact ih (hclosed _ _ hy h)
    exact hwalk_mem w hstart

/-- In a finite 2-regular graph, every vertex `u` lies on a simple cycle spanning its
    connected component. -/
theorem exists_cycle_spanning_component_of_two_regular
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hreg : ∀ v : V, H.degree v = 2) (u : V) :
    ∃ (p : H.Walk u u), p.IsCycle ∧ ∀ x : V, x ∈ p.support ↔ H.Reachable u x := by
  have hne : (H.neighborFinset u).Nonempty := by
    rw [← Finset.card_pos, H.card_neighborFinset_eq_degree, hreg u]
    omega
  rcases hne with ⟨b, hb⟩
  have hub : H.Adj u b := (H.mem_neighborFinset u b).1 hb
  rcases exists_cycle_spanning_component_of_two_regular_edge H hreg hub with ⟨q, hcyc, _, hsupp⟩
  exact ⟨SimpleGraph.Walk.cons hub q, hcyc, hsupp⟩

/-- Every connected 2-regular finite graph on at least 3 vertices has a Hamiltonian cycle
    (`SimpleGraph.Walk.IsCycle` visiting every vertex). -/
theorem exists_hamilton_cycle_of_connected_two_regular
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (_hcard : 3 ≤ Fintype.card V)
    (hconn : H.Connected)
    (hreg : ∀ v : V, H.degree v = 2) :
    ∃ (u : V) (p : H.Walk u u), p.IsCycle ∧ ∀ x : V, x ∈ p.support := by
  obtain ⟨u⟩ := hconn.nonempty
  rcases exists_cycle_spanning_component_of_two_regular H hreg u with ⟨p, hcyc, hsupp⟩
  exact ⟨u, p, hcyc, fun x => (hsupp x).2 (hconn u x)⟩

/-- Two edge-disjoint connected 2-regular spanning subgraphs of `G` directly yield two
    edge-disjoint Hamiltonian cycles on the same vertex set (`HasTwoEdgeDisjointCycles`). -/
theorem exists_two_edge_disjoint_hamilton_cycles_of_disjoint_two_regular
    (G H₁ H₂ : SimpleGraph V) [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (hcard : 3 ≤ Fintype.card V)
    (hH₁G : H₁ ≤ G) (hH₂G : H₂ ≤ G) (hdisj : Disjoint H₁ H₂)
    (hconn₁ : H₁.Connected) (hconn₂ : H₂.Connected)
    (hreg₁ : ∀ v : V, H₁.degree v = 2) (hreg₂ : ∀ v : V, H₂.degree v = 2) :
    ∃ (u v : V) (p : G.Walk u u) (q : G.Walk v v),
      p.IsCycle ∧ q.IsCycle ∧ (∀ x : V, x ∈ p.support ↔ x ∈ q.support) ∧
      ∀ e ∈ p.edges, e ∉ q.edges := by
  rcases exists_hamilton_cycle_of_connected_two_regular H₁ hcard hconn₁ hreg₁ with
    ⟨u, p₁, hp₁, hsupp₁⟩
  rcases exists_hamilton_cycle_of_connected_two_regular H₂ hcard hconn₂ hreg₂ with
    ⟨v, p₂, hp₂, hsupp₂⟩
  refine ⟨u, v, p₁.mapLe hH₁G, p₂.mapLe hH₂G,
    (SimpleGraph.Walk.isCycle_mapLe hH₁G).2 hp₁,
    (SimpleGraph.Walk.isCycle_mapLe hH₂G).2 hp₂, ?_, ?_⟩
  · intro x
    simp only [SimpleGraph.Walk.support_map, SimpleGraph.Hom.coe_ofLE, List.map_id_fun, id_eq]
    exact ⟨fun _ => hsupp₂ x, fun _ => hsupp₁ x⟩
  · intro e hep heq
    rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at hep heq
    have he₁ : e ∈ H₁.edgeSet := p₁.edges_subset_edgeSet hep
    have he₂ : e ∈ H₂.edgeSet := p₂.edges_subset_edgeSet heq
    rcases e with ⟨x, y⟩
    have hinf : (H₁ ⊓ H₂).Adj x y := ⟨he₁, he₂⟩
    rw [hdisj.eq_bot] at hinf
    exact hinf

omit [Fintype V] in
/-- Subset lifting for `HasTwoEdgeDisjointCycles`: two edge-disjoint connected 2-regular
    spanning subgraphs of `G.induce S` (`3 ≤ S.card`) yield two edge-disjoint cycles in `G`
    on the common vertex set `S`. -/
theorem exists_two_edge_disjoint_cycles_on_subset_of_disjoint_two_regular
    (G : SimpleGraph V) (S : Finset V) (hS : 3 ≤ S.card)
    (H₁ H₂ : SimpleGraph (S : Set V)) [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (hH₁ : H₁ ≤ G.induce (S : Set V)) (hH₂ : H₂ ≤ G.induce (S : Set V))
    (hdisj : Disjoint H₁ H₂)
    (hconn₁ : H₁.Connected) (hconn₂ : H₂.Connected)
    (hreg₁ : ∀ v : (S : Set V), H₁.degree v = 2)
    (hreg₂ : ∀ v : (S : Set V), H₂.degree v = 2) :
    ∃ (u v : V) (p : G.Walk u u) (q : G.Walk v v),
      p.IsCycle ∧ q.IsCycle ∧ (∀ x : V, x ∈ p.support ↔ x ∈ q.support) ∧
      ∀ e ∈ p.edges, e ∉ q.edges := by
  have hcardS : 3 ≤ Fintype.card (S : Set V) := by simpa using hS
  rcases exists_two_edge_disjoint_hamilton_cycles_of_disjoint_two_regular
    (G.induce (S : Set V)) H₁ H₂ hcardS hH₁ hH₂ hdisj hconn₁ hconn₂ hreg₁ hreg₂ with
    ⟨u, v, p, q, hp, hq, hsupp, hedge⟩
  let φ : G.induce (S : Set V) ↪g G := SimpleGraph.Embedding.induce (S : Set V)
  have hφ_inj : Function.Injective φ.toHom := Subtype.val_injective
  refine ⟨φ.toHom u, φ.toHom v, p.map φ.toHom, q.map φ.toHom,
    (SimpleGraph.Walk.isCycle_map_iff_of_injective hφ_inj).2 hp,
    (SimpleGraph.Walk.isCycle_map_iff_of_injective hφ_inj).2 hq, ?_, ?_⟩
  · intro x
    simp only [SimpleGraph.Walk.support_map, List.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, (hsupp a).1 ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, (hsupp a).2 ha, rfl⟩
  · intro e hep heq
    rw [SimpleGraph.Walk.edges_map, List.mem_map] at hep heq
    rcases hep with ⟨e₁, he₁, rfl⟩
    rcases heq with ⟨e₂, he₂, hEq⟩
    have he12 : e₂ = e₁ := Sym2.map.injective hφ_inj hEq
    subst he12
    exact hedge e₂ he₁ he₂

end TwoRegularHamilton

/-! ### Section 2: Lemma 7.2 — Even-Cycle Alternating Switches Merge Components -/

section AlternatingSwitches

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- General matching-switch degree preservation: if `M₁ ≤ H`, `M₂ ≤ G`, `Disjoint H M₂`,
    and `M₁` and `M₂` have the same degree at every vertex, then `H ∆ (M₁ ⊔ M₂) ≤ G`
    and every vertex keeps the exact same degree. -/
theorem symmDiff_matching_switch_degree
    (G H M₁ M₂ : SimpleGraph V)
    [DecidableRel H.Adj] [DecidableRel M₁.Adj] [DecidableRel M₂.Adj]
    [DecidableRel (symmDiff H (M₁ ⊔ M₂)).Adj]
    (hHG : H ≤ G) (hM₁H : M₁ ≤ H) (hM₂G : M₂ ≤ G) (hdisj : Disjoint H M₂)
    (hdeg : ∀ v : V, M₁.degree v = M₂.degree v) :
    symmDiff H (M₁ ⊔ M₂) ≤ G ∧
    ∀ v : V, (symmDiff H (M₁ ⊔ M₂)).degree v = H.degree v := by
  have hle : symmDiff H (M₁ ⊔ M₂) ≤ G := by
    refine le_trans symmDiff_le_sup (sup_le hHG (sup_le (le_trans hM₁H hHG) hM₂G))
  refine ⟨hle, fun v => ?_⟩
  have hsub : M₁.neighborFinset v ⊆ H.neighborFinset v := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    exact hM₁H hw
  have hdisj_nb : Disjoint (H.neighborFinset v) (M₂.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro w hwH hwM₂
    rw [SimpleGraph.mem_neighborFinset] at hwH hwM₂
    have hinf : (H ⊓ M₂).Adj v w := ⟨hwH, hwM₂⟩
    rw [hdisj.eq_bot] at hinf
    exact hinf
  have hnb_eq :
      (symmDiff H (M₁ ⊔ M₂)).neighborFinset v =
        (H.neighborFinset v \ M₁.neighborFinset v) ∪ M₂.neighborFinset v := by
    ext w
    simp only [Finset.mem_union, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
    simp only [symmDiff_def, SimpleGraph.sup_adj, SimpleGraph.sdiff_adj]
    constructor
    · rintro (⟨hH, hnot⟩ | ⟨hM₁ | hM₂, hnotH⟩)
      · left; exact ⟨hH, fun h1 => hnot (Or.inl h1)⟩
      · exact (hnotH (hM₁H hM₁)).elim
      · right; exact hM₂
    · rintro (⟨hH, hnot1⟩ | hM₂)
      · left
        refine ⟨hH, ?_⟩
        rintro (h1 | h2)
        · exact hnot1 h1
        · exact Finset.disjoint_left.mp hdisj_nb
            ((H.mem_neighborFinset v w).2 hH) ((M₂.mem_neighborFinset v w).2 h2)
      · right
        refine ⟨Or.inr hM₂, fun hH => ?_⟩
        exact Finset.disjoint_left.mp hdisj_nb
          ((H.mem_neighborFinset v w).2 hH) ((M₂.mem_neighborFinset v w).2 hM₂)
  have hdisj_sdiff : Disjoint (H.neighborFinset v \ M₁.neighborFinset v) (M₂.neighborFinset v) :=
    Disjoint.mono_left Finset.sdiff_subset hdisj_nb
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb_eq,
      Finset.card_union_of_disjoint hdisj_sdiff, Finset.card_sdiff_of_subset hsub,
      SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree, hdeg v]
  have hM₁_le : M₁.degree v ≤ H.degree v := by
    simpa [SimpleGraph.card_neighborFinset_eq_degree] using Finset.card_le_card hsub
  rw [← hdeg v]
  exact Nat.sub_add_cancel hM₁_le

/-- Even-indexed matching of an even cycle `c : Fin (2 * m) → V`. -/
def evenCycleEvenMatching {m : ℕ} (c : Fin (2 * m) → V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ i : Fin m,
    (u = c ⟨2 * i.1, by omega⟩ ∧ v = c ⟨2 * i.1 + 1, by omega⟩) ∨
    (u = c ⟨2 * i.1 + 1, by omega⟩ ∧ v = c ⟨2 * i.1, by omega⟩)
  symm := ⟨by
    rintro u v ⟨hne, i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨hne.symm, i, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨hne.symm, i, Or.inl ⟨rfl, rfl⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Odd-indexed matching of an even cycle `c : Fin (2 * m) → V`. -/
def evenCycleOddMatching {m : ℕ} (hm : 1 ≤ m) (c : Fin (2 * m) → V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ i : Fin m,
    (u = c ⟨2 * i.1 + 1, by omega⟩ ∧ v = c ⟨(2 * i.1 + 2) % (2 * m), Nat.mod_lt _ (by omega)⟩) ∨
    (u = c ⟨(2 * i.1 + 2) % (2 * m), Nat.mod_lt _ (by omega)⟩ ∧ v = c ⟨2 * i.1 + 1, by omega⟩)
  symm := ⟨by
    rintro u v ⟨hne, i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨hne.symm, i, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨hne.symm, i, Or.inl ⟨rfl, rfl⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The even cycle graph `C` associated to `c : Fin (2 * m) → V`. -/
abbrev evenCycleGraph {m : ℕ} (hm : 1 ≤ m) (c : Fin (2 * m) → V) : SimpleGraph V :=
  evenCycleEvenMatching c ⊔ evenCycleOddMatching hm c

instance instDecidableRelEvenCycleEvenMatching {m : ℕ} (c : Fin (2 * m) → V) :
    DecidableRel (evenCycleEvenMatching c).Adj := by
  intro u v
  unfold evenCycleEvenMatching
  dsimp
  infer_instance

instance instDecidableRelEvenCycleOddMatching {m : ℕ} (hm : 1 ≤ m) (c : Fin (2 * m) → V) :
    DecidableRel (evenCycleOddMatching hm c).Adj := by
  intro u v
  unfold evenCycleOddMatching
  dsimp
  infer_instance

lemma evenCycleEvenMatching_degree {m : ℕ} (c : Fin (2 * m) → V)
    (hc : Function.Injective c) (v : V) :
    (evenCycleEvenMatching c).degree v = if v ∈ Set.range c then 1 else 0 := by
  by_cases hv : v ∈ Set.range c
  · simp only [hv, ↓reduceIte]
    rcases hv with ⟨k, rfl⟩
    have hcard : ((evenCycleEvenMatching c).neighborFinset (c k)).card = 1 := by
      by_cases hpar : k.1 % 2 = 0
      · have hsing : (evenCycleEvenMatching c).neighborFinset (c k) =
            {c ⟨k.1 + 1, by omega⟩} := by
          ext w
          rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          dsimp [evenCycleEvenMatching]
          constructor
          · rintro ⟨_, i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
            · have hk := congrArg Fin.val (hc h1)
              dsimp at hk
              rw [h2]; congr 1; apply Fin.ext; dsimp; rw [hk]
            · have hk := congrArg Fin.val (hc h1)
              dsimp at hk
              omega
          · rintro rfl
            refine ⟨fun hEq => ?_, ⟨k.1 / 2, by omega⟩, Or.inl ⟨?_, ?_⟩⟩
            · have hk := congrArg Fin.val (hc hEq); dsimp at hk; omega
            · congr 1; apply Fin.ext; dsimp; omega
            · congr 1; apply Fin.ext; dsimp; omega
        rw [hsing, Finset.card_singleton]
      · have hsing : (evenCycleEvenMatching c).neighborFinset (c k) =
            {c ⟨k.1 - 1, by omega⟩} := by
          ext w
          rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          dsimp [evenCycleEvenMatching]
          constructor
          · rintro ⟨_, i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
            · have hk := congrArg Fin.val (hc h1)
              dsimp at hk
              omega
            · have hk := congrArg Fin.val (hc h1)
              dsimp at hk
              rw [h2]; congr 1; apply Fin.ext; dsimp; omega
          · rintro rfl
            refine ⟨fun hEq => ?_, ⟨k.1 / 2, by omega⟩, Or.inr ⟨?_, ?_⟩⟩
            · have hk := congrArg Fin.val (hc hEq); dsimp at hk; omega
            · congr 1; apply Fin.ext; dsimp; omega
            · congr 1; apply Fin.ext; dsimp; omega
        rw [hsing, Finset.card_singleton]
    rwa [SimpleGraph.card_neighborFinset_eq_degree] at hcard
  · simp only [hv, ↓reduceIte]
    have hemp : (evenCycleEvenMatching c).neighborFinset v = ∅ := by
      ext w
      rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.notMem_empty, iff_false]
      dsimp [evenCycleEvenMatching]
      rintro ⟨_, i, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
      · exact hv ⟨⟨2 * i.1, by omega⟩, rfl⟩
      · exact hv ⟨⟨2 * i.1 + 1, by omega⟩, rfl⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hemp, Finset.card_empty]

lemma evenCycleOddMatching_degree {m : ℕ} (hm : 2 ≤ m) (c : Fin (2 * m) → V)
    (hc : Function.Injective c) (v : V) :
    (evenCycleOddMatching (by omega) c).degree v = if v ∈ Set.range c then 1 else 0 := by
  have hm1 : 1 ≤ m := by omega
  by_cases hv : v ∈ Set.range c
  · simp only [hv, ↓reduceIte]
    rcases hv with ⟨k, rfl⟩
    have hcard : ((evenCycleOddMatching hm1 c).neighborFinset (c k)).card = 1 := by
      by_cases hpar : k.1 % 2 = 1
      · have hsing : (evenCycleOddMatching hm1 c).neighborFinset (c k) =
            {c ⟨(k.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩} := by
          ext w
          rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          dsimp [evenCycleOddMatching]
          constructor
          · rintro ⟨_, i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
            · have hk := congrArg Fin.val (hc h1)
              dsimp at hk
              rw [h2]; congr 1; apply Fin.ext; dsimp; rw [hk]
            · have hk := congrArg Fin.val (hc h1)
              dsimp at hk
              have hmod : (2 * i.1 + 2) % (2 * m) % 2 = 0 := by
                have hdvd : 2 ∣ 2 * m := ⟨m, rfl⟩
                rw [Nat.mod_mod_of_dvd _ hdvd]
                omega
              omega
          · rintro rfl
            refine ⟨fun hEq => ?_, ⟨k.1 / 2, by omega⟩, Or.inl ⟨?_, ?_⟩⟩
            · have hk := congrArg Fin.val (hc hEq)
              dsimp at hk
              have hmod : (k.1 + 1) % (2 * m) % 2 = 0 := by
                have hdvd : 2 ∣ 2 * m := ⟨m, rfl⟩
                rw [Nat.mod_mod_of_dvd _ hdvd]
                omega
              omega
            · congr 1; apply Fin.ext; dsimp; omega
            · congr 1; apply Fin.ext; dsimp
              have : 2 * (k.1 / 2) + 2 = k.1 + 1 := by omega
              rw [this]
        rw [hsing, Finset.card_singleton]
      · have hsing : (evenCycleOddMatching hm1 c).neighborFinset (c k) =
            {c ⟨(k.1 + 2 * m - 1) % (2 * m), Nat.mod_lt _ (by omega)⟩} := by
          ext w
          rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          dsimp [evenCycleOddMatching]
          constructor
          · rintro ⟨_, i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
            · have hk := congrArg Fin.val (hc h1)
              dsimp at hk
              omega
            · have hk := congrArg Fin.val (hc h1)
              dsimp at hk
              rw [h2]; congr 1; apply Fin.ext; dsimp
              by_cases hi : i.1 + 1 = m
              · have hzero : (2 * i.1 + 2) % (2 * m) = 0 := by
                  rw [show 2 * i.1 + 2 = 2 * m by omega, Nat.mod_self]
                have hk0 : k.1 = 0 := by omega
                rw [hk0]
                have hlt : 2 * m - 1 < 2 * m := by omega
                rw [Nat.zero_add, Nat.mod_eq_of_lt hlt]
                omega
              · have hlt : 2 * i.1 + 2 < 2 * m := by omega
                have hk_eq : k.1 = 2 * i.1 + 2 := by
                  rw [Nat.mod_eq_of_lt hlt] at hk; exact hk
                rw [hk_eq]
                have hmod : (2 * i.1 + 2 + 2 * m - 1) % (2 * m) = 2 * i.1 + 1 := by
                  rw [show 2 * i.1 + 2 + 2 * m - 1 = (2 * i.1 + 1) + 2 * m by omega,
                      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                exact hmod.symm
          · rintro rfl
            by_cases hk0 : k.1 = 0
            · refine ⟨fun hEq => ?_, ⟨m - 1, by omega⟩, Or.inr ⟨?_, ?_⟩⟩
              · have hk := congrArg Fin.val (hc hEq)
                dsimp at hk
                rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hk
                omega
              · congr 1; apply Fin.ext; dsimp
                rw [hk0, show 2 * (m - 1) + 2 = 2 * m by omega, Nat.mod_self]
              · congr 1; apply Fin.ext; dsimp
                rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
                omega
            · refine ⟨fun hEq => ?_, ⟨k.1 / 2 - 1, by omega⟩, Or.inr ⟨?_, ?_⟩⟩
              · have hk := congrArg Fin.val (hc hEq)
                dsimp at hk
                have hval : (k.1 + 2 * m - 1) % (2 * m) = k.1 - 1 := by
                  rw [show k.1 + 2 * m - 1 = (k.1 - 1) + 2 * m by omega,
                      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                omega
              · congr 1; apply Fin.ext; dsimp
                rw [show 2 * (k.1 / 2 - 1) + 2 = k.1 by omega, Nat.mod_eq_of_lt k.2]
              · congr 1; apply Fin.ext; dsimp
                have hval : (k.1 + 2 * m - 1) % (2 * m) = k.1 - 1 := by
                  rw [show k.1 + 2 * m - 1 = (k.1 - 1) + 2 * m by omega,
                      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [hval]
                omega
        rw [hsing, Finset.card_singleton]
    rwa [SimpleGraph.card_neighborFinset_eq_degree] at hcard
  · simp only [hv, ↓reduceIte]
    have hemp : (evenCycleOddMatching hm1 c).neighborFinset v = ∅ := by
      ext w
      rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.notMem_empty, iff_false]
      dsimp [evenCycleOddMatching]
      rintro ⟨_, i, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
      · exact hv ⟨⟨2 * i.1 + 1, by omega⟩, rfl⟩
      · exact hv ⟨⟨(2 * i.1 + 2) % (2 * m), Nat.mod_lt _ (by omega)⟩, rfl⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hemp, Finset.card_empty]

/-- Toggling a 2-regular spanning subgraph `H ≤ G` along an alternating even cycle `c`
    of length `2m ≥ 4` (even edges in `H`, odd edges in `G \ H`) produces a 2-regular
    spanning subgraph `H ∆ C ≤ G`. -/
theorem alternating_even_cycle_switch
    (G H : SimpleGraph V) [DecidableRel H.Adj]
    {m : ℕ} (hm : 2 ≤ m) (c : Fin (2 * m) → V)
    [DecidableRel (symmDiff H (evenCycleGraph (by omega) c)).Adj]
    (hHG : H ≤ G) (hreg : ∀ v : V, H.degree v = 2)
    (hc : Function.Injective c)
    (heven : ∀ i : Fin m, H.Adj (c ⟨2 * i.1, by omega⟩) (c ⟨2 * i.1 + 1, by omega⟩))
    (hoddG : ∀ i : Fin m,
      G.Adj (c ⟨2 * i.1 + 1, by omega⟩) (c ⟨(2 * i.1 + 2) % (2 * m), Nat.mod_lt _ (by omega)⟩))
    (hoddH : ∀ i : Fin m,
      ¬ H.Adj (c ⟨2 * i.1 + 1, by omega⟩) (c ⟨(2 * i.1 + 2) % (2 * m), Nat.mod_lt _ (by omega)⟩)) :
    symmDiff H (evenCycleGraph (by omega) c) ≤ G ∧
    ∀ v : V, (symmDiff H (evenCycleGraph (by omega) c)).degree v = 2 := by
  have hm1 : 1 ≤ m := by omega
  have hM₁H : evenCycleEvenMatching c ≤ H := by
    rintro u v ⟨_, i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact heven i
    · exact (heven i).symm
  have hM₂G : evenCycleOddMatching hm1 c ≤ G := by
    rintro u v ⟨_, i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hoddG i
    · exact (hoddG i).symm
  have hdisj : Disjoint H (evenCycleOddMatching hm1 c) := by
    rw [disjoint_iff]
    ext u v
    simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and]
    rintro hH ⟨_, i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hoddH i hH
    · exact hoddH i hH.symm
  have hdeg : ∀ v : V, (evenCycleEvenMatching c).degree v = (evenCycleOddMatching hm1 c).degree v := by
    intro v
    rw [evenCycleEvenMatching_degree c hc v, evenCycleOddMatching_degree hm c hc v]
  have hmain := symmDiff_matching_switch_degree G H (evenCycleEvenMatching c)
    (evenCycleOddMatching hm1 c) hHG hM₁H hM₂G hdisj hdeg
  exact ⟨hmain.1, fun v => (hmain.2 v).trans (hreg v)⟩

/-- Explicit 4-cycle switch `(H \ {ab, cd}) ∪ {bc, da}` with computable decidability. -/
def switch4 (H : SimpleGraph V) (a b c d : V) : SimpleGraph V where
  Adj x y :=
    (H.Adj x y ∧ s(x, y) ≠ s(a, b) ∧ s(x, y) ≠ s(c, d)) ∨
    (x ≠ y ∧ (s(x, y) = s(b, c) ∨ s(x, y) = s(d, a)))
  symm := ⟨by
    intro x y h
    rcases h with ⟨hH, h1, h2⟩ | ⟨hne, h1 | h2⟩
    · left
      refine ⟨hH.symm, fun h => h1 (by rwa [Sym2.eq_swap] at h),
        fun h => h2 (by rwa [Sym2.eq_swap] at h)⟩
    · right; exact ⟨hne.symm, Or.inl (by rwa [Sym2.eq_swap])⟩
    · right; exact ⟨hne.symm, Or.inr (by rwa [Sym2.eq_swap])⟩⟩
  loopless := ⟨by
    intro x h
    rcases h with ⟨hH, _, _⟩ | ⟨hne, _⟩
    · exact H.loopless.irrefl x hH
    · exact hne rfl⟩

instance instDecidableRelSwitch4 (H : SimpleGraph V) [DecidableRel H.Adj] (a b c d : V) :
    DecidableRel (switch4 H a b c d).Adj := by
  intro x y
  unfold switch4
  dsimp
  infer_instance

/-- Two-edge graph on `{s(u₁, v₁), s(u₂, v₂)}`. -/
def twoEdgeGraph (u₁ v₁ u₂ v₂ : V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ (s(x, y) = s(u₁, v₁) ∨ s(x, y) = s(u₂, v₂))
  symm := ⟨by
    rintro x y ⟨hne, h1 | h2⟩
    · exact ⟨hne.symm, Or.inl (by simpa [Sym2.eq_swap] using h1)⟩
    · exact ⟨hne.symm, Or.inr (by simpa [Sym2.eq_swap] using h2)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelTwoEdgeGraph (u₁ v₁ u₂ v₂ : V) :
    DecidableRel (twoEdgeGraph u₁ v₁ u₂ v₂).Adj := by
  intro x y
  unfold twoEdgeGraph
  dsimp
  infer_instance

lemma twoEdgeGraph_degree_of_pairwise_ne {u₁ v₁ u₂ v₂ : V}
    (h12 : u₁ ≠ v₁) (h13 : u₁ ≠ u₂) (h14 : u₁ ≠ v₂)
    (h23 : v₁ ≠ u₂) (h24 : v₁ ≠ v₂) (h34 : u₂ ≠ v₂) (x : V) :
    (twoEdgeGraph u₁ v₁ u₂ v₂).degree x =
      if x = u₁ ∨ x = v₁ ∨ x = u₂ ∨ x = v₂ then 1 else 0 := by
  have hmem_iff : ∀ z y : V, y ∈ (twoEdgeGraph u₁ v₁ u₂ v₂).neighborFinset z ↔
      z ≠ y ∧ (s(z, y) = s(u₁, v₁) ∨ s(z, y) = s(u₂, v₂)) := by
    intro z y
    rw [SimpleGraph.mem_neighborFinset]
    rfl
  by_cases hx1 : x = u₁
  · rw [hx1]
    have hsing : (twoEdgeGraph u₁ v₁ u₂ v₂).neighborFinset u₁ = {v₁} := by
      ext y
      rw [hmem_iff, Finset.mem_singleton, Sym2.eq_iff, Sym2.eq_iff]
      grind
    simp only [true_or, ↓reduceIte, ← SimpleGraph.card_neighborFinset_eq_degree, hsing,
      Finset.card_singleton]
  · by_cases hx2 : x = v₁
    · rw [hx2]
      have hsing : (twoEdgeGraph u₁ v₁ u₂ v₂).neighborFinset v₁ = {u₁} := by
        ext y
        rw [hmem_iff, Finset.mem_singleton, Sym2.eq_iff, Sym2.eq_iff]
        grind
      simp only [true_or, or_true, ↓reduceIte, ← SimpleGraph.card_neighborFinset_eq_degree, hsing,
        Finset.card_singleton]
    · by_cases hx3 : x = u₂
      · rw [hx3]
        have hsing : (twoEdgeGraph u₁ v₁ u₂ v₂).neighborFinset u₂ = {v₂} := by
          ext y
          rw [hmem_iff, Finset.mem_singleton, Sym2.eq_iff, Sym2.eq_iff]
          grind
        simp only [true_or, or_true, ↓reduceIte, ← SimpleGraph.card_neighborFinset_eq_degree, hsing,
          Finset.card_singleton]
      · by_cases hx4 : x = v₂
        · rw [hx4]
          have hsing : (twoEdgeGraph u₁ v₁ u₂ v₂).neighborFinset v₂ = {u₂} := by
            ext y
            rw [hmem_iff, Finset.mem_singleton, Sym2.eq_iff, Sym2.eq_iff]
            grind
          simp only [or_true, ↓reduceIte, ← SimpleGraph.card_neighborFinset_eq_degree, hsing,
            Finset.card_singleton]
        · have hemp : (twoEdgeGraph u₁ v₁ u₂ v₂).neighborFinset x = ∅ := by
            ext y
            rw [hmem_iff, Sym2.eq_iff, Sym2.eq_iff]
            simp only [Finset.notMem_empty, iff_false]
            grind
          simp only [hx1, hx2, hx3, hx4, or_self, ↓reduceIte,
            ← SimpleGraph.card_neighborFinset_eq_degree, hemp, Finset.card_empty]

omit [Fintype V] [DecidableEq V] in
lemma switch4_eq_symmDiff (H : SimpleGraph V) {a b c d : V}
    (hab : H.Adj a b) (hcd : H.Adj c d) (hsep : ¬ H.Reachable a c) :
    switch4 H a b c d = symmDiff H (twoEdgeGraph a b c d ⊔ twoEdgeGraph b c d a) := by
  have hac : a ≠ c := fun h => hsep (h ▸ SimpleGraph.Reachable.refl a)
  have had : a ≠ d := fun h => hsep (h ▸ hcd.symm.reachable)
  have hbc_ne : b ≠ c := fun h => hsep (h ▸ hab.reachable)
  have hbd : b ≠ d := fun h => hsep (hab.reachable.trans (h ▸ hcd.symm.reachable))
  have hnot_bc : ¬ H.Adj b c := fun h => hsep (hab.reachable.trans h.reachable)
  have hnot_da : ¬ H.Adj d a := fun h => hsep (h.symm.reachable.trans hcd.symm.reachable)
  ext x y
  simp only [switch4, symmDiff_def, SimpleGraph.sup_adj, SimpleGraph.sdiff_adj, twoEdgeGraph]
  constructor
  · rintro (⟨hH, h1, h2⟩ | ⟨hne, h1 | h2⟩)
    · left
      refine ⟨hH, ?_⟩
      rintro (⟨_, h3 | h4⟩ | ⟨_, h3 | h4⟩)
      · exact h1 h3
      · exact h2 h4
      · rw [Sym2.eq_iff] at h3
        rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnot_bc hH
        · exact hnot_bc hH.symm
      · rw [Sym2.eq_iff] at h4
        rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnot_da hH
        · exact hnot_da hH.symm
    · right
      refine ⟨Or.inr ⟨hne, Or.inl h1⟩, fun hH => ?_⟩
      rw [Sym2.eq_iff] at h1
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnot_bc hH
      · exact hnot_bc hH.symm
    · right
      refine ⟨Or.inr ⟨hne, Or.inr h2⟩, fun hH => ?_⟩
      rw [Sym2.eq_iff] at h2
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnot_da hH
      · exact hnot_da hH.symm
  · rintro (⟨hH, hnot⟩ | ⟨⟨_, h1 | h2⟩ | ⟨hne, h1 | h2⟩, hnotH⟩)
    · left
      refine ⟨hH, fun h1 => hnot (Or.inl ⟨hH.ne, Or.inl h1⟩),
        fun h2 => hnot (Or.inl ⟨hH.ne, Or.inr h2⟩)⟩
    · rw [Sym2.eq_iff] at h1
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hnotH hab).elim
      · exact (hnotH hab.symm).elim
    · rw [Sym2.eq_iff] at h2
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hnotH hcd).elim
      · exact (hnotH hcd.symm).elim
    · right; exact ⟨hne, Or.inl h1⟩
    · right; exact ⟨hne, Or.inr h2⟩

/-- Transfer a walk in `H` avoiding `s(a, b)` and `s(c, d)` into `switch4 H a b c d`. -/
def walkToSwitch4 {H : SimpleGraph V} {a b c d : V} :
    ∀ {x y : V} (w : H.Walk x y),
      s(a, b) ∉ w.edges → s(c, d) ∉ w.edges → (switch4 H a b c d).Walk x y
  | _, _, SimpleGraph.Walk.nil, _, _ => SimpleGraph.Walk.nil
  | _, _, SimpleGraph.Walk.cons h w, h1, h2 => by
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at h1 h2
      exact SimpleGraph.Walk.cons
        (Or.inl ⟨h, Ne.symm h1.1, Ne.symm h2.1⟩)
        (walkToSwitch4 w h1.2 h2.2)

/-- A surjective non-injective map between finite types strictly decreases `Nat.card`. -/
lemma nat_card_lt_of_surjective_not_injective {α β : Type*} [Finite α] [Finite β]
    (f : α → β) (hsurj : Function.Surjective f) {x₁ x₂ : α} (hne : x₁ ≠ x₂) (heq : f x₁ = f x₂) :
    Nat.card β < Nat.card α := by
  let : Fintype α := Fintype.ofFinite α
  let : Fintype β := Fintype.ofFinite β
  let : DecidableEq α := Classical.decEq α
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  let g : {x : α // x ≠ x₂} → β := fun x => f x.1
  have hg_surj : Function.Surjective g := by
    intro y
    rcases hsurj y with ⟨x, rfl⟩
    by_cases hx : x = x₂
    · exact ⟨⟨x₁, hne⟩, by dsimp [g]; rw [hx, heq]⟩
    · exact ⟨⟨x, hx⟩, rfl⟩
  have hle : Fintype.card β ≤ Fintype.card {x : α // x ≠ x₂} :=
    Fintype.card_le_of_surjective g hg_surj
  have hsub : Fintype.card {x : α // x ≠ x₂} = Fintype.card α - 1 := by
    simp [Fintype.card_subtype_compl]
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨x₁⟩
  omega

/-- Lemma 7.2 (4-cycle component-merging switch):
    Given a 2-regular spanning subgraph `H ≤ G`, edges `ab, cd ∈ H` in distinct connected
    components of `H`, and crossing edges `bc, da ∈ G`, toggling
    `H' = switch4 H a b c d = (H \ {ab, cd}) ∪ {bc, da}` produces a 2-regular spanning
    subgraph of `G` with strictly fewer connected components. -/
theorem two_regular_switch_merges_components
    (G H : SimpleGraph V) [DecidableRel H.Adj]
    (hHG : H ≤ G) (hreg : ∀ v : V, H.degree v = 2)
    {a b c d : V} (hab : H.Adj a b) (hcd : H.Adj c d)
    (hsep : ¬ H.Reachable a c) (hbc : G.Adj b c) (hda : G.Adj d a) :
    switch4 H a b c d ≤ G ∧
    (∀ v : V, (switch4 H a b c d).degree v = 2) ∧
    Nat.card (switch4 H a b c d).ConnectedComponent < Nat.card H.ConnectedComponent := by
  have hab_ne : a ≠ b := hab.ne
  have hcd_ne : c ≠ d := hcd.ne
  have hac_ne : a ≠ c := fun h => hsep (h ▸ SimpleGraph.Reachable.refl a)
  have had_ne : a ≠ d := fun h => hsep (h ▸ hcd.symm.reachable)
  have hbc_ne : b ≠ c := fun h => hsep (h ▸ hab.reachable)
  have hbd_ne : b ≠ d := fun h => hsep (hab.reachable.trans (h ▸ hcd.symm.reachable))
  have hnot_bc : ¬ H.Adj b c := fun h => hsep (hab.reachable.trans h.reachable)
  have hnot_da : ¬ H.Adj d a := fun h => hsep (h.symm.reachable.trans hcd.symm.reachable)
  -- Part 1: Subgraph and 2-regularity via `symmDiff_matching_switch_degree`.
  let M₁ := twoEdgeGraph a b c d
  let M₂ := twoEdgeGraph b c d a
  have hswitch_eq : switch4 H a b c d = symmDiff H (M₁ ⊔ M₂) :=
    switch4_eq_symmDiff H hab hcd hsep
  have hM₁H : M₁ ≤ H := by
    rintro x y ⟨_, h1 | h2⟩
    · rw [Sym2.eq_iff] at h1
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab
      · exact hab.symm
    · rw [Sym2.eq_iff] at h2
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcd
      · exact hcd.symm
  have hM₂G : M₂ ≤ G := by
    rintro x y ⟨_, h1 | h2⟩
    · rw [Sym2.eq_iff] at h1
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hbc
      · exact hbc.symm
    · rw [Sym2.eq_iff] at h2
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hda
      · exact hda.symm
  have hdisj : Disjoint H M₂ := by
    rw [disjoint_iff]
    ext x y
    simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and, M₂, twoEdgeGraph]
    rintro hH _ (h1 | h2)
    · rw [Sym2.eq_iff] at h1
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnot_bc hH
      · exact hnot_bc hH.symm
    · rw [Sym2.eq_iff] at h2
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnot_da hH
      · exact hnot_da hH.symm
  have hdeg_eq : ∀ v : V, M₁.degree v = M₂.degree v := by
    intro v
    dsimp [M₁, M₂]
    rw [twoEdgeGraph_degree_of_pairwise_ne hab_ne hac_ne had_ne hbc_ne hbd_ne hcd_ne v,
        twoEdgeGraph_degree_of_pairwise_ne hbc_ne hbd_ne hab_ne.symm hcd_ne hac_ne.symm had_ne.symm v]
    have hiff : (v = a ∨ v = b ∨ v = c ∨ v = d) ↔ (v = b ∨ v = c ∨ v = d ∨ v = a) := by tauto
    simp only [hiff]
  have hle_deg : switch4 H a b c d ≤ G ∧ ∀ v : V, (switch4 H a b c d).degree v = 2 := by
    let : DecidableRel (symmDiff H (M₁ ⊔ M₂)).Adj := Classical.decRel _
    have hmain := symmDiff_matching_switch_degree G H M₁ M₂ hHG hM₁H hM₂G hdisj hdeg_eq
    refine ⟨hswitch_eq ▸ hmain.1, fun v => ?_⟩
    have hdeg_v := (hmain.2 v).trans (hreg v)
    rw [← SimpleGraph.card_neighborSet_eq_degree] at hdeg_v ⊢
    rw [← hdeg_v]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun w => by rw [hswitch_eq])
  -- Part 2: Strictly fewer connected components.
  -- Deleting `ab` from the cycle component of `a` leaves `a` and `b` connected via `q₁`.
  rcases exists_cycle_spanning_component_of_two_regular_edge H hreg hab with
    ⟨q₁, _, hnot_ab_q₁, hsupp₁⟩
  have hnot_cd_q₁ : s(c, d) ∉ q₁.edges := by
    intro hmem
    have hc_supp : c ∈ q₁.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges q₁ hmem
    have hc_p : c ∈ (SimpleGraph.Walk.cons hab q₁).support :=
      List.mem_cons_of_mem a hc_supp
    exact hsep ((hsupp₁ c).1 hc_p)
  have hreach_ab : (switch4 H a b c d).Reachable a b :=
    (walkToSwitch4 q₁ hnot_ab_q₁ hnot_cd_q₁).reverse.reachable
  -- Symmetrically, deleting `cd` from the cycle component of `c` leaves `c` and `d` connected.
  rcases exists_cycle_spanning_component_of_two_regular_edge H hreg hcd with
    ⟨q₂, _, hnot_cd_q₂, hsupp₂⟩
  have hnot_ab_q₂ : s(a, b) ∉ q₂.edges := by
    intro hmem
    have ha_supp : a ∈ q₂.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges q₂ hmem
    have ha_p : a ∈ (SimpleGraph.Walk.cons hcd q₂).support :=
      List.mem_cons_of_mem c ha_supp
    exact hsep ((hsupp₂ a).1 ha_p).symm
  have hreach_cd : (switch4 H a b c d).Reachable c d :=
    (walkToSwitch4 q₂ hnot_ab_q₂ hnot_cd_q₂).reverse.reachable
  -- Hence every `H`-edge connects vertices that remain reachable in `switch4 H a b c d`.
  have hadj_reach : ∀ x y : V, H.Adj x y → (switch4 H a b c d).Reachable x y := by
    intro x y hxy
    by_cases h1 : s(x, y) = s(a, b)
    · rw [Sym2.eq_iff] at h1
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hreach_ab
      · exact hreach_ab.symm
    · by_cases h2 : s(x, y) = s(c, d)
      · rw [Sym2.eq_iff] at h2
        rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hreach_cd
        · exact hreach_cd.symm
      · exact SimpleGraph.Adj.reachable (Or.inl ⟨hxy, h1, h2⟩)
  have hreach_mono : ∀ x y : V, H.Reachable x y → (switch4 H a b c d).Reachable x y := by
    intro x y hxy
    rcases hxy with ⟨w⟩
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons h _ ih => exact (hadj_reach _ _ h).trans ih
  -- Quotient map on connected components is surjective and identifies `a` and `c`.
  let f : H.ConnectedComponent → (switch4 H a b c d).ConnectedComponent :=
    Quot.lift (fun v => (switch4 H a b c d).connectedComponentMk v) (by
      intro x y hxy
      exact SimpleGraph.ConnectedComponent.eq.mpr (hreach_mono x y hxy))
  have hf_surj : Function.Surjective f := by
    intro C
    rcases C.exists_rep with ⟨v, rfl⟩
    exact ⟨H.connectedComponentMk v, rfl⟩
  have hcomp_ne : H.connectedComponentMk a ≠ H.connectedComponentMk c := by
    intro heq
    exact hsep (SimpleGraph.ConnectedComponent.eq.mp heq)
  have hadj_bc' : (switch4 H a b c d).Adj b c := Or.inr ⟨hbc_ne, Or.inl rfl⟩
  have hreach_ac' : (switch4 H a b c d).Reachable a c :=
    hreach_ab.trans hadj_bc'.reachable
  have hcomp_eq : f (H.connectedComponentMk a) = f (H.connectedComponentMk c) :=
    SimpleGraph.ConnectedComponent.eq.mpr hreach_ac'
  have : Finite H.ConnectedComponent :=
    Finite.of_surjective H.connectedComponentMk (fun C => C.exists_rep)
  have : Finite (switch4 H a b c d).ConnectedComponent :=
    Finite.of_surjective (switch4 H a b c d).connectedComponentMk (fun C => C.exists_rep)
  refine ⟨hle_deg.1, hle_deg.2,
    nat_card_lt_of_surjective_not_injective f hf_surj hcomp_ne hcomp_eq⟩

/-- Inductive closing lemma: if `G` admits an initial 2-regular spanning subgraph and every
    disconnected 2-regular spanning subgraph admits a component-reducing 2-regular switch,
    then `G` has a Hamiltonian cycle (`SimpleGraph.Walk.IsCycle`). -/
theorem exists_hamilton_cycle_of_two_regular_switches
    (G : SimpleGraph V) (hcard : 3 ≤ Fintype.card V)
    (hinit : ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj), H ≤ G ∧ ∀ v : V, H.degree v = 2)
    (hswitch : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      H ≤ G → (∀ v : V, H.degree v = 2) → ¬ H.Connected →
      ∃ (H' : SimpleGraph V) (_ : DecidableRel H'.Adj),
        H' ≤ G ∧ (∀ v : V, H'.degree v = 2) ∧
        Nat.card H'.ConnectedComponent < Nat.card H.ConnectedComponent) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ ∀ x : V, x ∈ p.support := by
  have hind : ∀ (k : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj],
      Nat.card H.ConnectedComponent = k →
      H ≤ G → (∀ v : V, H.degree v = 2) →
      ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ ∀ x : V, x ∈ p.support := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro H _ hk hHG hreg
      by_cases hconn : H.Connected
      · rcases exists_hamilton_cycle_of_connected_two_regular H hcard hconn hreg with
          ⟨u, p, hcyc, hsupp⟩
        refine ⟨u, p.mapLe hHG, (SimpleGraph.Walk.isCycle_mapLe hHG).2 hcyc, fun x => ?_⟩
        rw [SimpleGraph.Walk.support_map]
        simpa using hsupp x
      · rcases hswitch H hHG hreg hconn with ⟨H', _, hH'G, hreg', hlt⟩
        exact ih (Nat.card H'.ConnectedComponent) (hk ▸ hlt) H' rfl hH'G hreg'
  rcases hinit with ⟨H₀, _, hH₀G, hreg₀⟩
  exact hind (Nat.card H₀.ConnectedComponent) H₀ rfl hH₀G hreg₀

/-- Specialization of `exists_hamilton_cycle_of_two_regular_switches` to 4-cycle switches
    across distinct connected components. -/
theorem exists_hamilton_cycle_of_four_cycle_switches
    (G : SimpleGraph V) (hcard : 3 ≤ Fintype.card V)
    (hinit : ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj), H ≤ G ∧ ∀ v : V, H.degree v = 2)
    (hswitch4 : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      H ≤ G → (∀ v : V, H.degree v = 2) → ¬ H.Connected →
      ∃ a b c d : V, H.Adj a b ∧ H.Adj c d ∧ ¬ H.Reachable a c ∧ G.Adj b c ∧ G.Adj d a) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ ∀ x : V, x ∈ p.support := by
  refine exists_hamilton_cycle_of_two_regular_switches G hcard hinit (fun H _ hHG hreg hconn => ?_)
  rcases hswitch4 H hHG hreg hconn with ⟨a, b, c, d, hab, hcd, hsep, hbc, hda⟩
  rcases two_regular_switch_merges_components G H hHG hreg hab hcd hsep hbc hda with
    ⟨hle, hreg', hlt⟩
  exact ⟨switch4 H a b c d, inferInstance, hle, hreg', hlt⟩

end AlternatingSwitches

/-! ### Section 3: Non-Reversible Lazy Variance Contraction and Mixing (Section 6) -/

section NonReversibleMarkov

variable {V : Type*}

/-- Markov operator `(Q f)(i) = ∑ j, Q i j * f j`. -/
def markovOp [Fintype V] (Q : V → V → ℝ) (f : V → ℝ) (i : V) : ℝ :=
  ∑ j : V, Q i j * f j

/-- `j`-step transition kernel `Q^j` of a finite Markov chain. -/
def markovPow [Fintype V] [DecidableEq V] (Q : V → V → ℝ) : ℕ → V → V → ℝ
  | 0, x, y => if x = y then 1 else 0
  | j + 1, x, y => ∑ z : V, Q x z * markovPow Q j z y

/-- Lazy transition kernel `L = (I + Q) / 2`. -/
noncomputable def lazyKernel [DecidableEq V] (Q : V → V → ℝ) (i j : V) : ℝ :=
  ((if i = j then (1 : ℝ) else 0) + Q i j) / 2

/-- Lazy operator `(L f)(i) = (f i + ∑ j, Q i j * f j) / 2`. -/
noncomputable def lazyOp [Fintype V] (Q : V → V → ℝ) (f : V → ℝ) (i : V) : ℝ :=
  (f i + ∑ j : V, Q i j * f j) / 2

lemma lazyOp_eq_markovOp_lazyKernel [Fintype V] [DecidableEq V]
    (Q : V → V → ℝ) (f : V → ℝ) (i : V) :
    lazyOp Q f i = markovOp (lazyKernel Q) f i := by
  unfold lazyOp markovOp lazyKernel
  have h1 : ∑ j : V, ((if i = j then (1 : ℝ) else 0) + Q i j) / 2 * f j =
      (∑ j : V, (if i = j then f j else 0) + ∑ j : V, Q i j * f j) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [h1]
  simp

/-- Elementary finite-sum variance identity: for normalized weights `w`,
    `∑ j, w j * (a j)^2 - (∑ j, w j * a j)^2 = ∑ j, w j * (a j - μ)^2`. -/
lemma weighted_sq_sub_sq_sum [Fintype V] (w a : V → ℝ) (hw_sum : ∑ j : V, w j = 1) :
    (∑ j : V, w j * (a j) ^ 2) - (∑ j : V, w j * a j) ^ 2 =
      ∑ j : V, w j * (a j - ∑ k : V, w k * a k) ^ 2 := by
  set μ : ℝ := ∑ k : V, w k * a k
  have hexp : ∑ j : V, w j * (a j - μ) ^ 2 =
      (∑ j : V, w j * (a j) ^ 2) - 2 * μ * (∑ j : V, w j * a j) + μ ^ 2 * (∑ j : V, w j) := by
    have hpt : ∀ j : V, w j * (a j - μ) ^ 2 =
        w j * (a j) ^ 2 - 2 * μ * (w j * a j) + μ ^ 2 * w j := fun j => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexp, hw_sum]
  dsimp [μ]
  ring

/-- Jensen inequality for `t ↦ t^2` with nonnegative normalized weights. -/
lemma weighted_sq_sum_le [Fintype V] (w a : V → ℝ)
    (hw_nonneg : ∀ j : V, 0 ≤ w j) (hw_sum : ∑ j : V, w j = 1) :
    (∑ j : V, w j * a j) ^ 2 ≤ ∑ j : V, w j * (a j) ^ 2 := by
  have hnonneg : 0 ≤ ∑ j : V, w j * (a j - ∑ k : V, w k * a k) ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hw_nonneg j) (sq_nonneg _)
  linarith [weighted_sq_sub_sq_sum w a hw_sum]

/-- Exact non-reversible lazy variance contraction (Section 6, p. 10):
    for any row-stochastic kernel `Q` with stationary distribution `π` (no reversibility
    assumed) and any function `f : V → ℝ`,
    `∑ i, π i * (L f i)^2 ≤ ∑ i, π i * (f i)^2 - (1 / 4) * ∑ i, ∑ j, π i * Q i j * (f i - f j)^2`. -/
theorem lazy_variance_contraction [Fintype V]
    (Q : V → V → ℝ) (π f : V → ℝ)
    (hQ_nonneg : ∀ i j : V, 0 ≤ Q i j)
    (hQ_row : ∀ i : V, ∑ j : V, Q i j = 1)
    (hπ_nonneg : ∀ i : V, 0 ≤ π i)
    (hπ_stat : ∀ j : V, ∑ i : V, π i * Q i j = π j) :
    ∑ i : V, π i * (lazyOp Q f i) ^ 2 ≤
      ∑ i : V, π i * (f i) ^ 2 -
        (1 / 4 : ℝ) * ∑ i : V, ∑ j : V, π i * Q i j * (f i - f j) ^ 2 := by
  have hpoint : ∀ i : V,
      (lazyOp Q f i) ^ 2 ≤ ∑ j : V, Q i j * ((f i + f j) / 2) ^ 2 := by
    intro i
    have hrep : lazyOp Q f i = ∑ j : V, Q i j * ((f i + f j) / 2) := by
      unfold lazyOp
      have h1 : ∑ j : V, Q i j * ((f i + f j) / 2) =
          (∑ j : V, Q i j) * (f i / 2) + (∑ j : V, Q i j * f j) / 2 := by
        rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [h1, hQ_row i]
      ring
    rw [hrep]
    exact weighted_sq_sum_le (fun j => Q i j) (fun j => (f i + f j) / 2)
      (hQ_nonneg i) (hQ_row i)
  have hsum_le :
      ∑ i : V, π i * (lazyOp Q f i) ^ 2 ≤
        ∑ i : V, π i * ∑ j : V, Q i j * ((f i + f j) / 2) ^ 2 :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpoint i) (hπ_nonneg i)
  have hid :
      ∑ i : V, π i * ∑ j : V, Q i j * ((f i + f j) / 2) ^ 2 =
        ∑ i : V, π i * (f i) ^ 2 -
          (1 / 4 : ℝ) * ∑ i : V, ∑ j : V, π i * Q i j * (f i - f j) ^ 2 := by
    have hterm : ∀ i j : V,
        π i * (Q i j * ((f i + f j) / 2) ^ 2) =
          (1 / 2 : ℝ) * (π i * Q i j * (f i) ^ 2) +
          (1 / 2 : ℝ) * (π i * Q i j * (f j) ^ 2) -
          (1 / 4 : ℝ) * (π i * Q i j * (f i - f j) ^ 2) := by
      intro i j; ring
    have h1 :
        ∑ i : V, π i * ∑ j : V, Q i j * ((f i + f j) / 2) ^ 2 =
          (1 / 2 : ℝ) * (∑ i : V, ∑ j : V, π i * Q i j * (f i) ^ 2) +
          (1 / 2 : ℝ) * (∑ i : V, ∑ j : V, π i * Q i j * (f j) ^ 2) -
          (1 / 4 : ℝ) * (∑ i : V, ∑ j : V, π i * Q i j * (f i - f j) ^ 2) := by
      simp_rw [Finset.mul_sum, hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [h1]
    have hleft : ∑ i : V, ∑ j : V, π i * Q i j * (f i) ^ 2 = ∑ i : V, π i * (f i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have : ∑ j : V, π i * Q i j * (f i) ^ 2 = π i * (f i) ^ 2 * ∑ j : V, Q i j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [this, hQ_row i, mul_one]
    have hright : ∑ i : V, ∑ j : V, π i * Q i j * (f j) ^ 2 = ∑ j : V, π j * (f j) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, hπ_stat j]
    rw [hleft, hright]
    ring
  linarith

/-- Combining `lazy_variance_contraction` with a Poincare inequality gives an `L_0^2(π)`
    spectral contraction bound for `lazyOp Q` without assuming reversibility. -/
theorem lazy_l2_contraction_of_poincare [Fintype V]
    (Q : V → V → ℝ) (π : V → ℝ) (c_gap : ℝ)
    (hQ_nonneg : ∀ i j : V, 0 ≤ Q i j)
    (hQ_row : ∀ i : V, ∑ j : V, Q i j = 1)
    (hπ_nonneg : ∀ i : V, 0 ≤ π i)
    (hπ_stat : ∀ j : V, ∑ i : V, π i * Q i j = π j)
    (hpoinc : ∀ g : V → ℝ, (∑ i : V, π i * g i = 0) →
      c_gap * (∑ i : V, π i * (g i) ^ 2) ≤
        (1 / 4 : ℝ) * ∑ i : V, ∑ j : V, π i * Q i j * (g i - g j) ^ 2)
    (g : V → ℝ) (hg : ∑ i : V, π i * g i = 0) :
    ∑ i : V, π i * (lazyOp Q g i) ^ 2 ≤ (1 - c_gap) * ∑ i : V, π i * (g i) ^ 2 := by
  have hvc := lazy_variance_contraction Q π g hQ_nonneg hQ_row hπ_nonneg hπ_stat
  have hp := hpoinc g hg
  linarith

lemma lazyKernel_nonneg [DecidableEq V] (Q : V → V → ℝ) (hQ_nonneg : ∀ i j : V, 0 ≤ Q i j)
    (i j : V) :
    0 ≤ lazyKernel Q i j := by
  unfold lazyKernel
  have h1 : 0 ≤ (if i = j then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  linarith [hQ_nonneg i j]

lemma lazyKernel_row_sum [Fintype V] [DecidableEq V]
    (Q : V → V → ℝ) (hQ_row : ∀ i : V, ∑ j : V, Q i j = 1) (i : V) :
    ∑ j : V, lazyKernel Q i j = 1 := by
  unfold lazyKernel
  rw [← Finset.sum_div, Finset.sum_add_distrib, hQ_row i]
  simp

lemma lazyKernel_stationary [Fintype V] [DecidableEq V] (Q : V → V → ℝ) (π : V → ℝ)
    (hπ_stat : ∀ j : V, ∑ i : V, π i * Q i j = π j) (j : V) :
    ∑ i : V, π i * lazyKernel Q i j = π j := by
  unfold lazyKernel
  have h1 : ∑ i : V, π i * (((if i = j then (1 : ℝ) else 0) + Q i j) / 2) =
      ((∑ i : V, if i = j then π i else 0) + ∑ i : V, π i * Q i j) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  rw [h1, hπ_stat j]
  simp

lemma markovOp_iterate_eq_sum_pow [Fintype V] [DecidableEq V]
    (Q : V → V → ℝ) (j : ℕ) (f : V → ℝ) (x : V) :
    (markovOp Q)^[j] f x = ∑ y : V, markovPow Q j x y * f y := by
  induction j generalizing x with
  | zero =>
    simp only [Function.iterate_zero, id_eq, markovPow, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    change ∑ z : V, Q x z * (markovOp Q)^[j] f z = ∑ y : V, markovPow Q (j + 1) x y * f y
    simp_rw [ih, markovPow, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring

lemma markovPow_row_sum [Fintype V] [DecidableEq V]
    (Q : V → V → ℝ) (hQ_row : ∀ i : V, ∑ j : V, Q i j = 1) :
    ∀ (j : ℕ) (x : V), ∑ y : V, markovPow Q j x y = 1 := by
  intro j
  induction j with
  | zero =>
    intro x
    simp only [markovPow, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  | succ j ih =>
    intro x
    simp_rw [markovPow]
    rw [Finset.sum_comm]
    have h1 : ∑ z : V, ∑ y : V, Q x z * markovPow Q j z y =
        ∑ z : V, Q x z * ∑ y : V, markovPow Q j z y := by
      refine Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
    rw [h1]
    simp_rw [ih, mul_one]
    exact hQ_row x

lemma markovOp_preserves_mean_zero [Fintype V] (Q : V → V → ℝ) (π : V → ℝ)
    (hπ_stat : ∀ j : V, ∑ i : V, π i * Q i j = π j)
    (g : V → ℝ) (hg : ∑ i : V, π i * g i = 0) :
    ∑ i : V, π i * markovOp Q g i = 0 := by
  unfold markovOp
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : ∑ j : V, ∑ i : V, π i * (Q i j * g j) =
      ∑ j : V, (∑ i : V, π i * Q i j) * g j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h1]
  simp_rw [hπ_stat]
  exact hg

lemma markovOp_iterate_preserves_mean_zero [Fintype V] (Q : V → V → ℝ) (π : V → ℝ)
    (hπ_stat : ∀ j : V, ∑ i : V, π i * Q i j = π j)
    (j : ℕ) (g : V → ℝ) (hg : ∑ i : V, π i * g i = 0) :
    ∑ i : V, π i * (markovOp Q)^[j] g i = 0 := by
  induction j with
  | zero => simpa using hg
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact markovOp_preserves_mean_zero Q π hπ_stat _ ih

/-- `j`-step `L_0^2(π)` norm contraction for a (possibly non-reversible) Markov operator. -/
theorem markovOp_iterate_l2_contraction [Fintype V]
    (Q : V → V → ℝ) (π : V → ℝ) (lam : ℝ)
    (hπ_stat : ∀ j : V, ∑ i : V, π i * Q i j = π j)
    (hcontract : ∀ g : V → ℝ, (∑ i : V, π i * g i = 0) →
      ∑ i : V, π i * (markovOp Q g i) ^ 2 ≤ lam ^ 2 * ∑ i : V, π i * (g i) ^ 2)
    (j : ℕ) (g : V → ℝ) (hg : ∑ i : V, π i * g i = 0) :
    ∑ i : V, π i * ((markovOp Q)^[j] g i) ^ 2 ≤
      lam ^ (2 * j) * ∑ i : V, π i * (g i) ^ 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have hmean := markovOp_iterate_preserves_mean_zero Q π hπ_stat j g hg
    have hstep := hcontract ((markovOp Q)^[j] g) hmean
    have hmul := mul_le_mul_of_nonneg_left ih (sq_nonneg lam)
    have hpow : lam ^ 2 * lam ^ (2 * j) = lam ^ (2 * (j + 1)) := by
      rw [← pow_add]
      congr 1
      omega
    linarith [hstep, hmul, show lam ^ 2 * (lam ^ (2 * j) * ∑ i : V, π i * (g i) ^ 2) =
      lam ^ (2 * (j + 1)) * ∑ i : V, π i * (g i) ^ 2 by rw [← mul_assoc, hpow]]

/-- Non-reversible pointwise mixing error bound (Section 6, p. 10):
    `|Q^j(x, y) - π(y)| ≤ λ^j * √(π(y) / π(x))`. -/
theorem nonreversible_pointwise_mixing_bound [Fintype V] [DecidableEq V]
    (Q : V → V → ℝ) (π : V → ℝ) (lam : ℝ)
    (hlam_nonneg : 0 ≤ lam)
    (hQ_row : ∀ i : V, ∑ j : V, Q i j = 1)
    (hπ_pos : ∀ i : V, 0 < π i)
    (hπ_sum : ∑ i : V, π i = 1)
    (hπ_stat : ∀ j : V, ∑ i : V, π i * Q i j = π j)
    (hcontract : ∀ g : V → ℝ, (∑ i : V, π i * g i = 0) →
      ∑ i : V, π i * (markovOp Q g i) ^ 2 ≤ lam ^ 2 * ∑ i : V, π i * (g i) ^ 2)
    (j : ℕ) (x y : V) :
    |markovPow Q j x y - π y| ≤ lam ^ j * Real.sqrt (π y / π x) := by
  let g : V → ℝ := fun z => (if z = y then (1 : ℝ) else 0) - π y
  have hg_mean : ∑ z : V, π z * g z = 0 := by
    dsimp [g]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ z : V, π z * (if z = y then (1 : ℝ) else 0) = π y := by
      have : ∀ z : V, π z * (if z = y then (1 : ℝ) else 0) = if z = y then π z else 0 := by
        intro z; split_ifs <;> ring
      simp_rw [this]; simp
    have h2 : ∑ z : V, π z * π y = π y := by
      rw [← Finset.sum_mul, hπ_sum, one_mul]
    rw [h1, h2, sub_self]
  have hg_eval : (markovOp Q)^[j] g x = markovPow Q j x y - π y := by
    rw [markovOp_iterate_eq_sum_pow]
    dsimp [g]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ z : V, markovPow Q j x z * (if z = y then (1 : ℝ) else 0) = markovPow Q j x y := by
      have : ∀ z : V, markovPow Q j x z * (if z = y then (1 : ℝ) else 0) =
          if z = y then markovPow Q j x z else 0 := by
        intro z; split_ifs <;> ring
      simp_rw [this]; simp
    have h2 : ∑ z : V, markovPow Q j x z * π y = π y := by
      rw [← Finset.sum_mul, markovPow_row_sum Q hQ_row j x, one_mul]
    rw [h1, h2]
  have hg_norm : ∑ z : V, π z * (g z) ^ 2 ≤ π y := by
    have h1 : ∑ z : V, π z * (g z) ^ 2 = π y - (π y) ^ 2 := by
      have hexp : ∀ z : V, π z * (g z) ^ 2 =
          (if z = y then π z else 0) - 2 * π y * (if z = y then π z else 0) +
            π z * (π y) ^ 2 := by
        intro z; dsimp [g]; split_ifs <;> ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul]
      simp [hπ_sum]
      ring
    rw [h1]
    nlinarith [sq_nonneg (π y)]
  have hiter := markovOp_iterate_l2_contraction Q π lam hπ_stat hcontract j g hg_mean
  have hsingle : π x * ((markovOp Q)^[j] g x) ^ 2 ≤ ∑ z : V, π z * ((markovOp Q)^[j] g z) ^ 2 :=
    Finset.single_le_sum (fun z _ => mul_nonneg (le_of_lt (hπ_pos z)) (sq_nonneg _))
      (Finset.mem_univ x)
  have hsq_le : π x * (markovPow Q j x y - π y) ^ 2 ≤ lam ^ (2 * j) * π y := by
    rw [← hg_eval]
    have hpow_nonneg : 0 ≤ lam ^ (2 * j) := pow_nonneg hlam_nonneg (2 * j)
    have hmul : lam ^ (2 * j) * ∑ z : V, π z * (g z) ^ 2 ≤ lam ^ (2 * j) * π y :=
      mul_le_mul_of_nonneg_left hg_norm hpow_nonneg
    linarith
  have hdiv : (markovPow Q j x y - π y) ^ 2 ≤ (lam ^ j * Real.sqrt (π y / π x)) ^ 2 := by
    have hratio_nonneg : 0 ≤ π y / π x := div_nonneg (le_of_lt (hπ_pos y)) (le_of_lt (hπ_pos x))
    rw [mul_pow, Real.sq_sqrt hratio_nonneg, ← pow_mul, mul_comm j 2]
    have hx_pos : 0 < π x := hπ_pos x
    rw [← mul_div_assoc, le_div_iff₀ hx_pos]
    linarith
  have hrhs_nonneg : 0 ≤ lam ^ j * Real.sqrt (π y / π x) :=
    mul_nonneg (pow_nonneg hlam_nonneg j) (Real.sqrt_nonneg _)
  exact abs_le_of_sq_le_sq hdiv hrhs_nonneg

/-- Equation (6.2): two-sided mixing bound `(1 / 2) * π y ≤ Q^j(x, y) ≤ (3 / 2) * π y`
    from the pointwise `L^2(π)` error threshold. -/
theorem nonreversible_mixing_two_sided [Fintype V] [DecidableEq V]
    (Q : V → V → ℝ) (π : V → ℝ) (lam : ℝ)
    (hlam_nonneg : 0 ≤ lam)
    (hQ_row : ∀ i : V, ∑ j : V, Q i j = 1)
    (hπ_pos : ∀ i : V, 0 < π i)
    (hπ_sum : ∑ i : V, π i = 1)
    (hπ_stat : ∀ j : V, ∑ i : V, π i * Q i j = π j)
    (hcontract : ∀ g : V → ℝ, (∑ i : V, π i * g i = 0) →
      ∑ i : V, π i * (markovOp Q g i) ^ 2 ≤ lam ^ 2 * ∑ i : V, π i * (g i) ^ 2)
    (j : ℕ) (x y : V)
    (hthresh : lam ^ j * Real.sqrt (π y / π x) ≤ (1 / 2 : ℝ) * π y) :
    (1 / 2 : ℝ) * π y ≤ markovPow Q j x y ∧ markovPow Q j x y ≤ (3 / 2 : ℝ) * π y := by
  have herr := nonreversible_pointwise_mixing_bound Q π lam hlam_nonneg hQ_row
    hπ_pos hπ_sum hπ_stat hcontract j x y
  have habs : |markovPow Q j x y - π y| ≤ (1 / 2 : ℝ) * π y := le_trans herr hthresh
  rw [abs_le] at habs
  constructor <;> linarith

/-- Equation (6.2) with exponential spectral-gap threshold `lam = 1 - gap`:
    if `exp (-gap * j) ≤ (1 / 2) * √(π x * π y)`, then
    `(1 / 2) * π y ≤ Q^j(x, y) ≤ (3 / 2) * π y`. -/
theorem nonreversible_mixing_of_spectral_gap [Fintype V] [DecidableEq V]
    (Q : V → V → ℝ) (π : V → ℝ) (gap : ℝ)
    (hgap_le : gap ≤ 1)
    (hQ_row : ∀ i : V, ∑ j : V, Q i j = 1)
    (hπ_pos : ∀ i : V, 0 < π i)
    (hπ_sum : ∑ i : V, π i = 1)
    (hπ_stat : ∀ j : V, ∑ i : V, π i * Q i j = π j)
    (hcontract : ∀ g : V → ℝ, (∑ i : V, π i * g i = 0) →
      ∑ i : V, π i * (markovOp Q g i) ^ 2 ≤ (1 - gap) ^ 2 * ∑ i : V, π i * (g i) ^ 2)
    (j : ℕ) (x y : V)
    (hexp : Real.exp (-gap * (j : ℝ)) ≤ (1 / 2 : ℝ) * Real.sqrt (π x * π y)) :
    (1 / 2 : ℝ) * π y ≤ markovPow Q j x y ∧ markovPow Q j x y ≤ (3 / 2 : ℝ) * π y := by
  have hlam_nonneg : 0 ≤ 1 - gap := by linarith
  have hpow_exp : (1 - gap) ^ j ≤ Real.exp (-gap * (j : ℝ)) := by
    have h1 : 1 - gap ≤ Real.exp (-gap) := by linarith [Real.add_one_le_exp (-gap)]
    calc
      (1 - gap) ^ j ≤ (Real.exp (-gap)) ^ j := pow_le_pow_left₀ hlam_nonneg h1 j
      _ = Real.exp ((j : ℝ) * (-gap)) := (Real.exp_nat_mul (-gap) j).symm
      _ = Real.exp (-gap * (j : ℝ)) := by ring_nf
  have hsqrt_id : Real.sqrt (π x * π y) * Real.sqrt (π y / π x) = π y := by
    rw [← Real.sqrt_mul (mul_nonneg (le_of_lt (hπ_pos x)) (le_of_lt (hπ_pos y)))]
    have hx_ne : π x ≠ 0 := ne_of_gt (hπ_pos x)
    have hsimp : π x * π y * (π y / π x) = (π y) ^ 2 := by
      field_simp [hx_ne]
    rw [hsimp, Real.sqrt_sq (le_of_lt (hπ_pos y))]
  have hthresh : (1 - gap) ^ j * Real.sqrt (π y / π x) ≤ (1 / 2 : ℝ) * π y := by
    calc
      (1 - gap) ^ j * Real.sqrt (π y / π x)
          ≤ Real.exp (-gap * (j : ℝ)) * Real.sqrt (π y / π x) :=
            mul_le_mul_of_nonneg_right hpow_exp (Real.sqrt_nonneg _)
      _ ≤ (1 / 2 : ℝ) * Real.sqrt (π x * π y) * Real.sqrt (π y / π x) :=
            mul_le_mul_of_nonneg_right hexp (Real.sqrt_nonneg _)
      _ = (1 / 2 : ℝ) * (Real.sqrt (π x * π y) * Real.sqrt (π y / π x)) := by ring
      _ = (1 / 2 : ℝ) * π y := by rw [hsqrt_id]
  exact nonreversible_mixing_two_sided Q π (1 - gap) hlam_nonneg hQ_row
    hπ_pos hπ_sum hπ_stat hcontract j x y hthresh

/-- End-to-end Section 6 lazy mixing pipeline: for any (possibly non-reversible)
    row-stochastic kernel `Q` with positive stationary law `π`, a Poincare inequality with
    gap `c_gap ≤ 2` yields the two-sided mixing bound `(6.2)` for `L = (I + Q) / 2`
    whenever `exp (-(c_gap / 2) * j) ≤ (1 / 2) * √(π x * π y)`. -/
theorem lazy_mixing_of_poincare [Fintype V] [DecidableEq V]
    (Q : V → V → ℝ) (π : V → ℝ) (c_gap : ℝ)
    (hc_le : c_gap ≤ 2)
    (hQ_nonneg : ∀ i j : V, 0 ≤ Q i j)
    (hQ_row : ∀ i : V, ∑ j : V, Q i j = 1)
    (hπ_pos : ∀ i : V, 0 < π i)
    (hπ_sum : ∑ i : V, π i = 1)
    (hπ_stat : ∀ j : V, ∑ i : V, π i * Q i j = π j)
    (hpoinc : ∀ g : V → ℝ, (∑ i : V, π i * g i = 0) →
      c_gap * (∑ i : V, π i * (g i) ^ 2) ≤
        (1 / 4 : ℝ) * ∑ i : V, ∑ j : V, π i * Q i j * (g i - g j) ^ 2)
    (j : ℕ) (x y : V)
    (hexp : Real.exp (-(c_gap / 2) * (j : ℝ)) ≤ (1 / 2 : ℝ) * Real.sqrt (π x * π y)) :
    (1 / 2 : ℝ) * π y ≤ markovPow (lazyKernel Q) j x y ∧
    markovPow (lazyKernel Q) j x y ≤ (3 / 2 : ℝ) * π y := by
  have hπ_nonneg : ∀ i : V, 0 ≤ π i := fun i => le_of_lt (hπ_pos i)
  refine nonreversible_mixing_of_spectral_gap (lazyKernel Q) π (c_gap / 2) (by linarith)
    (lazyKernel_row_sum Q hQ_row) hπ_pos hπ_sum (lazyKernel_stationary Q π hπ_stat) ?_ j x y hexp
  intro g hg
  have h1 := lazy_l2_contraction_of_poincare Q π c_gap hQ_nonneg hQ_row hπ_nonneg hπ_stat
    hpoinc g hg
  have hnorm_nonneg : 0 ≤ ∑ i : V, π i * (g i) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hπ_nonneg i) (sq_nonneg _)
  have hsq : 1 - c_gap ≤ (1 - c_gap / 2) ^ 2 := by nlinarith [sq_nonneg c_gap]
  have h2 : (1 - c_gap) * ∑ i : V, π i * (g i) ^ 2 ≤
      (1 - c_gap / 2) ^ 2 * ∑ i : V, π i * (g i) ^ 2 :=
    mul_le_mul_of_nonneg_right hsq hnorm_nonneg
  have heq : ∀ i : V, markovOp (lazyKernel Q) g i = lazyOp Q g i :=
    fun i => (lazyOp_eq_markovOp_lazyKernel Q g i).symm
  simp_rw [heq]
  exact le_trans h1 h2

/-- Bridge initial comparison (Section 6, p. 10): if both completion probability `p_compl`
    and total endpoint probability `p_total` satisfy `(6.2)` (`∈ [π(y)/2, 3π(y)/2]`),
    then the conditional initial weight is at most `3` times the unconditioned weight. -/
lemma bridge_prefix_factor_three {πy p_compl p_total : ℝ}
    (hπy : 0 < πy) (hcompl_le : p_compl ≤ (3 / 2 : ℝ) * πy)
    (htotal_ge : (1 / 2 : ℝ) * πy ≤ p_total) :
    p_compl / p_total ≤ 3 := by
  have htot_pos : 0 < p_total := by linarith
  rw [div_le_iff₀ htot_pos]
  linarith

end NonReversibleMarkov

/-! ### Section 4: Oriented-Outdegree Degeneracy and Claim 3.1 Cycle-Step Bounds -/

section OrientedDegeneracyAndClaim31

variable {V : Type*}

/-- If a finite graph `G` admits an orientation `D` covering every edge with outdegree `≤ r`,
    then for every vertex subset `S`, the sum of induced degrees inside `S` is at most
    `2 * r * |S|`. -/
theorem sum_induced_degrees_le_of_outdegree_le [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : V → V → Prop) [DecidableRel D] (r : ℕ)
    (hcover : ∀ u v : V, G.Adj u v → D u v ∨ D v u)
    (hout : ∀ u : V, (Finset.univ.filter (fun v => D u v)).card ≤ r)
    (S : Finset V) :
    ∑ u ∈ S, (S.filter (fun v => G.Adj u v)).card ≤ 2 * r * S.card := by
  let A : Finset (V × V) := (S ×ˢ S).filter (fun p => G.Adj p.1 p.2)
  let B₁ : Finset (V × V) := (S ×ˢ S).filter (fun p => D p.1 p.2)
  let B₂ : Finset (V × V) := (S ×ˢ S).filter (fun p => D p.2 p.1)
  have hA_card : A.card = ∑ u ∈ S, (S.filter (fun v => G.Adj u v)).card := by
    dsimp [A]
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.card_filter]
  have hB₁_card : B₁.card ≤ r * S.card := by
    have hB₁_eq : B₁.card = ∑ u ∈ S, (S.filter (fun v => D u v)).card := by
      dsimp [B₁]
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.card_filter]
    rw [hB₁_eq]
    calc
      ∑ u ∈ S, (S.filter (fun v => D u v)).card
          ≤ ∑ u ∈ S, (Finset.univ.filter (fun v => D u v)).card := by
            refine Finset.sum_le_sum fun u _ => Finset.card_le_card ?_
            intro v hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
            exact hv.2
      _ ≤ ∑ _u ∈ S, r := Finset.sum_le_sum fun u _ => hout u
      _ = S.card * r := by simp
      _ = r * S.card := mul_comm _ _
  have hB₂_eq : B₂.card = B₁.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [B₁, B₂, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p₁ _ p₂ _ hEq
      exact Prod.ext (Prod.mk.inj hEq).2 (Prod.mk.inj hEq).1
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [B₁, B₂, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
  have hsub : A ⊆ B₁ ∪ B₂ := by
    intro p hp
    simp only [A, B₁, B₂, Finset.mem_union, Finset.mem_filter, Finset.mem_product] at hp ⊢
    rcases hcover p.1 p.2 hp.2 with h1 | h2
    · exact Or.inl ⟨hp.1, h1⟩
    · exact Or.inr ⟨hp.1, h2⟩
  calc
    ∑ u ∈ S, (S.filter (fun v => G.Adj u v)).card = A.card := hA_card.symm
    _ ≤ (B₁ ∪ B₂).card := Finset.card_le_card hsub
    _ ≤ B₁.card + B₂.card := Finset.card_union_le B₁ B₂
    _ = B₁.card + B₁.card := by rw [hB₂_eq]
    _ ≤ r * S.card + r * S.card := Nat.add_le_add hB₁_card hB₁_card
    _ = 2 * r * S.card := by ring

/-- Relating induced graph degree to filtered cardinality in `S`. -/
lemma induce_degree_eq_card_filter
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (u : (S : Set V)) :
    (G.induce (S : Set V)).degree u = (S.filter (fun v => G.Adj u.1 v)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    exact Finset.mem_filter.mpr ⟨w.2, hw⟩
  · intro w₁ _ w₂ _ hEq
    exact Subtype.ext hEq
  · intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvS, hadj⟩
    exact ⟨⟨v, hvS⟩, (SimpleGraph.mem_neighborFinset _ _ _).2 hadj, rfl⟩

/-- Twice the number of edges in every induced subgraph `G[S]` is at most `2 * r * |S|`
    when `G` admits an orientation with all outdegrees `≤ r`. -/
theorem induced_twice_edges_le_of_outdegree_le [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : V → V → Prop) [DecidableRel D] (r : ℕ)
    (hcover : ∀ u v : V, G.Adj u v → D u v ∨ D v u)
    (hout : ∀ u : V, (Finset.univ.filter (fun v => D u v)).card ≤ r)
    (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeFinset.card ≤ 2 * r * S.card := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  have hsum : ∑ u : (S : Set V), (G.induce (S : Set V)).degree u =
      ∑ u ∈ S, (S.filter (fun v => G.Adj u v)).card := by
    simp_rw [induce_degree_eq_card_filter G S]
    exact Finset.sum_coe_sort S (fun u => (S.filter (fun v => G.Adj u v)).card)
  rw [hsum]
  exact sum_induced_degrees_le_of_outdegree_le G D r hcover hout S

/-- Number of edges in every induced subgraph `G[S]` is at most `r * |S|`. -/
theorem induced_edges_le_of_outdegree_le [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : V → V → Prop) [DecidableRel D] (r : ℕ)
    (hcover : ∀ u v : V, G.Adj u v → D u v ∨ D v u)
    (hout : ∀ u : V, (Finset.univ.filter (fun v => D u v)).card ≤ r)
    (S : Finset V) :
    (G.induce (S : Set V)).edgeFinset.card ≤ r * S.card := by
  have h := induced_twice_edges_le_of_outdegree_le G D r hcover hout S
  rw [mul_assoc] at h
  omega

/-- Bounded-outdegree orientation (`≤ r`) implies `2r`-degeneracy (Finset form):
    every nonempty subset `S` contains a vertex with at most `2 * r` neighbors in `S`. -/
theorem exists_deg_le_two_mul_of_outdegree_le [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : V → V → Prop) [DecidableRel D] (r : ℕ)
    (hcover : ∀ u v : V, G.Adj u v → D u v ∨ D v u)
    (hout : ∀ u : V, (Finset.univ.filter (fun v => D u v)).card ≤ r)
    (S : Finset V) (hS : S.Nonempty) :
    ∃ v ∈ S, (S.filter (fun w => G.Adj v w)).card ≤ 2 * r := by
  by_contra hnot
  push Not at hnot
  have hge : ∑ _u ∈ S, (2 * r + 1) ≤ ∑ u ∈ S, (S.filter (fun w => G.Adj u w)).card :=
    Finset.sum_le_sum fun u hu => hnot u hu
  have hle := sum_induced_degrees_le_of_outdegree_le G D r hcover hout S
  simp only [Finset.sum_const, smul_eq_mul] at hge
  have hpos : 0 < S.card := Finset.card_pos.mpr hS
  nlinarith

/-- Bounded-outdegree orientation (`≤ r`) implies `2r`-degeneracy (`SimpleGraph.induce` form):
    every nonempty induced subgraph `G[S]` has a vertex of degree `≤ 2 * r`. -/
theorem exists_induced_deg_le_two_mul_of_outdegree_le [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : V → V → Prop) [DecidableRel D] (r : ℕ)
    (hcover : ∀ u v : V, G.Adj u v → D u v ∨ D v u)
    (hout : ∀ u : V, (Finset.univ.filter (fun v => D u v)).card ≤ r)
    (S : Finset V) (hS : S.Nonempty) :
    ∃ v : (S : Set V), (G.induce (S : Set V)).degree v ≤ 2 * r := by
  rcases exists_deg_le_two_mul_of_outdegree_le G D r hcover hout S hS with ⟨v, hvS, hdeg⟩
  refine ⟨⟨v, hvS⟩, ?_⟩
  rw [induce_degree_eq_card_filter G S ⟨v, hvS⟩]
  exact hdeg

/-- On any `j`-edge oriented cycle `dir : Fin j → Bool`, either the forward or reversed
    direction follows at least `⌈j / 2⌉ = (j + 1) / 2` orientations. -/
theorem cycle_orientation_forward_majority (j : ℕ) (dir : Fin j → Bool) :
    (j + 1) / 2 ≤ (Finset.univ.filter (fun i : Fin j => dir i = true)).card ∨
    (j + 1) / 2 ≤ (Finset.univ.filter (fun i : Fin j => dir i = false)).card := by
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin j => dir i = true))
      (Finset.univ.filter (fun i : Fin j => dir i = false)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    rw [hi1] at hi2
    cases hi2
  have hunion :
      (Finset.univ.filter (fun i : Fin j => dir i = true)) ∪
      (Finset.univ.filter (fun i : Fin j => dir i = false)) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases dir i <;> simp
  have hsum :
      (Finset.univ.filter (fun i : Fin j => dir i = true)).card +
      (Finset.univ.filter (fun i : Fin j => dir i = false)).card = j := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
  omega

/-- Directed step list `(u_0, u_1), ..., (u_{j-1}, u_j)` of a walk `p`. -/
def walkDirSteps {G : SimpleGraph V} : ∀ {u v : V}, G.Walk u v → List (V × V)
  | _, _, SimpleGraph.Walk.nil => []
  | u, _, SimpleGraph.Walk.cons (v := w) _ q => (u, w) :: walkDirSteps q

lemma walkDirSteps_length {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    (walkDirSteps p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [walkDirSteps, ih]

lemma walkDirSteps_append {G : SimpleGraph V} {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    walkDirSteps (p.append q) = walkDirSteps p ++ walkDirSteps q := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [walkDirSteps, ih]

lemma walkDirSteps_reverse {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    walkDirSteps p.reverse = ((walkDirSteps p).map Prod.swap).reverse := by
  induction p with
  | nil => rfl
  | cons h q ih =>
    rw [SimpleGraph.Walk.reverse_cons, walkDirSteps_append, ih]
    simp [walkDirSteps]

lemma walkDirSteps_adj {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    ∀ e ∈ walkDirSteps p, G.Adj e.1 e.2 := by
  induction p with
  | nil => intro e he; cases he
  | cons h q ih =>
    intro e he
    rw [walkDirSteps, List.mem_cons] at he
    rcases he with rfl | hq
    · exact h
    · exact ih e hq

/-- Graph-level Claim 3.1 orientation step split: for any closed walk (e.g. a cycle) `p` of
    length `j ≥ 3` and any orientation `D` covering `G.Adj`, one of `p` or `p.reverse`
    has at least `⌈j / 2⌉` forward steps; dropping the closing step yields `f` forward
    steps and `b` backward steps among the first `j - 1` steps with `f + b = j - 1`,
    `b ≤ ⌊j / 2⌋`, and `f ≥ ⌈j / 2⌉ - 1`. -/
theorem walk_orientation_forward_majority
    (G : SimpleGraph V) (D : V → V → Prop) [DecidableRel D]
    (hcover : ∀ x y : V, G.Adj x y → D x y ∨ D y x)
    {u : V} (p : G.Walk u u) (hlen : 3 ≤ p.length) :
    ∃ q : G.Walk u u, (q = p ∨ q = p.reverse) ∧
      let steps := (walkDirSteps q).dropLast
      let f := steps.countP (fun e => decide (D e.1 e.2))
      let b := steps.countP (fun e => !decide (D e.1 e.2))
      f + b = p.length - 1 ∧ b ≤ p.length / 2 ∧ (p.length + 1) / 2 - 1 ≤ f := by
  have hcount_ge :
      (walkDirSteps p).countP (fun e => decide (D e.1 e.2)) +
      (walkDirSteps p.reverse).countP (fun e => decide (D e.1 e.2)) ≥ p.length := by
    rw [walkDirSteps_reverse, List.countP_reverse, List.countP_map]
    have haux : ∀ l : List (V × V), (∀ e ∈ l, G.Adj e.1 e.2) →
        l.length ≤ l.countP (fun e => decide (D e.1 e.2)) +
                   l.countP ((fun e => decide (D e.1 e.2)) ∘ Prod.swap) := by
      intro l hl
      induction l with
      | nil => simp
      | cons e t ih =>
        rcases e with ⟨x, y⟩
        have hadj : G.Adj x y := hl (x, y) (List.mem_cons_self ..)
        have ht := ih (fun z hz => hl z (List.mem_cons_of_mem (x, y) hz))
        simp only [List.length_cons, List.countP_cons, Function.comp_apply, Prod.swap_prod_mk]
        rcases hcover x y hadj with h1 | h2
        · simp only [h1, decide_true, ↓reduceIte]
          split_ifs <;> omega
        · simp only [h2, decide_true, ↓reduceIte]
          split_ifs <;> omega
    simpa [walkDirSteps_length] using haux (walkDirSteps p) (walkDirSteps_adj p)
  have hdrop : ∀ q : G.Walk u u, q.length = p.length →
      (p.length + 1) / 2 ≤ (walkDirSteps q).countP (fun e => decide (D e.1 e.2)) →
      let steps := (walkDirSteps q).dropLast
      let f := steps.countP (fun e => decide (D e.1 e.2))
      let b := steps.countP (fun e => !decide (D e.1 e.2))
      f + b = p.length - 1 ∧ b ≤ p.length / 2 ∧ (p.length + 1) / 2 - 1 ≤ f := by
    intro q hqlen hfwd
    dsimp only
    set l := walkDirSteps q
    have hl_len : l.length = p.length := (walkDirSteps_length q).trans hqlen
    have hl_ne : l ≠ [] := by
      intro hnil
      rw [hnil] at hl_len
      simp at hl_len
      omega
    have hsteps_len : l.dropLast.length = p.length - 1 := by
      rw [List.length_dropLast, hl_len]
    have hpart_all : ∀ s : List (V × V),
        s.countP (fun e => decide (D e.1 e.2)) +
        s.countP (fun e => !decide (D e.1 e.2)) = s.length := by
      intro s
      induction s with
      | nil => simp
      | cons e t ih =>
        simp only [List.countP_cons, List.length_cons]
        cases hdec : decide (D e.1 e.2) <;> simp <;> omega
    have hfb : l.dropLast.countP (fun e => decide (D e.1 e.2)) +
        l.dropLast.countP (fun e => !decide (D e.1 e.2)) = p.length - 1 := by
      rw [hpart_all, hsteps_len]
    have hsplit : l = l.dropLast ++ [l.getLast hl_ne] := (List.dropLast_append_getLast hl_ne).symm
    have hcount_b_le :
        l.dropLast.countP (fun e => !decide (D e.1 e.2)) ≤
        l.countP (fun e => !decide (D e.1 e.2)) := by
      conv_rhs => rw [hsplit]
      rw [List.countP_append]
      omega
    have htot := hpart_all l
    rw [hl_len] at htot
    refine ⟨hfb, by omega, by omega⟩
  by_cases hdir : (p.length + 1) / 2 ≤ (walkDirSteps p).countP (fun e => decide (D e.1 e.2))
  · exact ⟨p, Or.inl rfl, hdrop p rfl hdir⟩
  · have hrev : (p.length + 1) / 2 ≤
        (walkDirSteps p.reverse).countP (fun e => decide (D e.1 e.2)) := by omega
    exact ⟨p.reverse, Or.inr rfl, hdrop p.reverse (SimpleGraph.Walk.length_reverse p) hrev⟩

/-- Claim 3.1 exact cycle-step exponent bound for even `j`:
    if `f + b = j - 1` and `b ≤ j / 2`, then `(1 / 8) * f + b ≤ (9 / 16) * j - 1 / 8`. -/
theorem claim31_cycle_exponent_even {j f b : ℕ}
    (hj : 3 ≤ j) (heven : Even j) (hsum : f + b = j - 1) (hb : b ≤ j / 2) :
    (1 / 8 : ℝ) * (f : ℝ) + (b : ℝ) ≤ (9 / 16 : ℝ) * (j : ℝ) - (1 / 8 : ℝ) := by
  rcases heven with ⟨k, rfl⟩
  have hdiv : (k + k) / 2 = k := by omega
  rw [hdiv] at hb
  have hsum_r : (f : ℝ) + (b : ℝ) = (k : ℝ) + (k : ℝ) - 1 := by
    have : f + b + 1 = k + k := by omega
    have hcast : ((f + b + 1 : ℕ) : ℝ) = ((k + k : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at hcast
    linarith
  have hb_r : (b : ℝ) ≤ (k : ℝ) := by exact_mod_cast hb
  have hj_r : ((k + k : ℕ) : ℝ) = (k : ℝ) + (k : ℝ) := by push_cast; ring
  rw [hj_r]
  linarith

/-- Claim 3.1 exact cycle-step exponent bound for odd `j`:
    if `f + b = j - 1` and `b ≤ j / 2`, then `(1 / 8) * f + b ≤ (9 / 16) * (j - 1)`. -/
theorem claim31_cycle_exponent_odd {j f b : ℕ}
    (hj : 3 ≤ j) (hodd : Odd j) (hsum : f + b = j - 1) (hb : b ≤ j / 2) :
    (1 / 8 : ℝ) * (f : ℝ) + (b : ℝ) ≤ (9 / 16 : ℝ) * ((j : ℝ) - 1) := by
  rcases hodd with ⟨k, rfl⟩
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [hdiv] at hb
  have hsum_r : (f : ℝ) + (b : ℝ) = 2 * (k : ℝ) := by
    have : f + b = 2 * k := by omega
    exact_mod_cast this
  have hb_r : (b : ℝ) ≤ (k : ℝ) := by exact_mod_cast hb
  have hj_r : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
  rw [hj_r]
  linarith

/-- Unified Claim 3.1 cycle-step exponent bound for all `j ≥ 3`:
    `(1 / 8) * f + b ≤ (9 / 16) * j - 1 / 8 < (9 / 16) * j`. -/
theorem claim31_cycle_exponent_bound {j f b : ℕ}
    (hj : 3 ≤ j) (hsum : f + b = j - 1) (hb : b ≤ j / 2) :
    (1 / 8 : ℝ) * (f : ℝ) + (b : ℝ) ≤ (9 / 16 : ℝ) * (j : ℝ) - (1 / 8 : ℝ) ∧
    (1 / 8 : ℝ) * (f : ℝ) + (b : ℝ) < (9 / 16 : ℝ) * (j : ℝ) := by
  rcases Nat.even_or_odd j with heven | hodd
  · have h := claim31_cycle_exponent_even hj heven hsum hb
    exact ⟨h, by linarith⟩
  · have h := claim31_cycle_exponent_odd hj hodd hsum hb
    exact ⟨by linarith, by linarith⟩

/-- Claim 3.1 real-power bound: for `1 ≤ r`, `f + b = j - 1`, `b ≤ j / 2` (`j ≥ 3`),
    `(r ^ (1 / 8)) ^ f * r ^ b ≤ r ^ ((9 / 16) * j - 1 / 8) ≤ r ^ ((9 / 16) * j)`. -/
theorem claim31_rpow_bound {j f b : ℕ} {r : ℝ}
    (hr : 1 ≤ r) (hj : 3 ≤ j) (hsum : f + b = j - 1) (hb : b ≤ j / 2) :
    (r ^ ((1 : ℝ) / 8)) ^ f * r ^ b ≤ r ^ ((9 : ℝ) / 16 * (j : ℝ) - (1 : ℝ) / 8) ∧
    (r ^ ((1 : ℝ) / 8)) ^ f * r ^ b ≤ r ^ ((9 : ℝ) / 16 * (j : ℝ)) := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hr_nonneg : 0 ≤ r := le_of_lt hr_pos
  have hlhs : (r ^ ((1 : ℝ) / 8)) ^ f * r ^ b = r ^ ((1 / 8 : ℝ) * (f : ℝ) + (b : ℝ)) := by
    rw [← Real.rpow_natCast (r ^ ((1 : ℝ) / 8)) f, ← Real.rpow_mul hr_nonneg,
        ← Real.rpow_natCast r b, ← Real.rpow_add hr_pos]
  rw [hlhs]
  have hexp := claim31_cycle_exponent_bound hj hsum hb
  exact ⟨Real.rpow_le_rpow_of_exponent_le hr hexp.1,
         Real.rpow_le_rpow_of_exponent_le hr (le_of_lt hexp.2)⟩

end OrientedDegeneracyAndClaim31

end Conjectures.Erdos.P585
