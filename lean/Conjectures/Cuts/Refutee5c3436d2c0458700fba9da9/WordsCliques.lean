import Conjectures.Cuts.Refutee5c3436d2c0458700fba9da9.Endpoint

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Luo–Wu, arXiv:2612.38255 (2026).
-/

/-!
# Kriesell degree-two counterexample: designated cliques (Lemma 4.1)

For every pair `(x, i)` with `i ∈ D x` we choose a `d x`-element set of letters
`Lc x i ⊆ Y` (the *designated clique*). All two-element subsets of the designated cliques are
the *prescribed pairs*; they form the graph `F`. Every prescribed pair gets a label
(`CliqueSystem.lbl`). The structure `CliqueSystem P` records all properties of Lemma 4.1 that
Section 4 uses:

* (i) each clique lies in a circular window `[base, base + B)` (`sub_base_lt`), every
  prescribed pair lies in exactly one designated clique (`edge_unique`), every clique of `F`
  of order at least two lies in a designated clique (`clique_closed`), `Δ(F) ≤ 16000`
  (`card_nbr_le`), and each letter lies in at most `400` cliques (`deg_le`);
* (ii) every prescribed pair of `Lc x i` has its label in `D x \ {i}` (`lbl_mem`), every
  nonempty `S ⊆ Lc x i` uses exactly `|S| - 1` labels internally (`card_labels`), and no
  label is used by more than `6400` prescribed pairs (`card_lbl_le`);
* (iii) `‖2y - j‖ > 4H` for `y ∈ Lc x i` and `j ∈ D x \ {i}` (`far_two`).

`exists_cliqueSystem` proves Lemma 4.1. The cliques are chosen greedily (induction over the
finset `cliqueIdx` of all `(x, i)` with `i ∈ D x`): an averaging argument over the `q`
circular windows of length `B` finds a window with many available letters, and the clique is
chosen there with pairwise graph distance greater than two.

We also prove the triangle inequality for circular distance (`cdist_triangle`) and
`cdist_lt_of_window`.
-/

namespace Conjectures.Mathoverflow.KriesellDegreeTwo

/-! ### Circular distance -/

theorem clq_natCast_eq_of_lt {q a b : ℕ} (hab : (a : ZMod q) = b) (ha : a < q) (hb : b < q) :
    a = b := by
  have := congrArg ZMod.val hab
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this

theorem clq_sub_mod_cases {q x : ℕ} (hx : x < q) :
    (x = 0 ∧ (q - x) % q = 0) ∨ (0 < x ∧ (q - x) % q = q - x) := by
  rcases Nat.eq_zero_or_pos x with h | h
  · left
    subst h
    simp
  · right
    exact ⟨h, Nat.mod_eq_of_lt (by omega)⟩

theorem clq_add_mod_cases {q a b : ℕ} (ha : a < q) (hb : b < q) :
    ((a + b) % q = a + b ∧ a + b < q) ∨ ((a + b) % q = a + b - q ∧ q ≤ a + b) := by
  by_cases h : a + b < q
  · exact Or.inl ⟨Nat.mod_eq_of_lt h, h⟩
  · right
    refine ⟨?_, by omega⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- `‖u + v‖ ≤ ‖u‖ + ‖v‖`. -/
theorem cnorm_add_le {q : ℕ} [NeZero q] (u v : ZMod q) : cnorm (u + v) ≤ cnorm u + cnorm v := by
  unfold cnorm
  rw [ZMod.neg_val', ZMod.neg_val', ZMod.neg_val', ZMod.val_add]
  have ha := ZMod.val_lt u
  have hb := ZMod.val_lt v
  have hs := clq_add_mod_cases ha hb
  have hab := Nat.mod_lt (u.val + v.val) (NeZero.pos q)
  have h1 := clq_sub_mod_cases ha
  have h2 := clq_sub_mod_cases hb
  have h3 := clq_sub_mod_cases hab
  generalize (u.val + v.val) % q = s at *
  generalize u.val = a at *
  generalize v.val = b at *
  rcases hs with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩ <;> rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
    rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;> rcases h3 with ⟨h3a, h3b⟩ | ⟨h3a, h3b⟩ <;> omega

/-- Triangle inequality for circular distance. -/
theorem cdist_triangle {q : ℕ} [NeZero q] (u v w : ZMod q) :
    cdist u w ≤ cdist u v + cdist v w := by
  unfold cdist
  rw [show u - w = (u - v) + (v - w) by ring]
  exact cnorm_add_le _ _

/-- Two letters of one window `[a, a + B)` have circular distance less than `B`. -/
theorem cdist_lt_of_window {q : ℕ} [NeZero q] {a y z : ZMod q} {B : ℕ} (hy : (y - a).val < B)
    (hz : (z - a).val < B) : cdist y z < B := by
  unfold cdist
  rcases le_total (z - a).val (y - a).val with h | h
  · have e : y - z = (((y - a).val - (z - a).val : ℕ) : ZMod q) := by
      rw [Nat.cast_sub h, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      ring
    have hlt := ZMod.val_lt (y - a)
    calc cnorm (y - z) ≤ (y - z).val := cnorm_le_val _
      _ < B := by
        rw [e, ZMod.val_natCast_of_lt (by omega)]
        omega
  · have e : -(y - z) = (((z - a).val - (y - a).val : ℕ) : ZMod q) := by
      rw [Nat.cast_sub h, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      ring
    have hlt := ZMod.val_lt (z - a)
    calc cnorm (y - z) ≤ (-(y - z)).val := cnorm_le_val_neg _
      _ < B := by
        rw [e, ZMod.val_natCast_of_lt (by omega)]
        omega

/-- At most `2H + 1` residues have circular norm at most `H`. -/
theorem card_filter_cnorm_le {q : ℕ} [NeZero q] (H : ℕ) :
    (Finset.univ.filter fun x : ZMod q => cnorm x ≤ H).card ≤ 2 * H + 1 := by
  have hsub : (Finset.univ.filter fun x : ZMod q => cnorm x ≤ H) ⊆
      (Finset.range (H + 1)).image (fun k : ℕ => (k : ZMod q)) ∪
        (Finset.range H).image (fun k : ℕ => -((k + 1 : ℕ) : ZMod q)) := by
    intro x hx
    have hx : min x.val (-x).val ≤ H := (Finset.mem_filter.1 hx).2
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    by_cases h : x.val ≤ H
    · left
      exact ⟨x.val, Finset.mem_range.2 (by omega), ZMod.natCast_zmod_val x⟩
    · right
      have hneg : (-x).val ≤ H := by
        rcases min_le_iff.1 hx with h' | h'
        · exact absurd h' h
        · exact h'
      have hx0 : x ≠ 0 := by
        rintro rfl
        simp at h
      have hnx0 : (-x).val ≠ 0 := by
        rw [Ne, ZMod.val_eq_zero, neg_eq_zero]
        exact hx0
      refine ⟨(-x).val - 1, Finset.mem_range.2 (by omega), ?_⟩
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hnx0), ZMod.natCast_zmod_val, neg_neg]
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ (H + 1) + H := add_le_add (Finset.card_image_le.trans (by simp))
        (Finset.card_image_le.trans (by simp))
    _ = 2 * H + 1 := by ring

/-! ### Averaging over circular windows -/

theorem card_window {q : ℕ} [NeZero q] (y : ZMod q) {B : ℕ} (hB : B ≤ q) :
    (Finset.univ.filter fun a : ZMod q => (y - a).val < B).card = B := by
  have e : (Finset.univ.filter fun a : ZMod q => (y - a).val < B) =
      (Finset.range B).image (fun n : ℕ => y - (n : ZMod q)) := by
    ext a
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · intro h
      exact ⟨(y - a).val, Finset.mem_range.2 h.2, by rw [ZMod.natCast_zmod_val]; ring⟩
    · rintro ⟨n, hn, rfl⟩
      rw [Finset.mem_range] at hn
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [show y - (y - (n : ZMod q)) = (n : ZMod q) by ring, ZMod.val_natCast_of_lt (by omega)]
      exact hn
  rw [e, Finset.card_image_of_injOn, Finset.card_range]
  intro n hn n' hn' h
  simp only [Finset.coe_range, Set.mem_Iio] at hn hn'
  have h'' : y - (n : ZMod q) = y - (n' : ZMod q) := h
  have h' : (n : ZMod q) = n' := by linear_combination -h''
  exact clq_natCast_eq_of_lt h' (by omega) (by omega)

/-- Some circular window `[a, a + B)` contains at least `B |A| / q` elements of `A`. -/
theorem exists_window {q : ℕ} [NeZero q] (A : Finset (ZMod q)) {B : ℕ} (hB : B ≤ q) :
    ∃ a : ZMod q, B * A.card ≤ q * (A.filter fun y => (y - a).val < B).card := by
  have hsum : ∑ a : ZMod q, (A.filter fun y => (y - a).val < B).card = A.card * B := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm, Finset.card_eq_sum_ones A, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [one_mul]
    exact (Finset.card_filter _ _).symm.trans (card_window y hB)
  by_contra hcon
  push Not at hcon
  have hlt : ∑ a : ZMod q, q * (A.filter fun y => (y - a).val < B).card <
      ∑ _a : ZMod q, B * A.card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ => hcon a
  rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul,
    mul_comm A.card B] at hlt
  exact lt_irrefl _ hlt

/-! ### Ranks and enumerations (for the labelling) -/

/-- Rank of `y` in `A`: the number of elements of `A` with smaller value. -/
def clqRank {q : ℕ} (A : Finset (ZMod q)) (y : ZMod q) : ℕ := (A.filter fun z => z.val < y.val).card

theorem clqRank_lt_of_val_lt {q : ℕ} {A : Finset (ZMod q)} {y z : ZMod q} (hy : y ∈ A)
    (h : y.val < z.val) : clqRank A y < clqRank A z := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨y, Finset.mem_filter.2 ⟨hy, h⟩, fun hc => lt_irrefl _ (Finset.mem_filter.1 hc).2⟩
  · intro w hw
    rw [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, hw.2.trans h⟩

theorem clqRank_lt_card {q : ℕ} {A : Finset (ZMod q)} {y : ZMod q} (hy : y ∈ A) :
    clqRank A y < A.card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
  exact ⟨y, hy, fun hc => lt_irrefl _ (Finset.mem_filter.1 hc).2⟩

theorem clqRank_inj {q : ℕ} [NeZero q] {A : Finset (ZMod q)} {y z : ZMod q} (hy : y ∈ A)
    (hz : z ∈ A) (h : clqRank A y = clqRank A z) : y = z := by
  rcases lt_trichotomy y.val z.val with hlt | heq | hgt
  · exact absurd h (clqRank_lt_of_val_lt hy hlt).ne
  · exact ZMod.val_injective q heq
  · exact absurd h (clqRank_lt_of_val_lt hz hgt).ne'

/-- The `a`-th element of `E` (for `a < |E|`). -/
noncomputable def clqEnum {q : ℕ} (E : Finset (ZMod q)) (a : ℕ) : ZMod q :=
  if h : a < E.card then (E.equivFin.symm ⟨a, h⟩ : ZMod q) else 0

theorem clqEnum_mem {q : ℕ} {E : Finset (ZMod q)} {a : ℕ} (h : a < E.card) : clqEnum E a ∈ E := by
  unfold clqEnum
  rw [dite_eq_left h]
  exact (E.equivFin.symm ⟨a, h⟩).2

theorem clqEnum_inj {q : ℕ} {E : Finset (ZMod q)} {a b : ℕ} (ha : a < E.card) (hb : b < E.card)
    (h : clqEnum E a = clqEnum E b) : a = b := by
  unfold clqEnum at h
  rw [dite_eq_left ha, dite_eq_left hb] at h
  have := E.equivFin.symm.injective (Subtype.ext h)
  exact congrArg Fin.val this

/-- The local label of a pair inside the clique `A` with label set `E`. -/
noncomputable def clqLocal {q : ℕ} (A E : Finset (ZMod q)) : Sym2 (ZMod q) → ZMod q :=
  Sym2.lift ⟨fun y z => clqEnum E (min (clqRank A y) (clqRank A z)), fun y z => by
    dsimp only
    rw [min_comm]⟩

namespace Params

variable (P : Params)

/-! ### Clique indices -/

/-- All `(x, i)` with `i ∈ D x`; there are `4q` of them. -/
def cliqueIdx : Finset (P.X × ZMod P.q) := Finset.univ.filter fun c => c.2 ∈ P.D c.1

theorem mem_cliqueIdx {c : P.X × ZMod P.q} : c ∈ P.cliqueIdx ↔ c.2 ∈ P.D c.1 := by
  simp [cliqueIdx]

theorem card_cliqueIdx : P.cliqueIdx.card = 4 * P.q := by
  rw [← P.sum_d, cliqueIdx, Finset.card_filter, Fintype.sum_prod_type]
  dsimp only
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [d, Finset.card_eq_sum_ones, Finset.sum_ite_mem, Finset.univ_inter]

/-! ### The greedy construction -/

/-- Adjacency in the graph of pairs inside the cliques `L c`, `c ∈ s`. -/
def gAdj (s : Finset (P.X × ZMod P.q)) (L : P.X × ZMod P.q → Finset (ZMod P.q))
    (y z : ZMod P.q) : Prop :=
  y ≠ z ∧ ∃ c ∈ s, y ∈ L c ∧ z ∈ L c

/-- Graph distance greater than two. -/
def gFar (s : Finset (P.X × ZMod P.q)) (L : P.X × ZMod P.q → Finset (ZMod P.q))
    (y z : ZMod P.q) : Prop :=
  y ≠ z ∧ ¬ P.gAdj s L y z ∧ ∀ w, ¬ (P.gAdj s L y w ∧ P.gAdj s L w z)

theorem gAdj_symm {s : Finset (P.X × ZMod P.q)} {L : P.X × ZMod P.q → Finset (ZMod P.q)}
    {y z : ZMod P.q} (h : P.gAdj s L y z) : P.gAdj s L z y := by
  obtain ⟨hne, c, hc, hy, hz⟩ := h
  exact ⟨hne.symm, c, hc, hz, hy⟩

theorem gFar_symm {s : Finset (P.X × ZMod P.q)} {L : P.X × ZMod P.q → Finset (ZMod P.q)}
    {y z : ZMod P.q} (h : P.gFar s L y z) : P.gFar s L z y := by
  obtain ⟨hne, h1, h2⟩ := h
  refine ⟨hne.symm, fun h' => h1 (P.gAdj_symm h'), fun w hw => h2 w ?_⟩
  exact ⟨P.gAdj_symm hw.2, P.gAdj_symm hw.1⟩

/-- The invariant of the greedy construction after the cliques `c ∈ s` have been chosen. -/
structure GreedyInv (s : Finset (P.X × ZMod P.q)) (L : P.X × ZMod P.q → Finset (ZMod P.q)) :
    Prop where
  sub : s ⊆ P.cliqueIdx
  subset : ∀ c ∈ s, L c ⊆ P.Yset
  card : ∀ c ∈ s, (L c).card = P.d c.1
  interval : ∀ c ∈ s, ∃ a : ZMod P.q, ∀ y ∈ L c, (y - a).val < constB
  far : ∀ c ∈ s, ∀ y ∈ L c, ∀ j ∈ (P.D c.1).erase c.2, 4 * constH < cdist (2 * y) j
  deg : ∀ y, (s.filter fun c => y ∈ L c).card ≤ 400
  uniq : ∀ c ∈ s, ∀ c' ∈ s, ∀ y z, y ≠ z → y ∈ L c → z ∈ L c → y ∈ L c' → z ∈ L c' → c = c'
  tri : ∀ y z w, P.gAdj s L y z → P.gAdj s L y w → P.gAdj s L z w →
    ∃ c ∈ s, y ∈ L c ∧ z ∈ L c ∧ w ∈ L c

section Greedy

variable {P}
variable {s : Finset (P.X × ZMod P.q)} {L : P.X × ZMod P.q → Finset (ZMod P.q)}

theorem GreedyInv.card_nbr_le (hI : P.GreedyInv s L) (y : ZMod P.q) (N : Finset (ZMod P.q))
    (hN : ∀ z ∈ N, P.gAdj s L y z) : N.card ≤ 16000 := by
  have hsub : N ⊆ (s.filter fun c => y ∈ L c).biUnion fun c => (L c).erase y := by
    intro z hz
    obtain ⟨hne, c, hc, hy, hzc⟩ := hN z hz
    exact Finset.mem_biUnion.2 ⟨c, Finset.mem_filter.2 ⟨hc, hy⟩, Finset.mem_erase.2 ⟨hne.symm, hzc⟩⟩
  calc N.card ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ c ∈ s.filter (fun c => y ∈ L c), ((L c).erase y).card := Finset.card_biUnion_le
    _ ≤ (s.filter fun c => y ∈ L c).card • 40 := by
        apply Finset.sum_le_card_nsmul
        intro c hc
        rw [Finset.mem_filter] at hc
        rw [Finset.card_erase_of_mem hc.2, hI.card c hc.1]
        have := P.d_le_41 c.1
        omega
    _ ≤ 400 * 40 := by
        rw [smul_eq_mul]
        exact Nat.mul_le_mul_right _ (hI.deg y)
    _ = 16000 := by norm_num

theorem GreedyInv.card_notFar_le (hI : P.GreedyInv s L) (y : ZMod P.q) (T : Finset (ZMod P.q))
    (hT : ∀ z ∈ T, ¬ P.gFar s L y z) : T.card ≤ 1 + 16000 + 16000 * 16000 := by
  classical
  obtain ⟨nb, hnb⟩ : ∃ nb : ZMod P.q → Finset (ZMod P.q),
      nb = fun v => Finset.univ.filter (P.gAdj s L v) := ⟨_, rfl⟩
  have hmem : ∀ v z, z ∈ nb v ↔ P.gAdj s L v z := by
    intro v z
    rw [hnb, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have hnb_card : ∀ v, (nb v).card ≤ 16000 :=
    fun v => hI.card_nbr_le v _ fun z hz => (hmem v z).1 hz
  have hsub : T ⊆ insert y (nb y ∪ (nb y).biUnion nb) := by
    intro z hz
    have h := hT z hz
    rw [Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion]
    by_contra hc
    push Not at hc
    apply h
    refine ⟨fun e => hc.1 e.symm, fun ha => hc.2.1 ((hmem y z).2 ha), fun w hw => ?_⟩
    exact hc.2.2 w ((hmem y w).2 hw.1) ((hmem w z).2 hw.2)
  have h2 : ((nb y).biUnion nb).card ≤ 16000 * 16000 := by
    calc _ ≤ ∑ v ∈ nb y, (nb v).card := Finset.card_biUnion_le
      _ ≤ (nb y).card • 16000 := Finset.sum_le_card_nsmul _ _ _ fun v _ => hnb_card v
      _ ≤ 16000 * 16000 := by
          rw [smul_eq_mul]
          exact Nat.mul_le_mul_right _ (hnb_card y)
  have h1 := hnb_card y
  have h3 := Finset.card_le_card hsub
  have h4 := Finset.card_insert_le y (nb y ∪ (nb y).biUnion nb)
  have h5 := Finset.card_union_le (nb y) ((nb y).biUnion nb)
  omega

theorem GreedyInv.exists_far_subset (hI : P.GreedyInv s L) (J : Finset (ZMod P.q))
    (hJ : 41 * (1 + 16000 + 16000 * 16000) ≤ J.card) :
    ∀ k ≤ 41, ∃ S ⊆ J, S.card = k ∧ ∀ y ∈ S, ∀ z ∈ S, y ≠ z → P.gFar s L y z := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨S, hSJ, hSk, hS⟩ := ih (by omega)
    have hbad : (J.filter fun z => ∃ y ∈ S, ¬ P.gFar s L y z).card ≤
        k * (1 + 16000 + 16000 * 16000) := by
      calc _ ≤ (S.biUnion fun y => J.filter fun z => ¬ P.gFar s L y z).card := by
            apply Finset.card_le_card
            intro z hz
            obtain ⟨hzJ, y, hy, hyz⟩ := Finset.mem_filter.1 hz
            exact Finset.mem_biUnion.2 ⟨y, hy, Finset.mem_filter.2 ⟨hzJ, hyz⟩⟩
        _ ≤ ∑ y ∈ S, (J.filter fun z => ¬ P.gFar s L y z).card := Finset.card_biUnion_le
        _ ≤ S.card • (1 + 16000 + 16000 * 16000) :=
            Finset.sum_le_card_nsmul _ _ _ fun y _ =>
              hI.card_notFar_le y _ fun z hz => (Finset.mem_filter.1 hz).2
        _ = k * (1 + 16000 + 16000 * 16000) := by rw [smul_eq_mul, hSk]
    have hex : ∃ z ∈ J, ∀ y ∈ S, P.gFar s L y z := by
      by_contra hc
      push Not at hc
      have hJsub : J ⊆ J.filter fun z => ∃ y ∈ S, ¬ P.gFar s L y z :=
        fun z hz => Finset.mem_filter.2 ⟨hz, hc z hz⟩
      have := Finset.card_le_card hJsub
      omega
    obtain ⟨z, hzJ, hz⟩ := hex
    have hzS : z ∉ S := fun h => (hz z h).1 rfl
    refine ⟨insert z S, Finset.insert_subset hzJ hSJ, by rw [Finset.card_insert_of_notMem hzS, hSk],
      ?_⟩
    intro y hy w hw hyw
    rw [Finset.mem_insert] at hy hw
    rcases hy with rfl | hy <;> rcases hw with rfl | hw
    · exact absurd rfl hyw
    · exact P.gFar_symm (hz w hw)
    · exact hz y hy
    · exact hS y hy w hw hyw

theorem greedyInv_insert {L' : P.X × ZMod P.q → Finset (ZMod P.q)} (hI : P.GreedyInv s L)
    {c : P.X × ZMod P.q} (hc : c ∈ P.cliqueIdx) (hcs : c ∉ s) {N : Finset (ZMod P.q)}
    {a : ZMod P.q} (hL'c : L' c = N) (hL's : ∀ c' ∈ s, L' c' = L c') (hNY : N ⊆ P.Yset)
    (hNcard : N.card = P.d c.1) (hNa : ∀ y ∈ N, (y - a).val < constB)
    (hNfar : ∀ y ∈ N, ∀ j ∈ (P.D c.1).erase c.2, 4 * constH < cdist (2 * y) j)
    (hNdeg : ∀ y ∈ N, (s.filter fun c' => y ∈ L c').card < 400)
    (hNsep : ∀ y ∈ N, ∀ z ∈ N, y ≠ z → P.gFar s L y z) :
    P.GreedyInv (insert c s) L' := by
  have hadj : ∀ y z, P.gAdj (insert c s) L' y z ↔ (y ≠ z ∧ y ∈ N ∧ z ∈ N) ∨ P.gAdj s L y z := by
    intro y z
    constructor
    · rintro ⟨hne, c', hc', hy, hz⟩
      rcases Finset.mem_insert.1 hc' with h | h
      · rw [h, hL'c] at hy hz
        exact Or.inl ⟨hne, hy, hz⟩
      · rw [hL's c' h] at hy hz
        exact Or.inr ⟨hne, c', h, hy, hz⟩
    · rintro (⟨hne, hy, hz⟩ | ⟨hne, c', hc', hy, hz⟩)
      · exact ⟨hne, c, Finset.mem_insert_self _ _, by rw [hL'c]; exact hy, by rw [hL'c]; exact hz⟩
      · exact ⟨hne, c', Finset.mem_insert_of_mem hc', by rw [hL's c' hc']; exact hy,
          by rw [hL's c' hc']; exact hz⟩
  refine ⟨Finset.insert_subset hc hI.sub, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c' hc'
    rcases Finset.mem_insert.1 hc' with h | h
    · rw [h, hL'c]
      exact hNY
    · rw [hL's c' h]
      exact hI.subset c' h
  · intro c' hc'
    rcases Finset.mem_insert.1 hc' with h | h
    · rw [h, hL'c]
      exact hNcard
    · rw [hL's c' h]
      exact hI.card c' h
  · intro c' hc'
    rcases Finset.mem_insert.1 hc' with h | h
    · rw [h, hL'c]
      exact ⟨a, hNa⟩
    · rw [hL's c' h]
      exact hI.interval c' h
  · intro c' hc'
    rcases Finset.mem_insert.1 hc' with h | h
    · rw [h, hL'c]
      exact hNfar
    · rw [hL's c' h]
      exact hI.far c' h
  · intro y
    have hfil : (s.filter fun c' => y ∈ L' c') = s.filter fun c' => y ∈ L c' :=
      Finset.filter_congr fun c' hc' => by rw [hL's c' hc']
    rw [Finset.filter_insert]
    split_ifs with hy
    · rw [Finset.card_insert_of_notMem (fun h => hcs (Finset.mem_filter.1 h).1), hfil]
      rw [hL'c] at hy
      have := hNdeg y hy
      omega
    · rw [hfil]
      exact hI.deg y
  · intro c1 hc1 c2 hc2 y z hyz hy1 hz1 hy2 hz2
    rcases Finset.mem_insert.1 hc1 with h1 | h1 <;> rcases Finset.mem_insert.1 hc2 with h2 | h2
    · rw [h1, h2]
    · exfalso
      rw [h1, hL'c] at hy1 hz1
      rw [hL's c2 h2] at hy2 hz2
      exact (hNsep y hy1 z hz1 hyz).2.1 ⟨hyz, c2, h2, hy2, hz2⟩
    · exfalso
      rw [hL's c1 h1] at hy1 hz1
      rw [h2, hL'c] at hy2 hz2
      exact (hNsep y hy2 z hz2 hyz).2.1 ⟨hyz, c1, h1, hy1, hz1⟩
    · rw [hL's c1 h1] at hy1 hz1
      rw [hL's c2 h2] at hy2 hz2
      exact hI.uniq c1 h1 c2 h2 y z hyz hy1 hz1 hy2 hz2
  · intro y z w hyz hyw hzw
    rw [hadj] at hyz hyw hzw
    have common : ∀ u ∈ N, ∀ v ∈ N, u ≠ v → ∀ t, P.gAdj s L u t → P.gAdj s L t v → False :=
      fun u hu v hv huv t h1 h2 => (hNsep u hu v hv huv).2.2 t ⟨h1, h2⟩
    have hcN : ∀ {y z w : ZMod P.q}, y ∈ N → z ∈ N → w ∈ N →
        ∃ c' ∈ insert c s, y ∈ L' c' ∧ z ∈ L' c' ∧ w ∈ L' c' :=
      fun hy hz hw => ⟨c, Finset.mem_insert_self _ _, by rw [hL'c]; exact ⟨hy, hz, hw⟩⟩
    rcases hyz with ⟨hne1, hy, hz⟩ | hyz
    · rcases hyw with ⟨-, -, hw⟩ | hyw
      · exact hcN hy hz hw
      · by_cases hw : w ∈ N
        · exact hcN hy hz hw
        · rcases hzw with ⟨-, -, hw'⟩ | hzw
          · exact absurd hw' hw
          · exact (common y hy z hz hne1 w hyw (P.gAdj_symm hzw)).elim
    · rcases hyw with ⟨hne2, hy, hw⟩ | hyw
      · by_cases hz : z ∈ N
        · exact hcN hy hz hw
        · rcases hzw with ⟨-, hz', -⟩ | hzw
          · exact absurd hz' hz
          · exact (common y hy w hw hne2 z hyz hzw).elim
      · rcases hzw with ⟨hne3, hz, hw⟩ | hzw
        · by_cases hy : y ∈ N
          · exact hcN hy hz hw
          · exact (common z hz w hw hne3 y (P.gAdj_symm hyz) hyw).elim
        · obtain ⟨c', hc', h1, h2, h3⟩ := hI.tri y z w hyz hyw hzw
          exact ⟨c', Finset.mem_insert_of_mem hc', by rw [hL's c' hc']; exact ⟨h1, h2, h3⟩⟩

theorem greedy_step (hI : P.GreedyInv s L) {c : P.X × ZMod P.q} (hc : c ∈ P.cliqueIdx)
    (hcs : c ∉ s) : ∃ L' : P.X × ZMod P.q → Finset (ZMod P.q), P.GreedyInv (insert c s) L' := by
  classical
  have hq := P.large_lit
  have hH := constH_eq
  have hB := constB_eq
  -- letters already lying in `400` cliques
  have hsumdeg : ∑ y : ZMod P.q, (s.filter fun c' => y ∈ L c').card = ∑ c' ∈ s, (L c').card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [Finset.card_eq_sum_ones, Finset.sum_ite_mem, Finset.univ_inter]
  have hsumL : ∑ c' ∈ s, (L c').card ≤ 41 * (4 * P.q) := by
    calc ∑ c' ∈ s, (L c').card ≤ s.card • 41 :=
          Finset.sum_le_card_nsmul _ _ _ fun c' hc' => by
            rw [hI.card c' hc']
            exact P.d_le_41 c'.1
      _ ≤ 41 * (4 * P.q) := by
          rw [smul_eq_mul, ← P.card_cliqueIdx, mul_comm]
          exact Nat.mul_le_mul_left _ (Finset.card_le_card hI.sub)
  obtain ⟨heavy, hheavy_def⟩ : ∃ heavy : Finset (ZMod P.q),
      heavy = Finset.univ.filter fun y => 400 ≤ (s.filter fun c' => y ∈ L c').card := ⟨_, rfl⟩
  have hheavy : 400 * heavy.card ≤ 41 * (4 * P.q) := by
    calc 400 * heavy.card = heavy.card • 400 := by rw [smul_eq_mul, mul_comm]
      _ ≤ ∑ y ∈ heavy, (s.filter fun c' => y ∈ L c').card :=
          Finset.card_nsmul_le_sum _ _ _ fun y hy => by
            rw [hheavy_def, Finset.mem_filter] at hy
            exact hy.2
      _ ≤ ∑ y : ZMod P.q, (s.filter fun c' => y ∈ L c').card :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = _ := hsumdeg
      _ ≤ _ := hsumL
  -- letters violating (iii)
  obtain ⟨bad3, hbad3_def⟩ : ∃ bad3 : Finset (ZMod P.q), bad3 = Finset.univ.filter
      fun y : ZMod P.q => ∃ j ∈ (P.D c.1).erase c.2, cdist (2 * y) j ≤ 4 * constH := ⟨_, rfl⟩
  have hbad3 : bad3.card ≤ 40 * (8 * constH + 1) := by
    have hsub : bad3 ⊆ ((P.D c.1).erase c.2).biUnion fun j =>
        Finset.univ.filter fun y : ZMod P.q => cnorm (2 * y - j) ≤ 4 * constH := by
      intro y hy
      rw [hbad3_def, Finset.mem_filter] at hy
      obtain ⟨j, hj, hle⟩ := hy.2
      exact Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_filter.2 ⟨Finset.mem_univ _, hle⟩⟩
    have hone : ∀ j : ZMod P.q, (Finset.univ.filter fun y : ZMod P.q =>
        cnorm (2 * y - j) ≤ 4 * constH).card ≤ 8 * constH + 1 := by
      intro j
      have := card_filter_cnorm_le (q := P.q) (4 * constH)
      refine le_trans (Finset.card_le_card_of_injOn (t := Finset.univ.filter fun x : ZMod P.q =>
        cnorm x ≤ 4 * constH) (fun y => 2 * y - j) ?_ ?_) (by omega)
      · intro y hy
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hy).2⟩
      · intro y _ y' _ h
        have h' : 2 * y - j = 2 * y' - j := h
        exact mul_left_cancel₀ P.two_ne_zero_zmod (sub_left_inj.1 h')
    calc bad3.card ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ j ∈ (P.D c.1).erase c.2, (Finset.univ.filter fun y : ZMod P.q =>
            cnorm (2 * y - j) ≤ 4 * constH).card := Finset.card_biUnion_le
      _ ≤ ((P.D c.1).erase c.2).card • (8 * constH + 1) :=
          Finset.sum_le_card_nsmul _ _ _ fun j _ => hone j
      _ ≤ 40 * (8 * constH + 1) := by
          rw [smul_eq_mul]
          apply Nat.mul_le_mul_right
          have h1 := P.card_D_erase (P.mem_cliqueIdx.1 hc)
          have h2 := P.d_le_41 c.1
          omega
  -- available letters
  obtain ⟨avail, havail_def⟩ : ∃ avail : Finset (ZMod P.q), avail = P.Yset.filter fun y =>
      (s.filter fun c' => y ∈ L c').card < 400 ∧
        ∀ j ∈ (P.D c.1).erase c.2, 4 * constH < cdist (2 * y) j := ⟨_, rfl⟩
  have havail : P.m ≤ avail.card + heavy.card + bad3.card := by
    rw [← P.card_Yset]
    have hsub : P.Yset ⊆ avail ∪ heavy ∪ bad3 := by
      intro y hy
      by_cases h1 : (s.filter fun c' => y ∈ L c').card < 400
      · by_cases h2 : ∀ j ∈ (P.D c.1).erase c.2, 4 * constH < cdist (2 * y) j
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
          rw [havail_def]
          exact Finset.mem_filter.2 ⟨hy, h1, h2⟩
        · refine Finset.mem_union_right _ ?_
          push Not at h2
          rw [hbad3_def]
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        rw [hheavy_def]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (avail ∪ heavy) bad3
    have h3 := Finset.card_union_le avail heavy
    omega
  -- a window with many available letters
  obtain ⟨a, ha⟩ := exists_window avail (B := constB) (by omega)
  obtain ⟨J, hJ_def⟩ : ∃ J : Finset (ZMod P.q),
      J = avail.filter fun y => (y - a).val < constB := ⟨_, rfl⟩
  rw [← hJ_def] at ha
  have hJ : 41 * (1 + 16000 + 16000 * 16000) ≤ J.card := by
    by_contra hcon
    push Not at hcon
    have h1 : P.q * J.card ≤ P.q * (41 * (1 + 16000 + 16000 * 16000) - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 := P.nine_q_le_ten_m
    rw [constB_eq] at ha
    rw [constH_eq] at hbad3
    omega
  obtain ⟨N, hNJ, hNcard, hNsep⟩ := hI.exists_far_subset J hJ (P.d c.1) (P.d_le_41 c.1)
  have hNav : ∀ y ∈ N, y ∈ P.Yset ∧ ((s.filter fun c' => y ∈ L c').card < 400 ∧
      ∀ j ∈ (P.D c.1).erase c.2, 4 * constH < cdist (2 * y) j) ∧ (y - a).val < constB := by
    intro y hy
    have h := hNJ hy
    rw [hJ_def, Finset.mem_filter, havail_def, Finset.mem_filter] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  refine ⟨fun c' => if c' = c then N else L c', greedyInv_insert hI hc hcs (N := N) (a := a)
    (by simp) (fun c' hc' => by simp [ne_of_mem_of_not_mem hc' hcs]) (fun y hy => (hNav y hy).1)
    hNcard (fun y hy => (hNav y hy).2.2) (fun y hy => (hNav y hy).2.1.2)
    (fun y hy => (hNav y hy).2.1.1) hNsep⟩

theorem exists_greedy (P : Params) :
    ∃ L : P.X × ZMod P.q → Finset (ZMod P.q), P.GreedyInv P.cliqueIdx L := by
  suffices h : ∀ s ⊆ P.cliqueIdx, ∃ L, P.GreedyInv s L from h _ (Finset.Subset.refl _)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨fun _ => ∅, ?_⟩
    refine ⟨Finset.empty_subset _, by simp, by simp, by simp, by simp, by simp, by simp, ?_⟩
    intro y z w h
    simp [gAdj] at h
  | @insert c s hcs ih =>
    intro hsub
    obtain ⟨L, hL⟩ := ih ((Finset.subset_insert c s).trans hsub)
    exact greedy_step hL (hsub (Finset.mem_insert_self c s)) hcs

end Greedy

/-! ### The labelling -/

/-- The label of a prescribed pair: the local label inside its (unique) clique. -/
noncomputable def clqLbl (L : P.X × ZMod P.q → Finset (ZMod P.q)) (e : Sym2 (ZMod P.q)) :
    ZMod P.q := by
  classical
  exact if h : ∃ c ∈ P.cliqueIdx, ¬ e.IsDiag ∧ ∀ y ∈ e, y ∈ L c then
    clqLocal (L h.choose) ((P.D h.choose.1).erase h.choose.2) e else 0

section Labels

variable {P}
variable {L : P.X × ZMod P.q → Finset (ZMod P.q)}

theorem clqLbl_eq (hI : P.GreedyInv P.cliqueIdx L) {c : P.X × ZMod P.q} (hc : c ∈ P.cliqueIdx)
    {y z : ZMod P.q} (hyz : y ≠ z) (hy : y ∈ L c) (hz : z ∈ L c) :
    P.clqLbl L s(y, z) =
      clqEnum ((P.D c.1).erase c.2) (min (clqRank (L c) y) (clqRank (L c) z)) := by
  classical
  have h : ∃ c ∈ P.cliqueIdx, ¬ (s(y, z) : Sym2 (ZMod P.q)).IsDiag ∧ ∀ w ∈ s(y, z), w ∈ L c := by
    refine ⟨c, hc, by rwa [Sym2.mk_isDiag_iff], fun w hw => ?_⟩
    rcases Sym2.mem_iff.1 hw with rfl | rfl
    · exact hy
    · exact hz
  have hspec := h.choose_spec
  have hc' : h.choose = c := by
    refine hI.uniq _ hspec.1 c hc y z hyz (hspec.2.2 y (Sym2.mem_mk_left y z))
      (hspec.2.2 z (Sym2.mem_mk_right y z)) hy hz
  unfold clqLbl
  rw [dite_eq_left h, hc']
  rfl

/-- The local labels inside one clique. -/
theorem clqLbl_mem (hI : P.GreedyInv P.cliqueIdx L) {c : P.X × ZMod P.q} (hc : c ∈ P.cliqueIdx)
    {y z : ZMod P.q} (hyz : y ≠ z) (hy : y ∈ L c) (hz : z ∈ L c) :
    P.clqLbl L s(y, z) ∈ (P.D c.1).erase c.2 := by
  rw [clqLbl_eq hI hc hyz hy hz]
  apply clqEnum_mem
  have hE := P.card_D_erase (P.mem_cliqueIdx.1 hc)
  have h1 := clqRank_lt_card hy
  have h2 := clqRank_lt_card hz
  have h3 : clqRank (L c) y ≠ clqRank (L c) z := fun h => hyz (clqRank_inj hy hz h)
  rw [hI.card c hc] at h1 h2
  rw [hE]
  omega

theorem clqLbl_card_labels (hI : P.GreedyInv P.cliqueIdx L) {c : P.X × ZMod P.q}
    (hc : c ∈ P.cliqueIdx) {S : Finset (ZMod P.q)} (hS : S ⊆ L c) (hne : S.Nonempty) :
    (S.offDiag.image fun e => P.clqLbl L s(e.1, e.2)).card = S.card - 1 := by
  classical
  obtain ⟨ym, hym, hmax⟩ := S.exists_max_image ZMod.val hne
  have hE := P.card_D_erase (P.mem_cliqueIdx.1 hc)
  have hcardL := hI.card c hc
  have hrank : ∀ y ∈ S, y ≠ ym → clqRank (L c) y < clqRank (L c) ym := by
    intro y hy hne'
    apply clqRank_lt_of_val_lt (hS hy)
    rcases lt_or_eq_of_le (hmax y hy) with h | h
    · exact h
    · exact absurd (ZMod.val_injective P.q h) hne'
  have hrm : clqRank (L c) ym < P.d c.1 := hcardL ▸ clqRank_lt_card (hS hym)
  have himg : (S.offDiag.image fun e => P.clqLbl L s(e.1, e.2)) =
      (S.erase ym).image fun y => clqEnum ((P.D c.1).erase c.2) (clqRank (L c) y) := by
    ext l
    rw [Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨⟨y, z⟩, he, rfl⟩
      rw [Finset.mem_offDiag] at he
      obtain ⟨hy, hz, hyz⟩ := he
      dsimp only
      rw [clqLbl_eq hI hc hyz (hS hy) (hS hz)]
      rcases lt_or_gt_of_ne (fun h : y.val = z.val => hyz (ZMod.val_injective P.q h)) with h | h
      · have hr := clqRank_lt_of_val_lt (hS hy) h
        refine ⟨y, Finset.mem_erase.2 ⟨fun e => ?_, hy⟩, by rw [min_eq_left hr.le]⟩
        rw [e] at h
        exact absurd (hmax z hz) (not_le.2 h)
      · have hr := clqRank_lt_of_val_lt (hS hz) h
        refine ⟨z, Finset.mem_erase.2 ⟨fun e => ?_, hz⟩, by rw [min_eq_right hr.le]⟩
        rw [e] at h
        exact absurd (hmax y hy) (not_le.2 h)
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨hyne, hyS⟩ := Finset.mem_erase.1 hy
      refine ⟨(y, ym), Finset.mem_offDiag.2 ⟨hyS, hym, hyne⟩, ?_⟩
      dsimp only
      rw [clqLbl_eq hI hc hyne (hS hyS) (hS hym), min_eq_left (hrank y hyS hyne).le]
  rw [himg, Finset.card_image_of_injOn, Finset.card_erase_of_mem hym]
  intro y hy y' hy' h
  have hy1 := Finset.mem_erase.1 (Finset.mem_coe.1 hy)
  have hy2 := Finset.mem_erase.1 (Finset.mem_coe.1 hy')
  have r1 := hrank y hy1.2 hy1.1
  have r2 := hrank y' hy2.2 hy2.1
  have h' : clqEnum ((P.D c.1).erase c.2) (clqRank (L c) y) =
      clqEnum ((P.D c.1).erase c.2) (clqRank (L c) y') := h
  exact clqRank_inj (hS hy1.2) (hS hy2.2) (clqEnum_inj (by omega) (by omega) h')

theorem clqLbl_card_le (hI : P.GreedyInv P.cliqueIdx L) (j : ZMod P.q)
    (E : Finset (Sym2 (ZMod P.q)))
    (hE : ∀ e ∈ E, (∃ c ∈ P.cliqueIdx, ∃ y ∈ L c, ∃ z ∈ L c, y ≠ z ∧ e = s(y, z)) ∧
      P.clqLbl L e = j) : E.card ≤ 6400 := by
  classical
  -- the edges of clique `(x, i)` with label `j`
  obtain ⟨T, hT⟩ : ∃ T : P.X → ZMod P.q → Finset (Sym2 (ZMod P.q)), T = fun x i =>
      ((L (x, i)).filter fun v => clqRank (L (x, i)) v < ((P.D x).erase i).card ∧
        clqEnum ((P.D x).erase i) (clqRank (L (x, i)) v) = j).biUnion
        fun v => ((L (x, i)).erase v).image fun z => s(v, z) := ⟨_, rfl⟩
  have hsub : E ⊆ (Finset.univ.filter fun x : P.X => j ∈ P.D x).biUnion fun x =>
      ((P.D x).erase j).biUnion fun i => T x i := by
    intro e he
    obtain ⟨⟨c, hc, y, hy, z, hz, hyz, rfl⟩, hlab⟩ := hE e he
    obtain ⟨x, i⟩ := c
    have hlab' : clqEnum ((P.D x).erase i)
        (min (clqRank (L (x, i)) y) (clqRank (L (x, i)) z)) = j := by
      rw [← hlab]
      exact (clqLbl_eq hI hc hyz hy hz).symm
    have hmem : j ∈ (P.D x).erase i := by
      rw [← hlab]
      exact clqLbl_mem hI hc hyz hy hz
    have hi : i ∈ P.D x := (P.mem_cliqueIdx (c := (x, i))).1 hc
    rw [Finset.mem_biUnion]
    refine ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_of_mem_erase hmem⟩, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨i, Finset.mem_erase.2 ⟨fun h => (Finset.mem_erase.1 hmem).1 h.symm, hi⟩, ?_⟩
    have hE' := P.card_D_erase hi
    have hcard : (L (x, i)).card = P.d x := hI.card (x, i) hc
    have h1 := clqRank_lt_card hy
    have h2 := clqRank_lt_card hz
    have h3 : clqRank (L (x, i)) y ≠ clqRank (L (x, i)) z := fun h => hyz (clqRank_inj hy hz h)
    rw [hcard] at h1 h2
    simp only [hT]
    rw [Finset.mem_biUnion]
    rcases lt_or_gt_of_ne h3 with h | h
    · rw [min_eq_left h.le] at hlab'
      refine ⟨y, Finset.mem_filter.2 ⟨hy, by rw [hE']; omega, hlab'⟩, ?_⟩
      exact Finset.mem_image.2 ⟨z, Finset.mem_erase.2 ⟨hyz.symm, hz⟩, rfl⟩
    · rw [min_eq_right h.le] at hlab'
      refine ⟨z, Finset.mem_filter.2 ⟨hz, by rw [hE']; omega, hlab'⟩, ?_⟩
      exact Finset.mem_image.2 ⟨y, Finset.mem_erase.2 ⟨hyz, hy⟩, Sym2.eq_swap⟩
  have hTcard : ∀ x, ∀ i ∈ P.D x, (T x i).card ≤ 40 := by
    intro x i hi
    have hc : (x, i) ∈ P.cliqueIdx := P.mem_cliqueIdx.2 hi
    have hcard : (L (x, i)).card = P.d x := hI.card (x, i) hc
    have hd := P.d_le_41 x
    have hone : ((L (x, i)).filter fun v => clqRank (L (x, i)) v < ((P.D x).erase i).card ∧
        clqEnum ((P.D x).erase i) (clqRank (L (x, i)) v) = j).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro v hv v' hv'
      rw [Finset.mem_filter] at hv hv'
      exact clqRank_inj hv.1 hv'.1 (clqEnum_inj hv.2.1 hv'.2.1 (hv.2.2.trans hv'.2.2.symm))
    simp only [hT]
    calc _ ≤ ∑ v ∈ (L (x, i)).filter (fun v => clqRank (L (x, i)) v < ((P.D x).erase i).card ∧
          clqEnum ((P.D x).erase i) (clqRank (L (x, i)) v) = j),
          (((L (x, i)).erase v).image fun z => s(v, z)).card := Finset.card_biUnion_le
      _ ≤ ((L (x, i)).filter fun v => clqRank (L (x, i)) v < ((P.D x).erase i).card ∧
          clqEnum ((P.D x).erase i) (clqRank (L (x, i)) v) = j).card • 40 := by
          apply Finset.sum_le_card_nsmul
          intro v hv
          refine Finset.card_image_le.trans ?_
          rw [Finset.card_erase_of_mem (Finset.mem_filter.1 hv).1, hcard]
          omega
      _ ≤ 40 := by
          rw [smul_eq_mul]
          omega
  calc E.card ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ x ∈ Finset.univ.filter (fun x : P.X => j ∈ P.D x),
          (((P.D x).erase j).biUnion fun i => T x i).card := Finset.card_biUnion_le
    _ ≤ (Finset.univ.filter fun x : P.X => j ∈ P.D x).card • (40 * 40) := by
        apply Finset.sum_le_card_nsmul
        intro x hx
        have hjx := (Finset.mem_filter.1 hx).2
        calc _ ≤ ∑ i ∈ (P.D x).erase j, (T x i).card := Finset.card_biUnion_le
          _ ≤ ((P.D x).erase j).card • 40 :=
              Finset.sum_le_card_nsmul _ _ _ fun i hi => hTcard x i (Finset.mem_of_mem_erase hi)
          _ ≤ 40 * 40 := by
              rw [smul_eq_mul, P.card_D_erase hjx]
              have := P.d_le_41 x
              apply Nat.mul_le_mul_right
              omega
    _ = 6400 := by
        rw [P.card_filter_mem_D j, smul_eq_mul]

end Labels

end Params

/-! ### The interface -/

/-- The designated cliques of Lemma 4.1, with their labelled prescribed pairs. -/
structure CliqueSystem (P : Params) where
  /-- The designated clique `L_{x,i}` (meaningful for `i ∈ D x`). -/
  Lc : P.X → ZMod P.q → Finset (ZMod P.q)
  /-- The left end of a circular window of length `B` containing `L_{x,i}`. -/
  base : P.X → ZMod P.q → ZMod P.q
  /-- The label of a prescribed pair. -/
  lbl : Sym2 (ZMod P.q) → ZMod P.q
  Lc_subset : ∀ x, ∀ i ∈ P.D x, Lc x i ⊆ P.Yset
  card_Lc : ∀ x, ∀ i ∈ P.D x, (Lc x i).card = P.d x
  /-- (i) `L_{x,i}` lies in the circular window `[base x i, base x i + B)`. -/
  sub_base_lt : ∀ x, ∀ i ∈ P.D x, ∀ y ∈ Lc x i, (y - base x i).val < constB
  /-- (i) Every prescribed pair lies in exactly one designated clique. -/
  edge_unique : ∀ x x', ∀ i ∈ P.D x, ∀ i' ∈ P.D x', ∀ y z, y ≠ z → y ∈ Lc x i → z ∈ Lc x i →
    y ∈ Lc x' i' → z ∈ Lc x' i' → x = x' ∧ i = i'
  /-- (i) Every clique of order at least two of `F` lies in a designated clique. -/
  clique_closed : ∀ S : Finset (ZMod P.q), 2 ≤ S.card →
    (∀ y ∈ S, ∀ z ∈ S, y ≠ z → ∃ x, ∃ i ∈ P.D x, y ∈ Lc x i ∧ z ∈ Lc x i) →
    ∃ x, ∃ i ∈ P.D x, S ⊆ Lc x i
  /-- (i) `Δ(F) ≤ 16000`. -/
  card_nbr_le : ∀ y (N : Finset (ZMod P.q)),
    (∀ z ∈ N, z ≠ y ∧ ∃ x, ∃ i ∈ P.D x, y ∈ Lc x i ∧ z ∈ Lc x i) → N.card ≤ 16000
  /-- Each letter lies in at most `400` designated cliques. -/
  deg_le : ∀ y (C : Finset (P.X × ZMod P.q)), (∀ c ∈ C, c.2 ∈ P.D c.1 ∧ y ∈ Lc c.1 c.2) →
    C.card ≤ 400
  /-- (ii) The labels used inside `L_{x,i}` lie in `D x \ {i}`. -/
  lbl_mem : ∀ x, ∀ i ∈ P.D x, ∀ y ∈ Lc x i, ∀ z ∈ Lc x i, y ≠ z → lbl s(y, z) ∈ (P.D x).erase i
  /-- (ii) Each nonempty `S ⊆ L_{x,i}` uses exactly `|S| - 1` labels internally. -/
  card_labels : ∀ x, ∀ i ∈ P.D x, ∀ S ⊆ Lc x i, S.Nonempty →
    (S.offDiag.image fun e => lbl s(e.1, e.2)).card = S.card - 1
  /-- (ii) No label is assigned to more than `6400` prescribed pairs. -/
  card_lbl_le : ∀ j (E : Finset (Sym2 (ZMod P.q))),
    (∀ e ∈ E, (∃ x, ∃ i ∈ P.D x, ∃ y ∈ Lc x i, ∃ z ∈ Lc x i, y ≠ z ∧ e = s(y, z)) ∧ lbl e = j) →
    E.card ≤ 6400
  /-- (iii) `‖2y - j‖ > 4H` for `y ∈ L_{x,i}` and `j ∈ D x \ {i}`. -/
  far_two : ∀ x, ∀ i ∈ P.D x, ∀ y ∈ Lc x i, ∀ j ∈ (P.D x).erase i, 4 * constH < cdist (2 * y) j

/-- **Lemma 4.1.** Designated cliques with the required labels exist. -/
theorem exists_cliqueSystem (P : Params) : Nonempty (CliqueSystem P) := by
  classical
  obtain ⟨L, hI⟩ := P.exists_greedy
  have hmem : ∀ {x : P.X} {i : ZMod P.q}, i ∈ P.D x → (x, i) ∈ P.cliqueIdx :=
    fun hi => P.mem_cliqueIdx.2 hi
  refine ⟨{
    Lc := fun x i => L (x, i)
    base := fun x i => if h : (x, i) ∈ P.cliqueIdx then (hI.interval _ h).choose else 0
    lbl := P.clqLbl L
    Lc_subset := fun x i hi => hI.subset _ (hmem hi)
    card_Lc := fun x i hi => hI.card _ (hmem hi)
    sub_base_lt := ?_
    edge_unique := ?_
    clique_closed := ?_
    card_nbr_le := ?_
    deg_le := ?_
    lbl_mem := fun x i hi y hy z hz hyz => P.clqLbl_mem hI (hmem hi) hyz hy hz
    card_labels := fun x i hi S hS hne => P.clqLbl_card_labels hI (hmem hi) hS hne
    card_lbl_le := ?_
    far_two := fun x i hi y hy j hj => hI.far _ (hmem hi) y hy j hj }⟩
  · intro x i hi y hy
    rw [dite_eq_left (hmem hi)]
    exact (hI.interval _ (hmem hi)).choose_spec y hy
  · intro x x' i hi i' hi' y z hyz hy hz hy' hz'
    have := hI.uniq _ (hmem hi) _ (hmem hi') y z hyz hy hz hy' hz'
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  · intro S hS hadj
    obtain ⟨y, hy, z, hz, hyz⟩ := Finset.one_lt_card.1 hS
    obtain ⟨x, i, hi, hyc, hzc⟩ := hadj y hy z hz hyz
    refine ⟨x, i, hi, fun w hw => ?_⟩
    by_cases hwy : w = y
    · rw [hwy]
      exact hyc
    by_cases hwz : w = z
    · rw [hwz]
      exact hzc
    have hg : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → P.gAdj P.cliqueIdx L u v := by
      intro u hu v hv huv
      obtain ⟨x', i', hi', h1, h2⟩ := hadj u hu v hv huv
      exact ⟨huv, (x', i'), hmem hi', h1, h2⟩
    obtain ⟨c', hc', h1, h2, h3⟩ := hI.tri y z w (hg y hy z hz hyz)
      (hg y hy w hw (Ne.symm hwy)) (hg z hz w hw (Ne.symm hwz))
    have := hI.uniq _ hc' _ (hmem hi) y z hyz h1 h2 hyc hzc
    rw [this] at h3
    exact h3
  · intro y N hN
    refine hI.card_nbr_le y N fun z hz => ?_
    obtain ⟨hzy, x, i, hi, hy, hz'⟩ := hN z hz
    exact ⟨hzy.symm, (x, i), hmem hi, hy, hz'⟩
  · intro y C hC
    refine le_trans (Finset.card_le_card fun c hc => ?_) (hI.deg y)
    exact Finset.mem_filter.2 ⟨P.mem_cliqueIdx.2 (hC c hc).1, (hC c hc).2⟩
  · intro j E hE
    refine P.clqLbl_card_le hI j E fun e he => ⟨?_, (hE e he).2⟩
    obtain ⟨x, i, hi, y, hy, z, hz, hyz, rfl⟩ := (hE e he).1
    exact ⟨(x, i), hmem hi, y, hy, z, hz, hyz, rfl⟩

namespace CliqueSystem

variable {P : Params} (C : CliqueSystem P)

/-- Adjacency in the graph `F` of prescribed pairs. -/
def Adj (y z : ZMod P.q) : Prop := y ≠ z ∧ ∃ x, ∃ i ∈ P.D x, y ∈ C.Lc x i ∧ z ∈ C.Lc x i

theorem adj_symm {y z : ZMod P.q} (h : C.Adj y z) : C.Adj z y := by
  obtain ⟨hne, x, i, hi, hy, hz⟩ := h
  exact ⟨hne.symm, x, i, hi, hz, hy⟩

/-- Two letters of one designated clique have circular distance less than `B`. -/
theorem cdist_lt_constB {x : P.X} {i : ZMod P.q} (hi : i ∈ P.D x) {y z : ZMod P.q}
    (hy : y ∈ C.Lc x i) (hz : z ∈ C.Lc x i) : cdist y z < constB :=
  cdist_lt_of_window (C.sub_base_lt x i hi y hy) (C.sub_base_lt x i hi z hz)

/-- Prescribed pairs have circular distance less than `B`. -/
theorem cdist_lt_of_adj {y z : ZMod P.q} (h : C.Adj y z) : cdist y z < constB := by
  obtain ⟨-, x, i, hi, hy, hz⟩ := h
  exact C.cdist_lt_constB hi hy hz

/-- The labels used inside `L_{x,i}` are exactly `D x \ {i}`. -/
theorem labels_Lc {x : P.X} {i : ZMod P.q} (hi : i ∈ P.D x) :
    ((C.Lc x i).offDiag.image fun e => C.lbl s(e.1, e.2)) = (P.D x).erase i := by
  apply Finset.eq_of_subset_of_card_le
  · intro l hl
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hl
    obtain ⟨hy, hz, hyz⟩ := Finset.mem_offDiag.1 he
    exact C.lbl_mem x i hi _ hy _ hz hyz
  · have hne : (C.Lc x i).Nonempty := by
      rw [← Finset.card_pos, C.card_Lc x i hi]
      have := P.forty_le_d x
      omega
    rw [C.card_labels x i hi _ subset_rfl hne, C.card_Lc x i hi, P.card_D_erase hi]

/-- (iii) for the label of a prescribed pair: `‖2y - lbl e‖ > 4H` for both letters `y`. -/
theorem far_two_lbl {x : P.X} {i : ZMod P.q} (hi : i ∈ P.D x) {y z : ZMod P.q}
    (hy : y ∈ C.Lc x i) (hz : z ∈ C.Lc x i) (hyz : y ≠ z) :
    4 * constH < cdist (2 * y) (C.lbl s(y, z)) ∧ 4 * constH < cdist (2 * z) (C.lbl s(y, z)) :=
  ⟨C.far_two x i hi y hy _ (C.lbl_mem x i hi y hy z hz hyz),
    C.far_two x i hi z hz _ (C.lbl_mem x i hi y hy z hz hyz)⟩

/-- Designated cliques have at most `41` letters. -/
theorem card_Lc_le {x : P.X} {i : ZMod P.q} (hi : i ∈ P.D x) : (C.Lc x i).card ≤ 41 := by
  rw [C.card_Lc x i hi]
  exact P.d_le_41 x

end CliqueSystem

end Conjectures.Mathoverflow.KriesellDegreeTwo
