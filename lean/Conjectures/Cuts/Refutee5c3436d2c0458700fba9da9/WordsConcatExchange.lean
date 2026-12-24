import Conjectures.Cuts.Refutee5c3436d2c0458700fba9da9.WordFamily

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Luo–Wu, arXiv:2612.38255 (2026).
-/

/-!
# Kriesell degree-two counterexample: the combinatorial engine of Lemma 4.3

This file contains the parts of Lemma 4.3 of Luo–Wu (arXiv:2612.38255) that do not depend
on the label data.

* `adjPairs_append`, `count_adjPairs_flatten`, `mem_adjPairs_flatten`, `covered_flatten`:
  the adjacent pairs of a concatenation of blocks are the internal pairs of the blocks and
  one pair at each junction.
* `Exch`, `Exch.exists_step`, `Exch.exists_good`: the exchange argument.  If a junction is
  bad, an exchange of two ordinary slots of the same bin strictly lowers the number of bad
  junctions (`Exch.badSet`).  Thus an arrangement with the minimum number has none.
* `pt`, `rsgn`, `rrad`, `cdist_pt_le`, `cdist_pt_opp`, `pt_inj`, `pres_sign_rad`: signed
  radii around the centre of a label.  The two letters of a prescribed pair have equal signs.
* `Jlo`, `Jhi`, `nb`, `binOf`, `lo`, `hi`, `binOrd`, `card_binOrd_ge`: the bins of `𝒥` and
  the bound `79 K ≤ 100 · #(ordinary blocks)` for each bin.
* `Item`, `realize`, `binSlots`, `binSlots_spec`: the blocks of a label and the sign layout
  of a bin (one or two ordinary slots before each special block).
* `jgeo`, `exists_bin_arrangement`: the blocks of a bin can be arranged so that each
  junction has distinct letters, is not a prescribed pair, and has circular distance less
  than `H`.
-/

namespace Conjectures.Mathoverflow.KriesellDegreeTwo

namespace ConcatCore

/-! ### Adjacent pairs of concatenations -/

section Lists

variable {α : Type*}

theorem adjPairs_cons_cons (a b : α) (l : List α) :
    adjPairs (a :: b :: l) = s(a, b) :: adjPairs (b :: l) := rfl

theorem adjPairs_singleton (a : α) : adjPairs [a] = [] := rfl

theorem adjPairs_append {l₁ l₂ : List α} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    adjPairs (l₁ ++ l₂) = adjPairs l₁ ++ s(l₁.getLast h₁, l₂.head h₂) :: adjPairs l₂ := by
  induction l₁ with
  | nil => exact absurd rfl h₁
  | cons a t ih =>
    cases t with
    | nil =>
      obtain ⟨b, m, rfl⟩ := List.exists_cons_of_ne_nil h₂
      rfl
    | cons b t =>
      have ih' := ih (List.cons_ne_nil b t)
      simp only [List.cons_append] at ih' ⊢
      rw [adjPairs_cons_cons, ih', adjPairs_cons_cons, List.getLast_cons_cons]
      rfl

/-- Junction relation between consecutive blocks, phrased through a predicate on pairs. -/
def JRel (Q : Sym2 α → Prop) (b c : List α) : Prop :=
  ∀ x ∈ b.getLast?, ∀ y ∈ c.head?, Q s(x, y)

theorem mem_adjPairs_flatten {Q : Sym2 α → Prop} {e : Sym2 α} :
    ∀ {bs : List (List α)}, (∀ b ∈ bs, b ≠ []) → bs.IsChain (JRel Q) →
      e ∈ adjPairs bs.flatten → (∃ b ∈ bs, e ∈ adjPairs b) ∨ Q e
  | [], _, _, he => by simp [adjPairs] at he
  | [b], _, _, he => Or.inl ⟨b, by simp, by simpa using he⟩
  | b :: c :: rest, hne, hch, he => by
    have hb : b ≠ [] := hne b (by simp)
    have hc : c ≠ [] := hne c (by simp)
    have hF : (c :: rest).flatten ≠ [] := by simp [hc]
    rw [List.flatten_cons, adjPairs_append hb hF] at he
    rcases List.mem_append.1 he with h | h
    · exact Or.inl ⟨b, by simp, h⟩
    rcases List.mem_cons.1 h with h | h
    · right
      rw [List.isChain_cons_cons] at hch
      have hhead : (c :: rest).flatten.head hF = c.head hc := by
        simp only [List.flatten_cons]
        exact List.head_append_of_ne_nil hc
      rw [h, hhead]
      exact hch.1 _ (List.getLast?_eq_some_getLast hb) _ (List.head?_eq_some_head hc)
    · rcases mem_adjPairs_flatten (fun x hx => hne x (List.mem_cons_of_mem _ hx))
        (List.isChain_cons_cons.1 hch).2 h with ⟨d, hd, hed⟩ | hq
      · exact Or.inl ⟨d, List.mem_cons_of_mem _ hd, hed⟩
      · exact Or.inr hq

variable [DecidableEq α]

theorem count_adjPairs_flatten {e : Sym2 α} :
    ∀ {bs : List (List α)}, (∀ b ∈ bs, b ≠ []) → bs.IsChain (JRel (· ≠ e)) →
      (adjPairs bs.flatten).count e = (bs.map fun b => (adjPairs b).count e).sum
  | [], _, _ => by simp [adjPairs]
  | [b], _, _ => by simp
  | b :: c :: rest, hne, hch => by
    have hb : b ≠ [] := hne b (by simp)
    have hc : c ≠ [] := hne c (by simp)
    have hF : (c :: rest).flatten ≠ [] := by simp [hc]
    rw [List.flatten_cons, adjPairs_append hb hF, List.count_append, List.count_cons,
      List.map_cons, List.sum_cons,
      count_adjPairs_flatten (fun x hx => hne x (List.mem_cons_of_mem _ hx))
        (List.isChain_cons_cons.1 hch).2]
    have hhead : (c :: rest).flatten.head hF = c.head hc := by
      simp only [List.flatten_cons]
      exact List.head_append_of_ne_nil hc
    rw [List.isChain_cons_cons] at hch
    have hne' : s(b.getLast hb, (c :: rest).flatten.head hF) ≠ e := by
      rw [hhead]
      exact hch.1 _ (List.getLast?_eq_some_getLast hb) _ (List.head?_eq_some_head hc)
    simpa using hne'

end Lists

/-! ### Covering positions by good adjacent pairs -/

section Covered

variable {α : Type*}

/-- Every position of `w` lies in an adjacent pair satisfying `Q`. -/
def Covered (Q : Sym2 α → Prop) (w : List α) : Prop :=
  ∀ s (hs : s < w.length), ∃ s', ∃ hs' : s' < w.length, (s' + 1 = s ∨ s + 1 = s') ∧
    Q s(w[s], w[s'])

theorem Covered.append {Q : Sym2 α → Prop} {l₁ l₂ : List α} (h₁ : Covered Q l₁)
    (h₂ : Covered Q l₂) : Covered Q (l₁ ++ l₂) := by
  intro s hs
  by_cases hs1 : s < l₁.length
  · obtain ⟨s', hs', hadj, hq⟩ := h₁ s hs1
    refine ⟨s', by simp; omega, hadj, ?_⟩
    rw [List.getElem_append_left hs1, List.getElem_append_left hs']
    exact hq
  · have hs2 : s - l₁.length < l₂.length := by simp at hs; omega
    obtain ⟨s', hs', hadj, hq⟩ := h₂ (s - l₁.length) hs2
    refine ⟨s' + l₁.length, by simp; omega, by omega, ?_⟩
    rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    simpa using hq

theorem covered_nil (Q : Sym2 α → Prop) : Covered Q [] := fun s hs => by simp at hs

theorem covered_flatten {Q : Sym2 α → Prop} :
    ∀ {bs : List (List α)}, (∀ b ∈ bs, Covered Q b) → Covered Q bs.flatten
  | [], _ => covered_nil Q
  | b :: rest, h => by
    rw [List.flatten_cons]
    exact (h b (by simp)).append (covered_flatten fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem covered_pair {Q : Sym2 α → Prop} {x y : α} (h : Q s(x, y)) : Covered Q [x, y] := by
  intro s hs
  simp only [List.length_cons, List.length_nil] at hs
  rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
  · exact ⟨1, by simp, Or.inr rfl, by simpa using h⟩
  · exact ⟨0, by simp, Or.inl rfl, by simpa [Sym2.eq_swap] using h⟩

theorem covered_four {Q : Sym2 α → Prop} {a b c d : α} (h₁ : Q s(a, b)) (h₂ : Q s(c, d)) :
    Covered Q [a, b, c, d] := by
  have := (covered_pair h₁).append (covered_pair h₂)
  simpa using this

end Covered

/-! ### The exchange argument of Lemma 4.3

`n` slots carry items; special slots are fixed, ordinary slots may exchange their items.
`real it o` is the block of item `it` placed in a slot of orientation `o`.  A junction is
*bad* when the last letter of the left block and the first letter of the right block are
`forb`-related.  The data below are exactly the hypotheses of the exchange step. -/

section Exchange

/-- A junction between two blocks is bad for `forb`. -/
def BadJ {α : Type*} (forb : α → α → Prop) (b c : List α) : Prop :=
  ∃ x ∈ b.getLast?, ∃ y ∈ c.head?, forb x y

/-- Hypotheses of the exchange argument. -/
structure Exch (α ι : Type*) (n : ℕ) where
  /-- The item initially in each slot. -/
  itm : Fin n → ι
  /-- The orientation demanded by each slot. -/
  orient : Fin n → Bool
  /-- Special (fixed) slots. -/
  spec : Fin n → Bool
  /-- The block of an item in a given orientation. -/
  real : ι → Bool → List α
  /-- The letters of an ordinary item. -/
  lets : ι → Finset α
  /-- The forbidden relation at a junction. -/
  forb : α → α → Prop
  /-- Forbidden partners of a letter. -/
  forbSet : α → Finset α
  /-- The bound `D*`. -/
  Dst : ℕ
  forb_symm : ∀ x y, forb x y → forb y x
  mem_forbSet : ∀ x y, forb x y → y ∈ forbSet x
  card_forbSet : ∀ x, (forbSet x).card ≤ Dst
  card_lets : ∀ u, spec u = false → (lets (itm u)).card ≤ 2
  head_mem : ∀ u o, spec u = false → ∀ x ∈ (real (itm u) o).head?, x ∈ lets (itm u)
  last_mem : ∀ u o, spec u = false → ∀ x ∈ (real (itm u) o).getLast?, x ∈ lets (itm u)
  disj : ∀ u v, spec u = false → spec v = false → u ≠ v →
    Disjoint (lets (itm u)) (lets (itm v))
  no_two_spec : ∀ t (h : t + 1 < n), spec ⟨t, by omega⟩ = false ∨ spec ⟨t + 1, h⟩ = false
  count : 3 + 2 * (Finset.univ.filter fun t => spec t = true).card + 6 * Dst <
    (Finset.univ.filter fun t => spec t = false).card

namespace Exch

variable {α ι : Type*} {n : ℕ} (E : Exch α ι n)

/-- The block in slot `t` under the arrangement `σ`. -/
def blk (σ : Equiv.Perm (Fin n)) (t : Fin n) : List α := E.real (E.itm (σ t)) (E.orient t)

/-- Admissible arrangements: special slots are fixed, ordinary slots stay ordinary. -/
def Adm (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ t, (E.spec t = true → σ t = t) ∧ (E.spec t = false → E.spec (σ t) = false)

/-- The junction after slot `t` is bad. -/
def Bad (σ : Equiv.Perm (Fin n)) (t : ℕ) : Prop :=
  ∃ h : t + 1 < n, BadJ E.forb (E.blk σ ⟨t, by omega⟩) (E.blk σ ⟨t + 1, h⟩)

/-- The set of bad junctions. -/
noncomputable def badSet (σ : Equiv.Perm (Fin n)) : Finset ℕ := by
  classical exact (Finset.range n).filter (E.Bad σ)

theorem mem_badSet {σ : Equiv.Perm (Fin n)} {t : ℕ} : t ∈ E.badSet σ ↔ E.Bad σ t := by
  classical
  unfold badSet
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨by obtain ⟨h1, -⟩ := h; omega, h⟩⟩

/-- At most `|A|` slots carry letters meeting `A`, when the letter sets are disjoint. -/
theorem card_meet_le {β : Type*} [DecidableEq α] (S : Finset β) (L : β → Finset α)
    (hdisj : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (L a) (L b)) (A : Finset α) :
    (S.filter fun k => (L k ∩ A).Nonempty).card ≤ A.card := by
  classical
  set S' := S.filter fun k => (L k ∩ A).Nonempty
  calc S'.card = ∑ _k ∈ S', 1 := by simp
    _ ≤ ∑ k ∈ S', (L k ∩ A).card := by
        refine Finset.sum_le_sum fun k hk => ?_
        exact Finset.card_pos.2 (Finset.mem_filter.1 hk).2
    _ = (S'.biUnion fun k => L k ∩ A).card := by
        rw [Finset.card_biUnion]
        intro a ha b hb hab
        exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
          (hdisj a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1 hab)
    _ ≤ A.card := Finset.card_le_card (Finset.biUnion_subset.2 fun _ _ => Finset.inter_subset_right)

/-- Slots adjacent to a given slot: at most two. -/
theorem card_nbr_le (u : Fin n) :
    (Finset.univ.filter fun k : Fin n => k.val + 1 = u.val ∨ u.val + 1 = k.val).card ≤ 2 := by
  classical
  calc _ ≤ ({u.val - 1, u.val + 1} : Finset ℕ).card := by
        refine Finset.card_le_card_of_injOn (fun k => k.val) (fun k hk => ?_)
          (fun a _ b _ h => Fin.ext h)
        have hk := (Finset.mem_filter.1 (Finset.mem_coe.1 hk)).2
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        omega
    _ ≤ 2 := Finset.card_le_two

theorem card_toFinset_le_one {β : Type*} (o : Option β) : o.toFinset.card ≤ 1 := by
  cases o <;> simp

variable [DecidableEq α]

/-- One exchange strictly lowers the number of bad junctions. -/
theorem exists_step {σ : Equiv.Perm (Fin n)} (hσ : E.Adm σ) {t : ℕ} (ht : E.Bad σ t) :
    ∃ σ', E.Adm σ' ∧ (E.badSet σ').card < (E.badSet σ).card := by
  classical
  have h1 : t + 1 < n := ht.1
  -- the ordinary side `j` of the bad junction
  obtain ⟨j, hj, hjt⟩ : ∃ j : Fin n, E.spec j = false ∧ (j.val = t ∨ j.val = t + 1) := by
    rcases E.no_two_spec t h1 with h | h
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨_, h, Or.inr rfl⟩
  have hσj : E.spec (σ j) = false := (hσ j).2 hj
  -- letters next to `j`
  let NL : Finset α := if h : 0 < j.val then
    (E.blk σ ⟨j.val - 1, by omega⟩).getLast?.toFinset else ∅
  let NR : Finset α := if h : j.val + 1 < n then
    (E.blk σ ⟨j.val + 1, h⟩).head?.toFinset else ∅
  let NJ : Finset α := (NL ∪ NR).biUnion E.forbSet
  let Fj : Finset α := (E.lets (E.itm (σ j))).biUnion E.forbSet
  have hNL : NL.card ≤ 1 := by
    simp only [NL]; split
    · exact card_toFinset_le_one _
    · simp
  have hNR : NR.card ≤ 1 := by
    simp only [NR]; split
    · exact card_toFinset_le_one _
    · simp
  have hNJ : NJ.card ≤ 2 * E.Dst := by
    calc NJ.card ≤ ∑ x ∈ NL ∪ NR, (E.forbSet x).card := Finset.card_biUnion_le
      _ ≤ (NL ∪ NR).card * E.Dst := Finset.sum_le_card_nsmul _ _ _ fun x _ => E.card_forbSet x
      _ ≤ 2 * E.Dst := by
          have := Finset.card_union_le NL NR
          exact Nat.mul_le_mul_right _ (by omega)
  have hFj : Fj.card ≤ 2 * E.Dst := by
    calc Fj.card ≤ ∑ x ∈ E.lets (E.itm (σ j)), (E.forbSet x).card := Finset.card_biUnion_le
      _ ≤ (E.lets (E.itm (σ j))).card * E.Dst :=
          Finset.sum_le_card_nsmul _ _ _ fun x _ => E.card_forbSet x
      _ ≤ 2 * E.Dst := Nat.mul_le_mul_right _ (E.card_lets _ hσj)
  -- excluded candidates
  let Ord : Finset (Fin n) := Finset.univ.filter fun k => E.spec k = false
  let Spc : Finset (Fin n) := Finset.univ.filter fun k => E.spec k = true
  let nbr : Fin n → Finset (Fin n) := fun u =>
    Finset.univ.filter fun k : Fin n => k.val + 1 = u.val ∨ u.val + 1 = k.val
  let X1 : Finset (Fin n) := Finset.univ.filter fun k : Fin n =>
    k.val + 1 = j.val ∨ k = j ∨ j.val + 1 = k.val
  let X2 : Finset (Fin n) := Spc.biUnion nbr
  let X3 : Finset (Fin n) := Ord.filter fun k => (E.lets (E.itm (σ k)) ∩ NJ).Nonempty
  let M4 : Finset (Fin n) := Ord.filter fun k => (E.lets (E.itm (σ k)) ∩ Fj).Nonempty
  let X4 : Finset (Fin n) := M4.biUnion nbr
  have hdisjσ : ∀ a ∈ Ord, ∀ b ∈ Ord, a ≠ b →
      Disjoint (E.lets (E.itm (σ a))) (E.lets (E.itm (σ b))) := by
    intro a ha b hb hab
    exact E.disj _ _ ((hσ a).2 (Finset.mem_filter.1 ha).2) ((hσ b).2 (Finset.mem_filter.1 hb).2)
      (fun h => hab (σ.injective h))
  have hX1 : X1.card ≤ 3 := by
    calc _ ≤ ({j.val - 1, j.val, j.val + 1} : Finset ℕ).card := by
          refine Finset.card_le_card_of_injOn (fun k => k.val) (fun k hk => ?_)
            (fun a _ b _ h => Fin.ext h)
          have hk := (Finset.mem_filter.1 (Finset.mem_coe.1 hk)).2
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff]
          rcases hk with hk | rfl | hk
          · omega
          · simp
          · omega
      _ ≤ 3 := Finset.card_le_three
  have hX2 : X2.card ≤ 2 * Spc.card := by
    calc X2.card ≤ ∑ u ∈ Spc, (nbr u).card := Finset.card_biUnion_le
      _ ≤ Spc.card * 2 := Finset.sum_le_card_nsmul _ _ _ fun u _ => card_nbr_le u
      _ = 2 * Spc.card := Nat.mul_comm _ _
  have hX3 : X3.card ≤ 2 * E.Dst := (card_meet_le Ord _ hdisjσ NJ).trans hNJ
  have hX4 : X4.card ≤ 4 * E.Dst := by
    calc X4.card ≤ ∑ u ∈ M4, (nbr u).card := Finset.card_biUnion_le
      _ ≤ M4.card * 2 := Finset.sum_le_card_nsmul _ _ _ fun u _ => card_nbr_le u
      _ ≤ (2 * E.Dst) * 2 := Nat.mul_le_mul_right _ ((card_meet_le Ord _ hdisjσ Fj).trans hFj)
      _ = 4 * E.Dst := by ring
  have hlt : (X1 ∪ X2 ∪ X3 ∪ X4).card < Ord.card := by
    have h := E.count
    have hu : (X1 ∪ X2 ∪ X3 ∪ X4).card ≤ X1.card + X2.card + X3.card + X4.card := by
      refine (Finset.card_union_le _ _).trans ?_
      refine Nat.add_le_add_right ((Finset.card_union_le _ _).trans ?_) _
      exact Nat.add_le_add_right (Finset.card_union_le _ _) _
    simp only [Ord, Spc] at *
    omega
  obtain ⟨k, hkO, hkX⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hk : E.spec k = false := (Finset.mem_filter.1 hkO).2
  have hσk : E.spec (σ k) = false := (hσ k).2 hk
  simp only [Finset.mem_union, not_or] at hkX
  obtain ⟨⟨⟨hk1, hk2⟩, hk3⟩, hk4⟩ := hkX
  have hk1' : ¬ (k.val + 1 = j.val ∨ k = j ∨ j.val + 1 = k.val) := by
    simpa [X1] using hk1
  have hkj : k ≠ j := fun h => hk1' (Or.inr (Or.inl h))
  have hk2' : ∀ u, E.spec u = true → ¬ (k.val + 1 = u.val ∨ u.val + 1 = k.val) := by
    intro u hu hku
    exact hk2 (Finset.mem_biUnion.2 ⟨u, by simp [Spc, hu], by simp [nbr, hku]⟩)
  have hk3' : ¬ (E.lets (E.itm (σ k)) ∩ NJ).Nonempty := by
    intro h; exact hk3 (Finset.mem_filter.2 ⟨hkO, h⟩)
  have hk4' : ∀ u, E.spec u = false → (E.lets (E.itm (σ u)) ∩ Fj).Nonempty →
      ¬ (k.val + 1 = u.val ∨ u.val + 1 = k.val) := by
    intro u hu hm hku
    exact hk4 (Finset.mem_biUnion.2 ⟨u, by simp [M4, Ord, hu, hm], by simp [nbr, hku]⟩)
  -- the exchange
  let τ := Equiv.swap j k
  refine ⟨σ * τ, ?_, ?_⟩
  · intro u
    have hτ : ∀ u, E.spec (τ u) = E.spec u := by
      intro u
      rcases eq_or_ne u j with rfl | huj
      · simp [τ, hk, hj]
      rcases eq_or_ne u k with rfl | huk
      · simp [τ, hk, hj]
      simp [τ, Equiv.swap_apply_of_ne_of_ne huj huk]
    refine ⟨fun hu => ?_, fun hu => ?_⟩
    · have huj : u ≠ j := by rintro rfl; simp [hj] at hu
      have huk : u ≠ k := by rintro rfl; simp [hk] at hu
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, τ,
        Equiv.swap_apply_of_ne_of_ne huj huk]
      exact (hσ u).1 hu
    · simp only [Equiv.Perm.coe_mul, Function.comp_apply]
      exact (hσ _).2 (by rw [hτ]; exact hu)
  -- blocks after the exchange
  have hblk_other : ∀ u, u ≠ j → u ≠ k → E.blk (σ * τ) u = E.blk σ u := by
    intro u huj huk
    simp [blk, τ, Equiv.swap_apply_of_ne_of_ne huj huk]
  have hblk_j : E.blk (σ * τ) j = E.real (E.itm (σ k)) (E.orient j) := by simp [blk, τ]
  have hblk_k : E.blk (σ * τ) k = E.real (E.itm (σ j)) (E.orient k) := by simp [blk, τ]
  -- the four junctions at `j` and `k` are good
  have hgood : ∀ t', t' = j.val ∨ t' + 1 = j.val ∨ t' = k.val ∨ t' + 1 = k.val →
      ¬ E.Bad (σ * τ) t' := by
    rintro t' ht' ⟨h', x, hx, y, hy, hxy⟩
    rcases ht' with ht' | ht' | ht' | ht'
    · -- junction `(j, j + 1)`
      have hj1 : j.val + 1 < n := by omega
      have e1 : (⟨t', by omega⟩ : Fin n) = j := Fin.ext ht'
      have hu : (⟨t' + 1, h'⟩ : Fin n) ≠ j := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      have hu' : (⟨t' + 1, h'⟩ : Fin n) ≠ k := fun h => by
        have := congrArg Fin.val h; simp at this; exact hk1' (Or.inr (Or.inr (by omega)))
      rw [e1, hblk_j] at hx
      rw [hblk_other _ hu hu'] at hy
      have hxL : x ∈ E.lets (E.itm (σ k)) := E.last_mem _ _ hσk x hx
      have hyN : y ∈ NR := by
        simp only [NR, hj1, ↓reduceDIte]
        have e2 : (⟨t' + 1, h'⟩ : Fin n) = ⟨j.val + 1, hj1⟩ := Fin.ext (by simp [ht'])
        rw [e2] at hy
        exact Option.mem_toFinset.2 hy
      exact hk3' ⟨x, Finset.mem_inter.2 ⟨hxL, Finset.mem_biUnion.2
        ⟨y, Finset.mem_union_right _ hyN, E.mem_forbSet _ _ (E.forb_symm _ _ hxy)⟩⟩⟩
    · -- junction `(j - 1, j)`
      have hj0 : 0 < j.val := by omega
      have e1 : (⟨t' + 1, h'⟩ : Fin n) = j := Fin.ext ht'
      have hu : (⟨t', by omega⟩ : Fin n) ≠ j := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      have hu' : (⟨t', by omega⟩ : Fin n) ≠ k := fun h => by
        have := congrArg Fin.val h; simp at this; exact hk1' (Or.inl (by omega))
      rw [e1, hblk_j] at hy
      rw [hblk_other _ hu hu'] at hx
      have hyL : y ∈ E.lets (E.itm (σ k)) := E.head_mem _ _ hσk y hy
      have hxN : x ∈ NL := by
        simp only [NL, hj0, ↓reduceDIte]
        have e2 : (⟨t', by omega⟩ : Fin n) = ⟨j.val - 1, by omega⟩ := Fin.ext (by simp; omega)
        rw [e2] at hx
        exact Option.mem_toFinset.2 hx
      exact hk3' ⟨y, Finset.mem_inter.2 ⟨hyL, Finset.mem_biUnion.2
        ⟨x, Finset.mem_union_left _ hxN, E.mem_forbSet _ _ hxy⟩⟩⟩
    · -- junction `(k, k + 1)`
      have e1 : (⟨t', by omega⟩ : Fin n) = k := Fin.ext ht'
      set u : Fin n := ⟨t' + 1, h'⟩ with hu_def
      have hu : u ≠ j := fun h => by
        have := congrArg Fin.val h; simp [u] at this; exact hk1' (Or.inl (by omega))
      have hu' : u ≠ k := fun h => by
        have := congrArg Fin.val h; simp [u] at this; omega
      have huo : E.spec u = false := by
        cases hsu : E.spec u
        · rfl
        · exact absurd (Or.inl (by simp [u]; omega)) (hk2' u hsu)
      rw [e1, hblk_k] at hx
      rw [hblk_other _ hu hu'] at hy
      have hxL : x ∈ E.lets (E.itm (σ j)) := E.last_mem _ _ hσj x hx
      have hyL : y ∈ E.lets (E.itm (σ u)) := E.head_mem _ _ ((hσ u).2 huo) y hy
      exact hk4' u huo ⟨y, Finset.mem_inter.2 ⟨hyL, Finset.mem_biUnion.2
        ⟨x, hxL, E.mem_forbSet _ _ hxy⟩⟩⟩ (Or.inl (by simp [u]; omega))
    · -- junction `(k - 1, k)`
      have e1 : (⟨t' + 1, h'⟩ : Fin n) = k := Fin.ext ht'
      set u : Fin n := ⟨t', by omega⟩ with hu_def
      have hu : u ≠ j := fun h => by
        have := congrArg Fin.val h; simp [u] at this; exact hk1' (Or.inr (Or.inr (by omega)))
      have hu' : u ≠ k := fun h => by
        have := congrArg Fin.val h; simp [u] at this; omega
      have huo : E.spec u = false := by
        cases hsu : E.spec u
        · rfl
        · exact absurd (Or.inr (by simp [u]; omega)) (hk2' u hsu)
      rw [e1, hblk_k] at hy
      rw [hblk_other _ hu hu'] at hx
      have hyL : y ∈ E.lets (E.itm (σ j)) := E.head_mem _ _ hσj y hy
      have hxL : x ∈ E.lets (E.itm (σ u)) := E.last_mem _ _ ((hσ u).2 huo) x hx
      exact hk4' u huo ⟨x, Finset.mem_inter.2 ⟨hxL, Finset.mem_biUnion.2
        ⟨y, hyL, E.mem_forbSet _ _ (E.forb_symm _ _ hxy)⟩⟩⟩ (Or.inr (by simp [u]; omega))
  -- all other junctions are unchanged
  have hsub : E.badSet (σ * τ) ⊆ (E.badSet σ).erase t := by
    intro t' ht'
    rw [mem_badSet] at ht'
    by_cases hc : t' = j.val ∨ t' + 1 = j.val ∨ t' = k.val ∨ t' + 1 = k.val
    · exact absurd ht' (hgood t' hc)
    simp only [not_or] at hc
    obtain ⟨h', hb⟩ := ht'
    have hA : (⟨t', by omega⟩ : Fin n) ≠ j := fun h => hc.1 (by rw [← h])
    have hA' : (⟨t', by omega⟩ : Fin n) ≠ k := fun h => hc.2.2.1 (by rw [← h])
    have hB : (⟨t' + 1, h'⟩ : Fin n) ≠ j := fun h => hc.2.1 (by rw [← h])
    have hB' : (⟨t' + 1, h'⟩ : Fin n) ≠ k := fun h => hc.2.2.2 (by rw [← h])
    rw [hblk_other _ hA hA', hblk_other _ hB hB'] at hb
    refine Finset.mem_erase.2 ⟨fun h => ?_, (E.mem_badSet).2 ⟨h', hb⟩⟩
    subst h
    rcases hjt with h | h
    · exact hc.1 h.symm
    · exact hc.2.1 h.symm
  have htmem : t ∈ E.badSet σ := (E.mem_badSet).2 ht
  calc (E.badSet (σ * τ)).card ≤ ((E.badSet σ).erase t).card := Finset.card_le_card hsub
    _ < (E.badSet σ).card := Finset.card_erase_lt_of_mem htmem

/-- **Exchange lemma.**  Some admissible arrangement has no bad junction. -/
theorem exists_good : ∃ σ : Equiv.Perm (Fin n), E.Adm σ ∧
    ∀ t (h : t + 1 < n), ¬ BadJ E.forb (E.blk σ ⟨t, by omega⟩) (E.blk σ ⟨t + 1, h⟩) := by
  classical
  obtain ⟨σ, hσ, hmin⟩ := Finset.exists_min_image (Finset.univ.filter E.Adm)
    (fun σ => (E.badSet σ).card) ⟨1, by simp [Adm]⟩
  have hσ' : E.Adm σ := (Finset.mem_filter.1 hσ).2
  refine ⟨σ, hσ', fun t h hb => ?_⟩
  obtain ⟨σ', hσ'', hlt⟩ := E.exists_step hσ' ⟨h, hb⟩
  have := hmin σ' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hσ''⟩)
  omega

end Exch

end Exchange

/-! ### Signed radii around a centre

For a centre `c` every letter is `c + a` (sign `true`) or `c - a` (sign `false`) with a
radius `a ≤ q / 2`.  Distances between letters of equal sign are bounded by the difference
of their radii. -/

section Radii

variable {q : ℕ}

/-- The letter `c + a` (sign `true`) or `c - a` (sign `false`). -/
def pt (c : ZMod q) : Bool → ℕ → ZMod q
  | true, a => c + a
  | false, a => c - a

@[simp] theorem pt_true (c : ZMod q) (a : ℕ) : pt c true a = c + a := rfl

@[simp] theorem pt_false (c : ZMod q) (a : ℕ) : pt c false a = c - a := rfl

/-- The sign of `y` around `c`. -/
def rsgn (c y : ZMod q) : Bool := decide ((y - c).val ≤ q / 2)

/-- The radius of `y` around `c`. -/
def rrad (c y : ZMod q) : ℕ := if (y - c).val ≤ q / 2 then (y - c).val else q - (y - c).val

theorem cnorm_natCast_le (x : ℕ) : cnorm (x : ZMod q) ≤ x :=
  (cnorm_le_val _).trans (by rw [ZMod.val_natCast]; exact Nat.mod_le _ _)

theorem cnorm_natCast_sub_le (a b : ℕ) :
    cnorm ((a : ZMod q) - (b : ZMod q)) ≤ (a - b) + (b - a) := by
  rcases le_total b a with h | h
  · rw [← Nat.cast_sub h]
    exact (cnorm_natCast_le _).trans (by omega)
  · rw [← neg_sub, cnorm_neg, ← Nat.cast_sub h]
    exact (cnorm_natCast_le _).trans (by omega)

theorem pt_sub_pt_true (c : ZMod q) (a b : ℕ) :
    pt c true a - pt c true b = (a : ZMod q) - (b : ZMod q) := by
  simp only [pt_true]
  ring

theorem pt_sub_pt_false (c : ZMod q) (a b : ℕ) :
    pt c false a - pt c false b = (b : ZMod q) - (a : ZMod q) := by
  simp only [pt_false]
  ring

/-- Letters of equal sign are at most the difference of their radii apart. -/
theorem cdist_pt_le (c : ZMod q) (ε : Bool) (a b : ℕ) :
    cdist (pt c ε a) (pt c ε b) ≤ (a - b) + (b - a) := by
  unfold cdist
  cases ε
  · rw [pt_sub_pt_false]
    exact (cnorm_natCast_sub_le b a).trans (by omega)
  · rw [pt_sub_pt_true]
    exact cnorm_natCast_sub_le a b

variable [NeZero q]


theorem pt_rsgn_rrad (c y : ZMod q) : pt c (rsgn c y) (rrad c y) = y := by
  unfold rsgn rrad
  by_cases h : (y - c).val ≤ q / 2
  · simp only [h, decide_true, ↓reduceIte, pt_true, ZMod.natCast_zmod_val]
    ring
  · simp only [h, decide_false, ↓reduceIte, pt_false]
    rw [Nat.cast_sub (ZMod.val_lt _).le, ZMod.natCast_self, ZMod.natCast_zmod_val]
    ring

theorem two_mul_rrad_lt (hq : q % 2 = 1) (c y : ZMod q) : 2 * rrad c y < q := by
  have := ZMod.val_lt (y - c)
  unfold rrad
  split <;> omega

theorem cnorm_natCast {x : ℕ} (hx : x < q) : cnorm (x : ZMod q) = min x (q - x) := by
  unfold cnorm
  rw [ZMod.neg_val, ZMod.val_natCast_of_lt hx]
  by_cases h0 : x = 0
  · subst h0
    simp
  · have hne : (x : ZMod q) ≠ 0 := by
      intro h
      have := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt hx, ZMod.val_zero] at this
      exact h0 this
    simp [hne]

theorem cnorm_natCast_sub {a b : ℕ} (ha : a < q) (hb : b < q) :
    cnorm ((a : ZMod q) - (b : ZMod q)) = min ((a - b) + (b - a)) (q - ((a - b) + (b - a))) := by
  rcases le_total b a with h | h
  · rw [← Nat.cast_sub h, cnorm_natCast (by omega)]
    congr 2 <;> omega
  · rw [← neg_sub, cnorm_neg, ← Nat.cast_sub h, cnorm_natCast (by omega)]
    congr 2 <;> omega

theorem cdist_pt_eq (c : ZMod q) (ε : Bool) {a b : ℕ} (ha : a < q) (hb : b < q) :
    cdist (pt c ε a) (pt c ε b) = min ((a - b) + (b - a)) (q - ((a - b) + (b - a))) := by
  unfold cdist
  cases ε
  · rw [pt_sub_pt_false, cnorm_natCast_sub hb ha]
    rw [Nat.add_comm (b - a) (a - b)]
  · rw [pt_sub_pt_true]
    exact cnorm_natCast_sub ha hb

/-- Letters of opposite sign. -/
theorem cdist_pt_opp (c : ZMod q) {a b : ℕ} (hab : a + b < q) :
    cdist (pt c true a) (pt c false b) = min (a + b) (q - (a + b)) := by
  unfold cdist
  have : pt c true a - pt c false b = ((a + b : ℕ) : ZMod q) := by
    simp only [pt_true, pt_false]
    push_cast
    ring
  rw [this, cnorm_natCast hab]

theorem rsgn_rrad_pt {c : ZMod q} {ε : Bool} {a : ℕ} (h1 : 1 ≤ a) (h2 : 2 * a < q) :
    rsgn c (pt c ε a) = ε ∧ rrad c (pt c ε a) = a := by
  have hq : a < q := by omega
  cases ε
  · have hne : (a : ZMod q) ≠ 0 := by
      intro h
      have := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt hq, ZMod.val_zero] at this
      omega
    have hv : (pt c false a - c).val = q - a := by
      have : pt c false a - c = -(a : ZMod q) := by simp only [pt_false]; ring
      rw [this, ZMod.neg_val, ZMod.val_natCast_of_lt hq]
      simp [hne]
    unfold rsgn rrad
    rw [hv]
    have h3 : ¬ q - a ≤ q / 2 := by omega
    simp only [h3, decide_false, ↓reduceIte, true_and]
    omega
  · have hv : (pt c true a - c).val = a := by
      simp only [pt_true, add_sub_cancel_left]
      exact ZMod.val_natCast_of_lt hq
    unfold rsgn rrad
    rw [hv]
    have h3 : a ≤ q / 2 := by omega
    simp [h3]

/-- Radii and signs are unique. -/
theorem pt_inj {c : ZMod q} {ε ε' : Bool} {a b : ℕ} (ha1 : 1 ≤ a) (ha2 : 2 * a < q)
    (hb1 : 1 ≤ b) (hb2 : 2 * b < q) (h : pt c ε a = pt c ε' b) : ε = ε' ∧ a = b := by
  have h1 := rsgn_rrad_pt (c := c) (ε := ε) ha1 ha2
  have h2 := rsgn_rrad_pt (c := c) (ε := ε') hb1 hb2
  rw [h] at h1
  exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩

/-- The circular norm of `2 (y - c)` in terms of the radius of `y`. -/
theorem cnorm_two_mul_sub (hq : q % 2 = 1) (c y : ZMod q) :
    cnorm (2 * (y - c)) = min (2 * rrad c y) (q - 2 * rrad c y) := by
  have hlt := two_mul_rrad_lt hq c y
  have key : ∀ ε : Bool, cnorm (2 * (pt c ε (rrad c y) - c)) =
      min (2 * rrad c y) (q - 2 * rrad c y) := by
    intro ε
    cases ε
    · have : 2 * (pt c false (rrad c y) - c) = -(((2 * rrad c y : ℕ)) : ZMod q) := by
        simp only [pt_false]
        push_cast
        ring
      rw [this, cnorm_neg, cnorm_natCast hlt]
    · have : 2 * (pt c true (rrad c y) - c) = (((2 * rrad c y : ℕ)) : ZMod q) := by
        simp only [pt_true]
        push_cast
        ring
      rw [this, cnorm_natCast hlt]
  have := key (rsgn c y)
  rwa [pt_rsgn_rrad] at this

/-- Letters of a prescribed pair have equal signs and close radii (Lemma 4.3). -/
theorem pres_sign_rad (hq : q % 2 = 1) {c y y' : ZMod q} {M B : ℕ} (hBM : B ≤ M)
    (hy : M < cnorm (2 * (y - c))) (hy' : M < cnorm (2 * (y' - c))) (hc : cdist y y' < B) :
    rsgn c y = rsgn c y' ∧ (rrad c y - rrad c y') + (rrad c y' - rrad c y) < B := by
  rw [cnorm_two_mul_sub hq] at hy hy'
  have hl := two_mul_rrad_lt hq c y
  have hl' := two_mul_rrad_lt hq c y'
  rw [← pt_rsgn_rrad c y, ← pt_rsgn_rrad c y'] at hc
  generalize rrad c y = a at *
  generalize rrad c y' = b at *
  have hmin : ∀ x y : ℕ, min x y < B → x < B ∨ y < B := fun x y h => by omega
  cases h1 : rsgn c y <;> cases h2 : rsgn c y' <;> rw [h1, h2] at hc
  · rw [cdist_pt_eq c false (by omega) (by omega)] at hc
    refine ⟨rfl, ?_⟩
    rcases hmin _ _ hc with h | h
    · exact h
    · omega
  · rw [cdist_comm, cdist_pt_opp c (by omega)] at hc
    rcases hmin _ _ hc with h | h <;> omega
  · rw [cdist_pt_opp c (by omega)] at hc
    rcases hmin _ _ hc with h | h <;> omega
  · rw [cdist_pt_eq c true (by omega) (by omega)] at hc
    refine ⟨rfl, ?_⟩
    rcases hmin _ _ hc with h | h
    · exact h
    · omega

/-- The second letter of a pair with sum `2 c`. -/
theorem eq_pt_of_add_eq (c u v : ZMod q) (h : u + v = 2 * c) :
    v = pt c (!rsgn c u) (rrad c u) := by
  have hu := pt_rsgn_rrad c u
  have hv : v = 2 * c - u := by rw [← h]; ring
  rw [hv]
  generalize rsgn c u = ε at hu
  generalize rrad c u = a at hu
  subst hu
  cases ε <;> simp only [pt_true, pt_false, Bool.not_true, Bool.not_false] <;> ring

end Radii

/-! ### The radius interval `𝒥` and its bins

`𝒥 = [H/2 + 1, N - H/2]` with `N = (q - 1)/2`.  It is cut into `nb` consecutive bins of
length `K`; the last bin absorbs the remainder, so every bin has length in `[K, 2K)`. -/

section Bins

variable (P : Params)

/-- Lower end `H/2 + 1` of `𝒥`. -/
def Jlo : ℕ := constH / 2 + 1

/-- Upper end `N - H/2` of `𝒥`. -/
def Jhi : ℕ := P.q / 2 - constH / 2

/-- The number of bins. -/
def nb : ℕ := (Jhi P + 1 - Jlo) / constK

/-- The bin of a radius. -/
def binOf (a : ℕ) : ℕ := min ((a - Jlo) / constK) (nb P - 1)

/-- Left end of bin `β`. -/
def lo (β : ℕ) : ℕ := Jlo + β * constK

/-- Right end (exclusive) of bin `β`. -/
def hi (β : ℕ) : ℕ := if β + 1 = nb P then Jhi P + 1 else Jlo + (β + 1) * constK

theorem q_mod_two : P.q % 2 = 1 := Nat.odd_iff.1 P.q_odd

theorem nb_pos : 1 ≤ nb P := by
  have := P.large_lit
  simp only [nb, Jhi, Jlo, constH_eq, constK_eq]
  omega

theorem binOf_lt (a : ℕ) : binOf P a < nb P := by
  have := nb_pos P
  unfold binOf
  omega

theorem mem_window {a : ℕ} (h1 : Jlo ≤ a) (h2 : a ≤ Jhi P) :
    lo (binOf P a) ≤ a ∧ a < hi P (binOf P a) := by
  have := P.large_lit
  simp only [lo, hi, binOf, nb, Jhi, Jlo, constH_eq, constK_eq] at h1 h2 ⊢
  split_ifs <;> omega

theorem binOf_of_window {β a : ℕ} (hβ : β < nb P) (h1 : lo β ≤ a) (h2 : a < hi P β) :
    Jlo ≤ a ∧ a ≤ Jhi P ∧ binOf P a = β := by
  have := P.large_lit
  simp only [lo, hi, binOf, nb, Jhi, Jlo, constH_eq, constK_eq] at hβ h1 h2 ⊢
  split_ifs at h2 <;> omega

theorem window_len (β : ℕ) :
    lo β + constK ≤ hi P β ∧ hi P β ≤ lo β + 2 * constK := by
  have := P.large_lit
  simp only [lo, hi, nb, Jhi, Jlo, constH_eq, constK_eq]
  split_ifs <;> omega

theorem hi_eq_lo {β : ℕ} (h : β + 1 < nb P) : hi P β = lo (β + 1) := by
  unfold hi lo
  have : β + 1 ≠ nb P := by omega
  simp [this]

theorem rad_bounds {a : ℕ} (h1 : Jlo ≤ a) (h2 : a ≤ Jhi P) : 1 ≤ a ∧ 2 * a < P.q := by
  have := q_mod_two P
  simp only [Jlo, Jhi, constH_eq] at h1 h2
  omega

theorem mem_J_of_far {a : ℕ} (h : constH < min (2 * a) (P.q - 2 * a)) :
    Jlo ≤ a ∧ a ≤ Jhi P := by
  have := q_mod_two P
  simp only [Jlo, Jhi, constH_eq] at h ⊢
  omega

theorem far_of_mem_J {a : ℕ} (h1 : Jlo ≤ a) (h2 : a ≤ Jhi P) :
    constH < min (2 * a) (P.q - 2 * a) := by
  have := q_mod_two P
  simp only [Jlo, Jhi, constH_eq] at h1 h2 ⊢
  omega

/-- Excluded letters are at least `10` apart. -/
theorem excl_sep {x y : ZMod P.q} (hx : x ∈ P.excl) (hy : y ∈ P.excl) (hxy : x ≠ y) :
    10 ≤ cdist x y := by
  have key : ∀ u v : ZMod P.q, u ∈ P.excl → v ∈ P.excl → u ≠ v → v.val ≤ u.val →
      10 ≤ cdist u v := by
    intro u v hu hv huv hle
    rw [P.mem_excl_iff] at hu hv
    have hne : u - v ≠ 0 := sub_ne_zero.2 huv
    have hval : u.val ≠ v.val := fun h => huv (ZMod.val_injective _ h)
    have := P.ten_n_le_q
    unfold cdist cnorm
    rw [ZMod.neg_val, ZMod.val_sub hle]
    simp only [hne, ↓reduceIte]
    omega
  rcases le_total y.val x.val with h | h
  · exact key x y hx hy hxy h
  · rw [cdist_comm]
    exact key y x hy hx (Ne.symm hxy) h

/-- A `10`-separated set of radii in a window of length `v` has at most `v / 10 + 1`
elements. -/
theorem card_le_of_sep {S : Finset ℕ} {l v : ℕ} (hS : ∀ a ∈ S, l ≤ a ∧ a < l + v)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a < b → 10 ≤ b - a) : S.card ≤ v / 10 + 1 := by
  calc S.card ≤ (Finset.range (v / 10 + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun a => (a - l) / 10) (fun a ha => ?_)
          (fun a ha b hb hab => ?_)
        · have := hS a (Finset.mem_coe.1 ha)
          exact Finset.mem_coe.2 (Finset.mem_range.2 (by dsimp only; omega))
        · have h1 := hS a (Finset.mem_coe.1 ha)
          have h2 := hS b (Finset.mem_coe.1 hb)
          simp only at hab
          rcases lt_trichotomy a b with h | h | h
          · have := hsep a (Finset.mem_coe.1 ha) b (Finset.mem_coe.1 hb) h
            omega
          · exact h
          · have := hsep b (Finset.mem_coe.1 hb) a (Finset.mem_coe.1 ha) h
            omega
    _ = v / 10 + 1 := Finset.card_range _

/-- Radii of a window whose `ε`-letter is excluded. -/
theorem card_excl_radii_le (c : ZMod P.q) (ε : Bool) {l v : ℕ} (hJ1 : Jlo ≤ l)
    (hJ2 : l + v ≤ Jhi P + 1) :
    ((Finset.Ico l (l + v)).filter fun a => pt c ε a ∉ P.Yset).card ≤ v / 10 + 1 := by
  refine card_le_of_sep (l := l) (v := v) (fun a ha => ?_) (fun a ha b hb hab => ?_)
  · have := Finset.mem_Ico.1 (Finset.mem_filter.1 ha).1
    omega
  · obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
    obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
    rw [Finset.mem_Ico] at ha1 hb1
    have hra := rad_bounds P (a := a) (by omega) (by omega)
    have hrb := rad_bounds P (a := b) (by omega) (by omega)
    have hxa : pt c ε a ∈ P.excl := by
      by_contra h
      exact ha2 (Finset.mem_compl.2 h)
    have hxb : pt c ε b ∈ P.excl := by
      by_contra h
      exact hb2 (Finset.mem_compl.2 h)
    have hne : pt c ε a ≠ pt c ε b := fun h =>
      (by omega : a ≠ b) (pt_inj hra.1 hra.2 hrb.1 hrb.2 h).2
    have h10 := excl_sep P hxa hxb hne
    have hle := cdist_pt_le c ε a b
    omega

/-- Ordinary radii: both letters are in `Y` and the radius is not used by a four-letter
block. -/
def OrdOK (c : ZMod P.q) (U : Finset ℕ) (a : ℕ) : Prop :=
  pt c true a ∈ P.Yset ∧ pt c false a ∈ P.Yset ∧ a ∉ U

instance (c : ZMod P.q) (U : Finset ℕ) : DecidablePred (OrdOK P c U) := fun _ => by
  unfold OrdOK
  infer_instance

/-- The ordinary radii of bin `β`. -/
def binOrd (c : ZMod P.q) (U : Finset ℕ) (β : ℕ) : Finset ℕ :=
  (Finset.Ico (lo β) (hi P β)).filter (OrdOK P c U)

theorem card_union4_le {β : Type*} [DecidableEq β] (A B C D : Finset β) :
    (A ∪ B ∪ C ∪ D).card ≤ A.card + B.card + C.card + D.card := by
  have h1 := Finset.card_union_le (A ∪ B ∪ C) D
  have h2 := Finset.card_union_le (A ∪ B) C
  have h3 := Finset.card_union_le A B
  omega

/-- The counting step of `card_binOrd_ge`, on abstract finsets. -/
theorem count_aux {W O S1 S2 S3 : Finset ℕ} {v : ℕ} (hW : W.card = v) (hK : constK ≤ v)
    (hsub : W ⊆ O ∪ S1 ∪ S2 ∪ S3) (h1 : S1.card ≤ v / 10 + 1) (h2 : S2.card ≤ v / 10 + 1)
    (h3 : S3.card ≤ 2) : 79 * constK ≤ 100 * O.card := by
  have hc := (Finset.card_le_card hsub).trans (card_union4_le _ _ _ _)
  have := constK_eq
  omega

/-- **Lemma 4.3, bins.**  Every bin has more than `0.79 K` ordinary blocks, provided at
most two used radii fall into it. -/
theorem card_binOrd_ge (c : ZMod P.q) (U : Finset ℕ) {β : ℕ} (hβ : β < nb P)
    (hU : ((Finset.Ico (lo β) (hi P β)).filter (· ∈ U)).card ≤ 2) :
    79 * constK ≤ 100 * (binOrd P c U β).card := by
  have hK := constK_eq
  obtain ⟨hw1, hw2⟩ := window_len P β
  obtain ⟨v, hv⟩ : ∃ v, v = hi P β - lo β := ⟨_, rfl⟩
  have hhi : hi P β = lo β + v := by omega
  have hJ1 : Jlo ≤ lo β := (binOf_of_window P hβ le_rfl (by omega)).1
  have hJ2 : lo β + v ≤ Jhi P + 1 := by
    have := (binOf_of_window P hβ (a := hi P β - 1) (by omega) (by omega)).2.1
    omega
  have h1 := card_excl_radii_le P c true hJ1 hJ2
  have h2 := card_excl_radii_le P c false hJ1 hJ2
  rw [← hhi] at h1 h2
  have hsub : Finset.Ico (lo β) (hi P β) ⊆ binOrd P c U β ∪
      ((Finset.Ico (lo β) (hi P β)).filter fun a => pt c true a ∉ P.Yset) ∪
      ((Finset.Ico (lo β) (hi P β)).filter fun a => pt c false a ∉ P.Yset) ∪
      ((Finset.Ico (lo β) (hi P β)).filter (· ∈ U)) := by
    intro a ha
    simp only [Finset.mem_union, Finset.mem_filter, binOrd, OrdOK]
    by_cases h1 : pt c true a ∈ P.Yset
    · by_cases h2 : pt c false a ∈ P.Yset
      · by_cases h3 : a ∈ U
        · exact Or.inr ⟨ha, h3⟩
        · exact Or.inl (Or.inl (Or.inl ⟨ha, h1, h2, h3⟩))
      · exact Or.inl (Or.inr ⟨ha, h2⟩)
    · exact Or.inl (Or.inl (Or.inr ⟨ha, h1⟩))
  exact count_aux (O := binOrd P c U β) (by rw [Nat.card_Ico]; omega) (by omega) hsub h1 h2 hU

end Bins

/-! ### Blocks of one label

Fix a label with centre `c`.  An ordinary block is a distant pair `{c - a, c + a}` that may
be oriented either way; a special block is a prescribed pair or a four-letter connector
block, whose first and last signs agree.  A virtual block holds the last letter of the
previous bin. -/

section Items

/-- The blocks of one label. -/
inductive Item (q : ℕ) where
  /-- The ordinary block of radius `a`. -/
  | ord (a : ℕ)
  /-- A prescribed pair, in the given order. -/
  | pres (y y' : ZMod q)
  /-- The four-letter block `(c + s, c - s, c - (s - d), c + (s - d))`. -/
  | four (s d : ℕ)
  /-- The last letter of the previous bin (sign and radius), if any. -/
  | virt (v : Option (Bool × ℕ))
  deriving DecidableEq

variable {q : ℕ}

/-- Special blocks: all blocks but the ordinary ones. -/
def Item.isSpec : Item q → Bool
  | .ord _ => false
  | _ => true

theorem isSpec_eq_false {it : Item q} (h : it.isSpec = false) : ∃ a, it = .ord a := by
  cases it with
  | ord a => exact ⟨a, rfl⟩
  | _ => simp [Item.isSpec] at h

/-- The letters of a block in a slot of orientation `o`. -/
def realize (c : ZMod q) : Item q → Bool → List (ZMod q)
  | .ord a, o => [pt c o a, pt c (!o) a]
  | .pres y y', _ => [y, y']
  | .four s d, _ => [pt c true s, pt c false s, pt c false (s - d), pt c true (s - d)]
  | .virt none, _ => []
  | .virt (some (ε, a)), _ => [pt c ε a]

/-- Sign of the first letter. -/
def fSgn (c : ZMod q) : Item q → Bool → Bool
  | .ord _, o => o
  | .pres y _, _ => rsgn c y
  | .four _ _, _ => true
  | .virt none, _ => true
  | .virt (some (ε, _)), _ => ε

/-- Sign of the last letter. -/
def lSgn (c : ZMod q) : Item q → Bool → Bool
  | .ord _, o => !o
  | .pres _ y', _ => rsgn c y'
  | .four _ _, _ => true
  | .virt none, _ => true
  | .virt (some (ε, _)), _ => ε

/-- Radius of the first letter. -/
def fRad (c : ZMod q) : Item q → ℕ
  | .ord a => a
  | .pres y _ => rrad c y
  | .four s _ => s
  | .virt none => 0
  | .virt (some (_, a)) => a

/-- Radius of the last letter. -/
def lRad (c : ZMod q) : Item q → ℕ
  | .ord a => a
  | .pres _ y' => rrad c y'
  | .four s d => s - d
  | .virt none => 0
  | .virt (some (_, a)) => a

/-- The internal adjacent pairs of a block (independent of the orientation). -/
def itemPairs (c : ZMod q) : Item q → List (Sym2 (ZMod q))
  | .ord a => [s(pt c true a, pt c false a)]
  | .pres y y' => [s(y, y')]
  | .four s d => [s(pt c true s, pt c false s), s(pt c false s, pt c false (s - d)),
      s(pt c false (s - d), pt c true (s - d))]
  | .virt _ => []

theorem fSgn_ord (c : ZMod q) {it : Item q} (h : it.isSpec = false) (o : Bool) :
    fSgn c it o = o := by
  obtain ⟨a, rfl⟩ := isSpec_eq_false h
  rfl

theorem lSgn_ord (c : ZMod q) {it : Item q} (h : it.isSpec = false) (o : Bool) :
    lSgn c it o = !o := by
  obtain ⟨a, rfl⟩ := isSpec_eq_false h
  rfl

theorem adjPairs_realize (c : ZMod q) (it : Item q) (o : Bool) :
    adjPairs (realize c it o) = itemPairs c it := by
  cases it with
  | ord a =>
    cases o
    · show [s(pt c false a, pt c true a)] = [s(pt c true a, pt c false a)]
      rw [Sym2.eq_swap]
    · rfl
  | pres y y' => rfl
  | four s d => rfl
  | virt v =>
    cases v with
    | none => rfl
    | some p =>
      obtain ⟨ε, a⟩ := p
      rfl

theorem head?_realize [NeZero q] (c : ZMod q) (it : Item q) (o : Bool) :
    ∀ x ∈ (realize c it o).head?, x = pt c (fSgn c it o) (fRad c it) := by
  intro x hx
  cases it with
  | ord a =>
    simp only [realize, List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    rfl
  | pres y y' =>
    simp only [realize, List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact (pt_rsgn_rrad c _).symm
  | four s d =>
    simp only [realize, List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    rfl
  | virt v =>
    cases v with
    | none => simp [realize] at hx
    | some p =>
      obtain ⟨ε, a⟩ := p
      simp only [realize, List.head?_cons, Option.mem_def, Option.some.injEq] at hx
      subst hx
      rfl

theorem getLast?_realize [NeZero q] (c : ZMod q) (it : Item q) (o : Bool) :
    ∀ x ∈ (realize c it o).getLast?, x = pt c (lSgn c it o) (lRad c it) := by
  intro x hx
  cases it with
  | ord a =>
    simp only [realize, List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
      Option.some.injEq] at hx
    subst hx
    rfl
  | pres y y' =>
    simp only [realize, List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
      Option.some.injEq] at hx
    subst hx
    exact (pt_rsgn_rrad c _).symm
  | four s d =>
    simp only [realize, List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
      Option.some.injEq] at hx
    subst hx
    rfl
  | virt v =>
    cases v with
    | none => simp [realize] at hx
    | some p =>
      obtain ⟨ε, a⟩ := p
      simp only [realize, List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
      subst hx
      rfl

/-- The letters of an ordinary block. -/
def ordLets (c : ZMod q) : Item q → Finset (ZMod q)
  | .ord a => {pt c true a, pt c false a}
  | _ => ∅

theorem ordLets_head {c : ZMod q} {it : Item q} (h : it.isSpec = false) {o : Bool} {x : ZMod q}
    (hx : x ∈ (realize c it o).head?) : x ∈ ordLets c it := by
  obtain ⟨a, rfl⟩ := isSpec_eq_false h
  cases o <;>
    simp_all [realize, ordLets]

theorem ordLets_last {c : ZMod q} {it : Item q} (h : it.isSpec = false) {o : Bool}
    {x : ZMod q} (hx : x ∈ (realize c it o).getLast?) : x ∈ ordLets c it := by
  obtain ⟨a, rfl⟩ := isSpec_eq_false h
  cases o <;>
    simp_all [realize, ordLets]

theorem ordLets_disj [NeZero q] {c : ZMod q} {a b : ℕ} (ha1 : 1 ≤ a) (ha2 : 2 * a < q)
    (hb1 : 1 ≤ b) (hb2 : 2 * b < q) (hab : a ≠ b) :
    Disjoint (ordLets c (.ord a)) (ordLets c (.ord b)) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [ordLets, Finset.mem_insert, Finset.mem_singleton] at hx hx'
  have key : ∀ ε ε' : Bool, pt c ε a ≠ pt c ε' b := fun ε ε' h =>
    hab (pt_inj ha1 ha2 hb1 hb2 h).2
  rcases hx with rfl | rfl <;> rcases hx' with h | h <;> exact key _ _ h

end Items

/-! ### Arranging the signs inside a bin -/

section Layout

variable {q : ℕ}

/-- Two consecutive slots: not both special, and the signs agree at the junction. -/
def SlotRel (c : ZMod q) (x y : Item q × Bool) : Prop :=
  (x.1.isSpec = false ∨ y.1.isSpec = false) ∧ lSgn c x.1 x.2 = fSgn c y.1 y.2

/-- A run of ordinary slots with alternating orientations. -/
def ordRun : Bool → List ℕ → List (Item q × Bool)
  | _, [] => []
  | o, a :: rs => (.ord a, o) :: ordRun (!o) rs

theorem map_fst_ordRun : ∀ (o : Bool) (rs : List ℕ),
    (ordRun (q := q) o rs).map Prod.fst = rs.map Item.ord
  | _, [] => rfl
  | o, a :: rs => by
    simp only [ordRun, List.map_cons, map_fst_ordRun (!o) rs]

theorem mem_ordRun : ∀ {o : Bool} {rs : List ℕ} {x : Item q × Bool}, x ∈ ordRun o rs →
    x.1.isSpec = false
  | _, [], _, h => by simp [ordRun] at h
  | _, _ :: _, _, h => by
    simp only [ordRun, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · exact mem_ordRun h

theorem head?_ordRun : ∀ {o : Bool} {rs : List ℕ}, ∀ x ∈ (ordRun (q := q) o rs).head?, x.2 = o
  | _, [], _, h => by simp [ordRun] at h
  | _, _ :: _, _, h => by
    simp only [ordRun, List.head?_cons, Option.mem_def, Option.some.injEq] at h
    subst h
    rfl

theorem isChain_ordRun (c : ZMod q) : ∀ (o : Bool) (rs : List ℕ),
    (ordRun o rs).IsChain (SlotRel c)
  | _, [] => List.IsChain.nil
  | o, a :: rs => by
    rw [ordRun, List.isChain_cons]
    refine ⟨fun y hy => ⟨Or.inl rfl, ?_⟩, isChain_ordRun c (!o) rs⟩
    have h1 := head?_ordRun y hy
    have h2 := mem_ordRun (List.mem_of_mem_head? hy)
    rw [fSgn_ord c h2, h1]
    rfl

/-- The slots of one bin: before each special block one or two ordinary slots, so that the
sign matches; the remaining ordinary slots at the end. -/
def binSlots (c : ZMod q) : Bool → List (Item q) → List ℕ → List (Item q × Bool)
  | o, [], rs => ordRun o rs
  | o, s :: sp, a :: b :: rs =>
    if fSgn c s true = !o then
      (.ord a, o) :: (s, true) :: binSlots c (lSgn c s true) sp (b :: rs)
    else
      (.ord a, o) :: (.ord b, !o) :: (s, true) :: binSlots c (lSgn c s true) sp rs
  | _, _ :: _, _ => []

theorem getLast?_cons_of_ne_nil {β : Type*} {x : β} {l : List β} (h : l ≠ []) :
    (x :: l).getLast? = l.getLast? := by
  obtain ⟨y, l', rfl⟩ := List.exists_cons_of_ne_nil h
  rw [List.getLast?_cons_cons]

/-- **Arranging the signs.**  The slot list of a bin uses every block once, begins and ends
with an ordinary slot, never puts two special blocks side by side, and matches the signs at
every junction. -/
theorem binSlots_spec (c : ZMod q) : ∀ (o : Bool) (sp : List (Item q)) (rs : List ℕ),
    2 * sp.length + 1 ≤ rs.length → (∀ s ∈ sp, s.isSpec = true) →
    ((binSlots c o sp rs).map Prod.fst).Perm (rs.map Item.ord ++ sp) ∧
    (∀ x ∈ (binSlots c o sp rs).head?, x.1.isSpec = false ∧ x.2 = o) ∧
    (∀ x ∈ (binSlots c o sp rs).getLast?, x.1.isSpec = false) ∧
    binSlots c o sp rs ≠ [] ∧
    (binSlots c o sp rs).IsChain (SlotRel c)
  | o, [], rs, h, _ => by
    obtain ⟨a, rs', rfl⟩ := List.exists_cons_of_ne_nil (show rs ≠ [] by
      rintro rfl
      simp at h)
    refine ⟨?_, ?_, ?_, by simp [binSlots, ordRun], isChain_ordRun c o _⟩
    · rw [binSlots, map_fst_ordRun, List.append_nil]
    · intro x hx
      simp only [binSlots, ordRun, List.head?_cons, Option.mem_def, Option.some.injEq] at hx
      subst hx
      exact ⟨rfl, rfl⟩
    · intro x hx
      exact mem_ordRun (List.mem_of_getLast? hx)
  | o, s :: sp, rs, h, hsp => by
    simp only [List.length_cons] at h
    obtain ⟨a, b, rs', rfl⟩ : ∃ a b rs', rs = a :: b :: rs' := by
      match rs, h with
      | a :: b :: rs', _ => exact ⟨a, b, rs', rfl⟩
    simp only [List.length_cons] at h
    have hs : s.isSpec = true := hsp s (by simp)
    have hsp' : ∀ s ∈ sp, s.isSpec = true := fun x hx => hsp x (List.mem_cons_of_mem _ hx)
    by_cases hc : fSgn c s true = !o
    · obtain ⟨h1, h2, h3, h4, h5⟩ :=
        binSlots_spec c (lSgn c s true) sp (b :: rs') (by simp; omega) hsp'
      simp only [binSlots, hc, ↓reduceIte]
      refine ⟨?_, ?_, ?_, by simp, ?_⟩
      · simp only [List.map_cons, List.cons_append] at h1 ⊢
        have pm : (Item.ord b :: (rs'.map Item.ord ++ s :: sp)).Perm
            (s :: Item.ord b :: (rs'.map Item.ord ++ sp)) :=
          List.perm_middle (l₁ := Item.ord b :: rs'.map Item.ord) (a := s) (l₂ := sp)
        exact ((h1.cons s).trans pm.symm).cons _
      · intro x hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
        subst hx
        exact ⟨rfl, rfl⟩
      · intro x hx
        rw [getLast?_cons_of_ne_nil (by simp), getLast?_cons_of_ne_nil h4] at hx
        exact h3 x hx
      · rw [List.isChain_cons_cons, List.isChain_cons]
        refine ⟨⟨Or.inl rfl, hc.symm⟩, fun y hy => ⟨Or.inr (h2 y hy).1, ?_⟩, h5⟩
        rw [fSgn_ord c (h2 y hy).1, (h2 y hy).2]
    · have hc' : fSgn c s true = o := by
        cases h' : fSgn c s true <;> cases o <;> simp_all
      obtain ⟨h1, h2, h3, h4, h5⟩ :=
        binSlots_spec c (lSgn c s true) sp rs' (by omega) hsp'
      simp only [binSlots, hc, ↓reduceIte]
      refine ⟨?_, ?_, ?_, by simp, ?_⟩
      · simp only [List.map_cons, List.cons_append]
        exact (((h1.cons s).trans List.perm_middle.symm).cons _).cons _
      · intro x hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
        subst hx
        exact ⟨rfl, rfl⟩
      · intro x hx
        rw [getLast?_cons_of_ne_nil (by simp), getLast?_cons_of_ne_nil (by simp),
          getLast?_cons_of_ne_nil h4] at hx
        exact h3 x hx
      · rw [List.isChain_cons_cons, List.isChain_cons_cons, List.isChain_cons]
        refine ⟨⟨Or.inl rfl, rfl⟩, ⟨Or.inl rfl, ?_⟩, fun y hy => ⟨Or.inr (h2 y hy).1, ?_⟩, h5⟩
        · show (!!o) = fSgn c s true
          rw [hc', Bool.not_not]
        · rw [fSgn_ord c (h2 y hy).1, (h2 y hy).2]

end Layout

/-! ### Counting slots -/

theorem card_filter_getElem {β : Type*} (P : β → Prop) [DecidablePred P] :
    ∀ l : List β, (Finset.univ.filter fun t : Fin l.length => P l[(t : ℕ)]).card =
      l.countP fun x => decide (P x)
  | [] => by simp
  | a :: l => by
    have ih := card_filter_getElem P l
    rw [Finset.card_filter] at ih
    show (Finset.univ.filter fun t : Fin (l.length + 1) => P (a :: l)[(t : ℕ)]).card = _
    rw [Finset.card_filter, Fin.sum_univ_succ, List.countP_cons, ← ih]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
      decide_eq_true_eq]
    exact add_comm _ _

/-! ### Arranging the letters of one bin -/

section BinArrangement

variable {q : ℕ}

/-- A good junction: distinct letters, not a prescribed pair, distance below `H`. -/
def JGood (F : Finset (Sym2 (ZMod q))) (c : ZMod q) (x y : Item q × Bool) : Prop :=
  ∀ u ∈ (realize c x.1 x.2).getLast?, ∀ v ∈ (realize c y.1 y.2).head?,
    u ≠ v ∧ s(u, v) ∉ F ∧ cdist u v < constH

/-- A radius near the window `[l, l + 2K)`: within `H/2 + 1` of it. -/
def Near (l r : ℕ) : Prop := l ≤ r + (constH / 2 + 1) ∧ r ≤ l + 2 * constK + (constH / 2 + 1)

/-- Every block of a bin lies in the window of the bin. -/
def Win (c : ZMod q) (l : ℕ) : Item q → Prop
  | .ord a => l ≤ a ∧ a < l + 2 * constK
  | .pres y y' => Near l (rrad c y) ∧ Near l (rrad c y')
  | .four s d => Near l s ∧ Near l (s - d)
  | .virt none => True
  | .virt (some (_, a)) => Near l a

theorem near_fRad {c : ZMod q} {l : ℕ} {it : Item q} (hw : Win c l it) {o : Bool}
    {u : ZMod q} (hu : u ∈ (realize c it o).head?) : Near l (fRad c it) := by
  cases it with
  | ord a =>
    obtain ⟨h1, h2⟩ := hw
    show Near l a
    exact ⟨by omega, by omega⟩
  | pres y y' => exact hw.1
  | four s d => exact hw.1
  | virt v =>
    cases v with
    | none => simp [realize] at hu
    | some p =>
      obtain ⟨ε, a⟩ := p
      exact hw

theorem near_lRad {c : ZMod q} {l : ℕ} {it : Item q} (hw : Win c l it) {o : Bool}
    {u : ZMod q} (hu : u ∈ (realize c it o).getLast?) : Near l (lRad c it) := by
  cases it with
  | ord a =>
    obtain ⟨h1, h2⟩ := hw
    show Near l a
    exact ⟨by omega, by omega⟩
  | pres y y' => exact hw.2
  | four s d => exact hw.2
  | virt v =>
    cases v with
    | none => simp [realize] at hu
    | some p =>
      obtain ⟨ε, a⟩ := p
      exact hw

/-- **Arranging the letters.**  Across a junction of matching signs with an ordinary side,
the letters are less than `H` apart. -/
theorem jgeo [NeZero q] {c : ZMod q} {l : ℕ} {x y : Item q × Bool} (hR : SlotRel c x y)
    (hx : Win c l x.1) (hy : Win c l y.1) :
    ∀ u ∈ (realize c x.1 x.2).getLast?, ∀ v ∈ (realize c y.1 y.2).head?,
      cdist u v < constH := by
  intro u hu v hv
  obtain ⟨hl1, hl2⟩ := near_lRad hx hu
  obtain ⟨hf1, hf2⟩ := near_fRad hy hv
  rw [getLast?_realize c x.1 x.2 u hu, head?_realize c y.1 y.2 v hv, hR.2]
  refine (cdist_pt_le _ _ _ _).trans_lt ?_
  have hH := constH_eq
  have hK := constK_eq
  rcases hR.1 with h | h
  · obtain ⟨a, ha⟩ := isSpec_eq_false h
    have e : lRad c x.1 = a := by rw [ha]; rfl
    rw [ha] at hx
    obtain ⟨hx1, hx2⟩ := hx
    omega
  · obtain ⟨a, ha⟩ := isSpec_eq_false h
    have e : fRad c y.1 = a := by rw [ha]; rfl
    rw [ha] at hy
    obtain ⟨hy1, hy2⟩ := hy
    omega

theorem countP_items (v : Option (Bool × ℕ)) (rs : List ℕ) (sp : List (Item q))
    (hsp : ∀ s ∈ sp, s.isSpec = true) :
    (Item.virt v :: (rs.map Item.ord ++ sp)).countP (fun it => decide (it.isSpec = true)) =
      sp.length + 1 ∧
    (Item.virt v :: (rs.map Item.ord ++ sp)).countP (fun it => decide (it.isSpec = false)) =
      rs.length := by
  have h1 : sp.countP (fun it => decide (it.isSpec = true)) = sp.length :=
    List.countP_eq_length.2 fun s hs => by simp [hsp s hs]
  have h2 : sp.countP (fun it => decide (it.isSpec = false)) = 0 :=
    List.countP_eq_zero.2 fun s hs => by simp [hsp s hs]
  have h3 : (rs.map Item.ord).countP (fun it : Item q => decide (it.isSpec = true)) = 0 :=
    List.countP_eq_zero.2 fun s hs => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hs
      simp [Item.isSpec]
  have h4 : (rs.map Item.ord).countP (fun it : Item q => decide (it.isSpec = false)) =
      rs.length := by
    rw [List.countP_eq_length.2 fun s hs => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hs
      simp [Item.isSpec], List.length_map]
  rw [List.countP_cons, List.countP_cons, List.countP_append, List.countP_append, h1, h2, h3, h4]
  simp [Item.isSpec]

/-- **One bin of Lemma 4.3.**  Given the special blocks `sp` and ordinary radii `rs` of a
bin, with enough ordinary blocks, the blocks can be arranged so that, together with the last
letter `v` of the previous bin, every junction is good. -/
theorem exists_bin_arrangement [NeZero q] (F : Finset (Sym2 (ZMod q))) (Dst : ℕ)
    (hdeg : ∀ x, (Finset.univ.filter fun y => s(x, y) ∈ F).card + 1 ≤ Dst)
    (c : ZMod q) (o : Bool) (v : Option (Bool × ℕ)) (sp : List (Item q)) (rs : List ℕ)
    (l : ℕ) (hsp : ∀ s ∈ sp, s.isSpec = true ∧ ∀ w, s ≠ .virt w)
    (hspnd : sp.Nodup) (hrsnd : rs.Nodup) (hrs : ∀ a ∈ rs, 1 ≤ a ∧ 2 * a < q)
    (hwin : ∀ it ∈ Item.virt v :: (rs.map Item.ord ++ sp), Win c l it)
    (hv : lSgn c (.virt v) true = o)
    (hcount : 3 + 2 * (sp.length + 1) + 6 * Dst < rs.length) :
    ∃ A : List (Item q × Bool), (A.map Prod.fst).Perm (rs.map Item.ord ++ sp) ∧
      ((Item.virt v, true) :: A).IsChain (JGood F c) ∧
      (∀ x ∈ A.getLast?, x.1.isSpec = false) ∧ A ≠ [] := by
  classical
  have hspS : ∀ s ∈ sp, s.isSpec = true := fun s hs => (hsp s hs).1
  obtain ⟨hperm, hhead, hlast, hne, hchain⟩ := binSlots_spec c o sp rs (by omega) hspS
  set B := binSlots c o sp rs with hB
  set S : List (Item q × Bool) := (Item.virt v, true) :: B with hS
  have hSperm : (S.map Prod.fst).Perm (Item.virt v :: (rs.map Item.ord ++ sp)) := by
    rw [hS, List.map_cons]
    exact hperm.cons _
  have hSnd : (S.map Prod.fst).Nodup := by
    rw [hSperm.nodup_iff, List.nodup_cons, List.nodup_append]
    refine ⟨?_, hrsnd.map fun a b h => Item.ord.inj h, hspnd, ?_⟩
    · intro h
      rcases List.mem_append.1 h with h | h
      · obtain ⟨a, -, ha⟩ := List.mem_map.1 h
        cases ha
      · exact (hsp _ h).2 v rfl
    · intro x hx y hy hxy
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
      have := hspS y hy
      rw [← hxy] at this
      simp [Item.isSpec] at this
  have hmem : ∀ x ∈ S.map Prod.fst, Win c l x ∧ (x.isSpec = false → ∃ a ∈ rs, x = .ord a) := by
    intro x hx
    have hx' := hSperm.subset hx
    refine ⟨hwin x hx', fun hsx => ?_⟩
    rcases List.mem_cons.1 hx' with rfl | hx'
    · simp [Item.isSpec] at hsx
    rcases List.mem_append.1 hx' with h | h
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
      exact ⟨a, ha, rfl⟩
    · rw [hspS x h] at hsx
      cases hsx
  have hchainS : S.IsChain (SlotRel c) := by
    rw [hS, List.isChain_cons]
    refine ⟨fun y hy => ⟨Or.inr (hhead y hy).1, ?_⟩, hchain⟩
    rw [fSgn_ord c (hhead y hy).1, (hhead y hy).2]
    exact hv
  have hcnt := countP_items v rs sp hspS
  let E : Exch (ZMod q) (Item q) S.length :=
    { itm := fun t => S[(t : ℕ)].1
      orient := fun t => S[(t : ℕ)].2
      spec := fun t => S[(t : ℕ)].1.isSpec
      real := realize c
      lets := ordLets c
      forb := fun x y => x = y ∨ s(x, y) ∈ F
      forbSet := fun x => insert x (Finset.univ.filter fun y => s(x, y) ∈ F)
      Dst := Dst
      forb_symm := fun x y h => h.elim (fun e => Or.inl e.symm)
        (fun h => Or.inr (by rwa [Sym2.eq_swap]))
      mem_forbSet := fun x y h => h.elim (fun e => by subst e; exact Finset.mem_insert_self _ _)
        (fun h => Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
      card_forbSet := fun x => (Finset.card_insert_le _ _).trans (hdeg x)
      card_lets := fun u hu => by
        obtain ⟨a, ha⟩ := isSpec_eq_false hu
        simp only [ha, ordLets]
        exact Finset.card_le_two
      head_mem := fun _ _ hu _ hx => ordLets_head hu hx
      last_mem := fun _ _ hu _ hx => ordLets_last hu hx
      disj := fun u w hu hw huw => by
        have hmu := hmem _ (List.mem_map.2 ⟨_, List.getElem_mem u.2, rfl⟩)
        have hmw := hmem _ (List.mem_map.2 ⟨_, List.getElem_mem w.2, rfl⟩)
        obtain ⟨a', ha', ea⟩ := hmu.2 hu
        obtain ⟨b', hb', eb⟩ := hmw.2 hw
        have hne' : S[(u : ℕ)].1 ≠ S[(w : ℕ)].1 := by
          intro h
          have h' : (S.map Prod.fst)[(u : ℕ)]'(by simp) = (S.map Prod.fst)[(w : ℕ)]'(by simp) := by
            simpa using h
          exact huw (Fin.ext ((hSnd.getElem_inj_iff).1 h'))
        rw [ea, eb] at hne' ⊢
        exact ordLets_disj (hrs a' ha').1 (hrs a' ha').2 (hrs b' hb').1 (hrs b' hb').2
          (fun h => hne' (by rw [h]))
      no_two_spec := fun t h => (List.isChain_iff_getElem.1 hchainS t h).1
      count := by
        have key : ∀ b : Bool,
            (Finset.univ.filter fun t : Fin S.length => S[(t : ℕ)].1.isSpec = b).card =
            (Item.virt v :: (rs.map Item.ord ++ sp)).countP (fun it => decide (it.isSpec = b)) := by
          intro b
          have h := card_filter_getElem (fun x : Item q × Bool => x.1.isSpec = b) S
          rw [← hSperm.countP_eq, List.countP_map]
          exact h
        show 3 + 2 * (Finset.univ.filter fun t : Fin S.length => S[(t : ℕ)].1.isSpec = true).card +
          6 * Dst < (Finset.univ.filter fun t : Fin S.length => S[(t : ℕ)].1.isSpec = false).card
        rw [key true, key false, hcnt.1, hcnt.2]
        omega }
  obtain ⟨σ, hσ, hgood⟩ := E.exists_good
  set Af : List (Item q × Bool) :=
    (List.finRange S.length).map fun t => (S[((σ t : Fin S.length) : ℕ)].1, S[(t : ℕ)].2)
    with hAf
  have hAflen : Af.length = S.length := by simp [hAf]
  have hSlen : 2 ≤ S.length := by
    rw [hS, List.length_cons]
    have := List.length_pos_of_ne_nil hne
    omega
  have hAfget : ∀ i (hi : i < S.length),
      Af[i]'(by omega) = (S[((σ ⟨i, hi⟩ : Fin S.length) : ℕ)].1, S[i].2) := by
    intro i hi
    simp [hAf]
  have hslot : ∀ i (hi : i < S.length),
      S[((σ ⟨i, hi⟩ : Fin S.length) : ℕ)].1.isSpec = S[i].1.isSpec ∧
      fSgn c S[((σ ⟨i, hi⟩ : Fin S.length) : ℕ)].1 S[i].2 = fSgn c S[i].1 S[i].2 ∧
      lSgn c S[((σ ⟨i, hi⟩ : Fin S.length) : ℕ)].1 S[i].2 = lSgn c S[i].1 S[i].2 := by
    intro i hi
    cases hst : S[i].1.isSpec
    · have h1 : S[((σ ⟨i, hi⟩ : Fin S.length) : ℕ)].1.isSpec = false := (hσ ⟨i, hi⟩).2 hst
      exact ⟨h1, by rw [fSgn_ord c h1, fSgn_ord c hst], by rw [lSgn_ord c h1, lSgn_ord c hst]⟩
    · have h1 : ((σ ⟨i, hi⟩ : Fin S.length) : ℕ) = i := congrArg Fin.val ((hσ ⟨i, hi⟩).1 hst)
      exact ⟨by simp only [h1, hst], by simp only [h1], by simp only [h1]⟩
  have hwinS : ∀ t : Fin S.length, Win c l S[((σ t : Fin S.length) : ℕ)].1 := fun t =>
    (hmem _ (List.mem_map.2 ⟨_, List.getElem_mem _, rfl⟩)).1
  have hchainAf : Af.IsChain (JGood F c) := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have hi' : i + 1 < S.length := by omega
    rw [hAfget i (by omega), hAfget (i + 1) hi']
    have hb := hgood i hi'
    have hc := List.isChain_iff_getElem.1 hchainS i hi'
    obtain ⟨s1, -, l1⟩ := hslot i (by omega)
    obtain ⟨s2, f2, -⟩ := hslot (i + 1) hi'
    have hR : SlotRel c (S[((σ ⟨i, by omega⟩ : Fin S.length) : ℕ)].1, S[i].2)
        (S[((σ ⟨i + 1, hi'⟩ : Fin S.length) : ℕ)].1, S[i + 1].2) :=
      ⟨by rw [s1, s2]; exact hc.1, by rw [l1, f2]; exact hc.2⟩
    intro u hu w hw
    exact ⟨fun h => hb ⟨u, hu, w, hw, Or.inl h⟩, fun h => hb ⟨u, hu, w, hw, Or.inr h⟩,
      jgeo hR (hwinS _) (hwinS _) u hu w hw⟩
  have h0 : ((σ ⟨0, by omega⟩ : Fin S.length) : ℕ) = 0 :=
    congrArg Fin.val ((hσ ⟨0, by omega⟩).1 rfl)
  have hhead0 : (Item.virt v, true) ∈ Af.head? := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), hAfget 0 (by omega)]
    simp only [h0]
    simp [hS]
  have hAeq : Af = (Item.virt v, true) :: Af.tail := List.eq_cons_of_mem_head? hhead0
  have hAne : Af.tail ≠ [] := by
    intro h
    have := congrArg List.length hAeq
    rw [h, hAflen, hS] at this
    simp only [List.length_cons, List.length_nil] at this
    exact hne (List.eq_nil_of_length_eq_zero (by omega))
  have hSlast : (S[S.length - 1]'(by omega)).1.isSpec = false := by
    have h1 : S.getLast? = B.getLast? := getLast?_cons_of_ne_nil hne
    have h2 : S.getLast? = some (S[S.length - 1]'(by omega)) := by
      rw [List.getLast?_eq_getElem?]
      exact List.getElem?_eq_getElem _
    exact hlast _ (Option.mem_def.2 (h1.symm.trans h2))
  have hAfperm : (Af.map Prod.fst).Perm (S.map Prod.fst) := by
    have e1 : Af.map Prod.fst = ((List.finRange S.length).map σ).map
        (fun t : Fin S.length => S[(t : ℕ)].1) := by
      simp only [hAf, List.map_map]
      rfl
    have e2 : (List.finRange S.length).map (fun t : Fin S.length => S[(t : ℕ)].1) =
        S.map Prod.fst := by
      refine List.ext_getElem (by simp) (fun i h1 h2 => ?_)
      simp
    rw [e1, ← e2]
    exact σ.map_finRange_perm.map _
  have hAperm : (Af.tail.map Prod.fst).Perm (rs.map Item.ord ++ sp) := by
    have := hAfperm.trans hSperm
    rw [hAeq, List.map_cons] at this
    exact (List.perm_cons _).1 this
  refine ⟨Af.tail, ?_, ?_, ?_, hAne⟩
  · exact hAperm
  · rw [← hAeq]
    exact hchainAf
  · intro x hx
    rw [← getLast?_cons_of_ne_nil (x := (Item.virt v, true)) hAne, ← hAeq,
      List.getLast?_eq_getElem?, hAflen] at hx
    rw [List.getElem?_eq_getElem (by omega), Option.mem_def, Option.some.injEq,
      hAfget _ (by omega)] at hx
    rw [← hx]
    exact (hσ _).2 hSlast

end BinArrangement

end ConcatCore

end Conjectures.Mathoverflow.KriesellDegreeTwo
