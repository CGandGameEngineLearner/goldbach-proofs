import Conjectures.Cuts.Refutee5c3436d2c0458700fba9da9.Params
import Conjectures.Cuts.Refutee5c3436d2c0458700fba9da9.Endpoint
import Conjectures.Cuts.Refutee5c3436d2c0458700fba9da9.WordFamily
import Conjectures.Cuts.Refutee5c3436d2c0458700fba9da9.WordsSumset

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Luo–Wu, arXiv:2612.38255 (2026).
-/

/-!
# Kriesell degree-two counterexample: the expansion property (Proposition 4.5)

`WordConstruction P` records exactly what Lemmas 4.1–4.3 of Luo–Wu give about the
concatenated words and what the proof of (W1), (W2) and Proposition 4.5 consumes:

* the words with (W1) and the designated sets with (W2);
* `card_adjSet_of_subset_Ldes` : an `s`-subset of a designated clique is hit by at least
  `s - 1` words (Lemma 4.1 (ii): it uses `s - 1` labels internally);
* the graph `F` of prescribed pairs: its edges are short (`cdist ≤ B`, Lemma 4.1 (i)) and each
  clique of order at least two lies in a designated clique (Lemma 4.1 (i));
* `hits_distant` : a distant pair `{u, v}` occurs in the word of label `u + v`;
* `card_adjSet_connector` : a connector pair occurs in at least `8 H` words (Lemma 4.2).

The maximum degree of `F` and the label multiplicity of Lemma 4.1 are used only inside
Lemma 4.3, so they are not fields.

The main results are the four lines of (W3): `WordConstruction.w3_small`, `w3_mid`,
`w3_large` and `w3_full`.
-/

namespace Conjectures.Mathoverflow.KriesellDegreeTwo

open Finset
open scoped Pointwise

/-! ### The triangle inequality for the circular distance -/

section CNorm

theorem cnorm_natCast_le {q : ℕ} (k : ℕ) : cnorm (k : ZMod q) ≤ k :=
  (cnorm_le_val _).trans (by rw [ZMod.val_natCast]; exact Nat.mod_le _ _)

theorem eq_natCast_cnorm_or_eq_neg {q : ℕ} [NeZero q] (u : ZMod q) :
    u = ((cnorm u : ℕ) : ZMod q) ∨ u = -((cnorm u : ℕ) : ZMod q) := by
  unfold cnorm
  rcases min_choice u.val (-u).val with h | h
  · left
    rw [h, ZMod.natCast_zmod_val]
  · right
    rw [h, ZMod.natCast_zmod_val, neg_neg]

theorem cnorm_natCast_sub_le {q : ℕ} (a b : ℕ) : cnorm ((a : ZMod q) - (b : ZMod q)) ≤ a + b := by
  rcases le_total b a with h | h
  · rw [← Nat.cast_sub h]
    exact (cnorm_natCast_le _).trans (by omega)
  · rw [← neg_sub, ← Nat.cast_sub h, cnorm_neg]
    exact (cnorm_natCast_le _).trans (by omega)

/-- The circular norm is subadditive. -/
theorem exp_cnorm_add_le {q : ℕ} [NeZero q] (a b : ZMod q) : cnorm (a + b) ≤ cnorm a + cnorm b := by
  obtain ⟨α, hα⟩ : ∃ α, α = cnorm a := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = cnorm b := ⟨_, rfl⟩
  rw [← hα, ← hβ]
  have ha := eq_natCast_cnorm_or_eq_neg a
  have hb := eq_natCast_cnorm_or_eq_neg b
  rw [← hα] at ha
  rw [← hβ] at hb
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
  · rw [← Nat.cast_add]
    exact cnorm_natCast_le _
  · rw [← sub_eq_add_neg]
    exact cnorm_natCast_sub_le α β
  · rw [neg_add_eq_sub]
    exact (cnorm_natCast_sub_le β α).trans (by omega)
  · rw [← neg_add, ← Nat.cast_add, cnorm_neg]
    exact cnorm_natCast_le _

/-- The triangle inequality for `cdist`. -/
theorem exp_cdist_triangle {q : ℕ} [NeZero q] (u v w : ZMod q) :
    cdist u w ≤ cdist u v + cdist v w := by
  unfold cdist
  rw [← sub_add_sub_cancel u v w]
  exact exp_cnorm_add_le _ _

theorem cdist_add_add_le {q : ℕ} [NeZero q] (a a' x x' : ZMod q) :
    cdist (a + x) (a' + x') ≤ cdist a a' + cdist x x' := by
  unfold cdist
  have : a + x - (a' + x') = (a - a') + (x - x') := by ring
  rw [this]
  exact exp_cnorm_add_le _ _

end CNorm

/-- If every pair of distinct letters of `S` occurs adjacently in the word of its label
`lbl u v`, then `S` is hit by at least as many words as there are labels inside `S`.
This turns Lemma 4.1 (ii) into the field `card_adjSet_of_subset_Ldes`. -/
theorem card_image_labels_le_card_adjSet {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    [Fintype ι] {w : ι → List α} {S : Finset α} (lbl : α → α → ι)
    (hlbl : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Hits {u, v} (w (lbl u v))) :
    (S.offDiag.image fun e => lbl e.1 e.2).card ≤ (adjSet w S).card := by
  apply card_le_card
  intro j hj
  obtain ⟨e, he, rfl⟩ := mem_image.1 hj
  rw [mem_offDiag] at he
  obtain ⟨h1, h2, h3⟩ := he
  rw [mem_adjSet]
  exact (hlbl _ h1 _ h2 h3).mono (insert_subset h1 (singleton_subset_iff.2 h2))

/-! ### The output of Lemmas 4.1–4.3 -/

/-- The words of Section 4 of Luo–Wu, with the properties of Lemmas 4.1–4.3 that are used to
prove (W1), (W2) and (W3). -/
structure WordConstruction (P : Params) where
  /-- The word of label `i`. -/
  w : ZMod P.q → List (ZMod P.q)
  /-- Every letter lies in `Y`. -/
  mem_Yset : ∀ i, ∀ y ∈ w i, y ∈ P.Yset
  /-- Every word has length at least two. -/
  two_le_length : ∀ i, 2 ≤ (w i).length
  /-- (W1) Consecutive letters are distinct. -/
  ne_succ : ∀ i (s : ℕ) (hs : s + 1 < (w i).length), (w i)[s] ≠ (w i)[s + 1]
  /-- (W1) Every position lies in an adjacent pair that occurs exactly once in the family. -/
  priv : ∀ i (s : ℕ) (hs : s < (w i).length), ∃ s' : ℕ, ∃ hs' : s' < (w i).length,
    (s' + 1 = s ∨ s + 1 = s') ∧ occ w s((w i)[s], (w i)[s']) = 1
  /-- The designated cliques `L_{x,i}` (only meaningful for `i ∈ D x`). -/
  Ldes : P.X → ZMod P.q → Finset (ZMod P.q)
  /-- `L_{x,i} ⊆ Y`. -/
  Ldes_subset : ∀ x, ∀ i ∈ P.D x, Ldes x i ⊆ P.Yset
  /-- `|L_{x,i}| = d_x`. -/
  card_Ldes : ∀ x, ∀ i ∈ P.D x, (Ldes x i).card = P.d x
  /-- (W2) `A(L_{x,i}) = D(x) \ {i}`. -/
  adjSet_Ldes : ∀ x, ∀ i ∈ P.D x, adjSet w (Ldes x i) = (P.D x).erase i
  /-- Lemma 4.1 (ii): an `s`-subset of a designated clique uses `s - 1` labels internally,
  so it is hit by at least `s - 1` words. -/
  card_adjSet_of_subset_Ldes : ∀ x, ∀ i ∈ P.D x, ∀ S ⊆ Ldes x i,
    S.card - 1 ≤ (adjSet w S).card
  /-- The graph of prescribed pairs. -/
  F : SimpleGraph (ZMod P.q)
  /-- Lemma 4.1 (i): a prescribed pair lies in a circular interval of length `B`. -/
  cdist_le_of_adj : ∀ u ∈ P.Yset, ∀ v ∈ P.Yset, F.Adj u v → cdist u v ≤ constB
  /-- Lemma 4.1 (i): every clique of order at least two of `F` lies in a designated clique. -/
  exists_Ldes_of_clique : ∀ S ⊆ P.Yset, 2 ≤ S.card → (∀ u ∈ S, ∀ v ∈ S, u ≠ v → F.Adj u v) →
    ∃ x, ∃ i ∈ P.D x, S ⊆ Ldes x i
  /-- A distant pair occurs (adjacently) in the word of its label, the sum of its letters. -/
  hits_distant : ∀ u ∈ P.Yset, ∀ v ∈ P.Yset, constH < cdist u v → Hits {u, v} (w (u + v))
  /-- Lemma 4.2: a connector pair occurs in at least `8 H` words. -/
  card_adjSet_connector : ∀ u ∈ P.Yset, ∀ v ∈ P.Yset, u ≠ v → cdist u v ≤ constH →
    ¬ F.Adj u v → 8 * constH ≤ (adjSet w {u, v}).card

/-- The arithmetic of Proposition 4.5, Case 2 (ii): `ℓ - 1 + (s - 2)(a - 1) ≥ 5 ℓ / 4`. -/
theorem mid_arith {l s c A : ℕ} (hs : 3 ≤ s) (hc : 1 ≤ c) (hl : 41 ≤ l)
    (hlsc : l ≤ s * (c + 1)) (hA : l - 1 + c * (s - 2) ≤ A) : 5 * l ≤ 4 * A := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 3 := ⟨s - 3, by omega⟩
  have e : t + 3 - 2 = t + 1 := by omega
  rw [e] at hA
  have key : (t + 3) * (c + 1) + 4 ≤ 4 * (c * (t + 1)) := by
    rcases Nat.lt_or_ge c 8 with h8 | h8
    · have ht : 3 ≤ t := by
        by_contra ht
        have : (t + 3) * (c + 1) ≤ 5 * 8 := Nat.mul_le_mul (by omega) (by omega)
        omega
      nlinarith [Nat.mul_le_mul_left t hc]
    · nlinarith [Nat.mul_le_mul_left t h8]
  omega

namespace WordConstruction

variable {P : Params} (C : WordConstruction P)

/-- A distant pair inside `L` puts its label into `A(L)`. -/
theorem add_mem_adjSet {L : Finset (ZMod P.q)} (hL : L ⊆ P.Yset) {u v : ZMod P.q} (hu : u ∈ L)
    (hv : v ∈ L) (huv : constH < cdist u v) : u + v ∈ adjSet C.w L := by
  rw [mem_adjSet]
  exact (C.hits_distant u (hL hu) v (hL hv) huv).mono (insert_subset hu (singleton_subset_iff.2 hv))

/-- All sums of distant pairs of `L` lie in `A(L)`. -/
theorem farSumset_subset {L : Finset (ZMod P.q)} (hL : L ⊆ P.Yset) :
    restrictedSumset L (nearSet P.q constH) ⊆ adjSet C.w L := by
  intro b hb
  obtain ⟨u, hu, v, hv, huv, rfl⟩ := mem_restrictedSumset_nearSet.1 hb
  exact C.add_mem_adjSet hL hu hv huv

/-- Proposition 4.5, Case 1: `|A(L)| ≥ min {q, 2 ℓ - 4 H - 3}`. -/
theorem card_adjSet_ge_far {L : Finset (ZMod P.q)} (hL : L ⊆ P.Yset) :
    min P.q (2 * L.card - 4 * constH - 3) ≤ (adjSet C.w L).card :=
  (card_farSumset_ge P.q_ne_two L constH).trans (card_le_card (C.farSumset_subset hL))

/-- (W3), last line: if `ℓ ≥ m - 1`, then every word hits `L`. -/
theorem w3_full {L : Finset (ZMod P.q)} (hL : L ⊆ P.Yset) (hm : P.m ≤ L.card + 1) :
    adjSet C.w L = Finset.univ := by
  have := card_nearSet_le (q := P.q) constH
  have h1 : P.q + (nearSet P.q constH).card < 2 * L.card := by
    have := P.ten_n_le_q
    have := P.q_eq_m_add_n
    have := P.large_lit
    have := constH_eq
    omega
  have huniv := restrictedSumset_eq_univ P.q_ne_two h1
  apply Finset.eq_univ_of_forall
  intro b
  apply C.farSumset_subset hL
  rw [huniv]
  exact Finset.mem_univ b

/-- (W3), third line: if `m / 2 < ℓ ≤ m - 2`, then `|A(L)| ≥ ℓ + n`. -/
theorem w3_large {L : Finset (ZMod P.q)} (hL : L ⊆ P.Yset) (h1 : P.m < 2 * L.card)
    (h2 : L.card + 2 ≤ P.m) : L.card + P.n ≤ (adjSet C.w L).card := by
  have hf := C.card_adjSet_ge_far hL
  have := P.ten_n_le_q
  have := P.q_eq_m_add_n
  have := P.large_lit
  have := constH_eq
  rcases min_cases P.q (2 * L.card - 4 * constH - 3) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at hf <;>
    omega

/-- A connector pair inside `L` gives `|A(L)| ≥ 8 H`. -/
theorem card_adjSet_of_connector {L : Finset (ZMod P.q)} (hL : L ⊆ P.Yset) {u v : ZMod P.q}
    (hu : u ∈ L) (hv : v ∈ L) (huv : u ≠ v) (hd : cdist u v ≤ constH) (hF : ¬ C.F.Adj u v) :
    8 * constH ≤ (adjSet C.w L).card :=
  (C.card_adjSet_connector u (hL hu) v (hL hv) huv hd hF).trans
    (card_le_card (adjSet_mono (insert_subset hu (singleton_subset_iff.2 hv))))

/-- Proposition 4.5, Case 2 (i): without connector pairs and with no letter of `L` having two
prescribed neighbours in `L`, `|A(L)| ≥ 2 ℓ - 3 - ⌊ℓ / 2⌋`. -/
theorem card_adjSet_case_i {L : Finset (ZMod P.q)} (hL : L ⊆ P.Yset) (hl : L.card < 6 * constH)
    (hnc : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → cdist u v ≤ constH → C.F.Adj u v)
    (hdeg : ∀ u ∈ L, ∀ v ∈ L, ∀ v' ∈ L, C.F.Adj u v → C.F.Adj u v' → v = v') :
    2 * L.card - 3 ≤ (adjSet C.w L).card + L.card / 2 := by
  classical
  obtain ⟨E, hE⟩ : ∃ E : Finset (ZMod P.q × ZMod P.q),
      E = (L ×ˢ L).filter (fun e => C.F.Adj e.1 e.2) := ⟨_, rfl⟩
  have memE : ∀ e, e ∈ E ↔ (e.1 ∈ L ∧ e.2 ∈ L) ∧ C.F.Adj e.1 e.2 := by
    intro e
    rw [hE, mem_filter, mem_product]
  obtain ⟨Sm, hSm⟩ : ∃ Sm : Finset (ZMod P.q), Sm = E.image (fun e => e.1 + e.2) := ⟨_, rfl⟩
  have hsub : restrictedSumset L {0} ⊆ adjSet C.w L ∪ Sm := by
    intro b hb
    obtain ⟨u, hu, v, hv, huv, rfl⟩ := mem_restrictedSumset_zero.1 hb
    by_cases hF : C.F.Adj u v
    · apply mem_union_right
      rw [hSm]
      exact mem_image.2 ⟨(u, v), (memE _).2 ⟨⟨hu, hv⟩, hF⟩, rfl⟩
    · apply mem_union_left
      apply C.add_mem_adjSet hL hu hv
      by_contra hd
      exact hF (hnc u hu v hv huv (not_lt.1 hd))
  have hEcard : E.card ≤ L.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro e he
      exact ((memE e).1 he).1.1
    · intro e he e' he' hee
      have h1 := (memE e).1 he
      have h2 := (memE e').1 he'
      have h3 : e.2 = e'.2 := by
        apply hdeg e.1 h1.1.1 e.2 h1.1.2 e'.2 h2.1.2 h1.2
        rw [hee]
        exact h2.2
      exact Prod.ext hee h3
  have hfib : 2 * Sm.card ≤ E.card := by
    rw [hSm]
    apply mul_card_image_le_card
    intro b hb
    obtain ⟨e, he, rfl⟩ := mem_image.1 hb
    have h1 := (memE e).1 he
    have hne : e ≠ (e.2, e.1) := fun h => h1.2.ne (congrArg Prod.fst h)
    refine (card_pair hne).symm.le.trans (card_le_card ?_)
    intro f hf
    rw [mem_insert, mem_singleton] at hf
    rw [mem_filter]
    rcases hf with rfl | rfl
    · exact ⟨he, rfl⟩
    · exact ⟨(memE _).2 ⟨⟨h1.1.2, h1.1.1⟩, h1.2.symm⟩, add_comm _ _⟩
  have hRS := card_distinctSumset_ge P.q_ne_two L
  have := card_union_le (adjSet C.w L) Sm
  have := card_le_card hsub
  have := P.large_lit
  have := constH_eq
  rcases min_cases P.q (2 * L.card - 3) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at hRS <;> omega

/-- Proposition 4.5, Case 2 (ii). Without connector pairs, `= ∨ F.Adj` is an equivalence on
`L` whose classes `cls v` are the components of `F[L]`. Let `cls v₀` be a largest class, of size
`s ≥ 2`, and let `c` be the number of other classes. Then `cls v₀` lies in a designated clique,
`ℓ ≤ s (c + 1)`, `|A(L)| ≥ ℓ - 1 + c (s - 2)`, and `c = 0` only if `L = cls v₀`. -/
theorem card_adjSet_case_ii {L : Finset (ZMod P.q)} (hL : L ⊆ P.Yset) (hl : L.card < 6 * constH)
    (hnc : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → cdist u v ≤ constH → C.F.Adj u v)
    (cls : ZMod P.q → Finset (ZMod P.q)) (hcls : ∀ v u, u ∈ cls v ↔ u ∈ L ∧ (u = v ∨ C.F.Adj u v))
    {v₀ : ZMod P.q} (hv₀ : v₀ ∈ L) (hmax : ∀ v ∈ L, (cls v).card ≤ (cls v₀).card)
    (hs : 2 ≤ (cls v₀).card) :
    ∃ x, ∃ i ∈ P.D x, cls v₀ ⊆ C.Ldes x i ∧ ∃ c : ℕ, L.card ≤ (cls v₀).card * (c + 1) ∧
      L.card - 1 + c * ((cls v₀).card - 2) ≤ (adjSet C.w L).card ∧ (c = 0 → cls v₀ = L) := by
  classical
  have := constB_eq
  have := constH_eq
  have := P.large_lit
  have := P.constB_lt_p
  -- the relation `a = b ∨ F.Adj a b` is an equivalence on `L`
  have trans' : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, (a = b ∨ C.F.Adj a b) → (b = c ∨ C.F.Adj b c) →
      (a = c ∨ C.F.Adj a c) := by
    intro a ha b hb c hc h1 h2
    rcases h1 with rfl | h1
    · exact h2
    rcases h2 with rfl | h2
    · exact Or.inr h1
    by_cases hac : a = c
    · exact Or.inl hac
    right
    apply hnc a ha c hc hac
    have := exp_cdist_triangle a b c
    have := C.cdist_le_of_adj a (hL ha) b (hL hb) h1
    have := C.cdist_le_of_adj b (hL hb) c (hL hc) h2
    omega
  have symm' : ∀ a b, (a = b ∨ C.F.Adj a b) → (b = a ∨ C.F.Adj b a) := by
    intro a b h
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  have self_mem : ∀ v ∈ L, v ∈ cls v := fun v hv => (hcls v v).2 ⟨hv, Or.inl rfl⟩
  have cls_sub : ∀ v, cls v ⊆ L := fun v u hu => ((hcls v u).1 hu).1
  have cls_eq : ∀ v ∈ L, ∀ u ∈ cls v, cls u = cls v := by
    intro v hv u hu
    have hu' := (hcls v u).1 hu
    ext t
    rw [hcls, hcls]
    constructor
    · rintro ⟨ht, h⟩
      exact ⟨ht, trans' t ht u hu'.1 v hv h hu'.2⟩
    · rintro ⟨ht, h⟩
      exact ⟨ht, trans' t ht v hv u hu'.1 h (symm' _ _ hu'.2)⟩
  have close : ∀ v ∈ L, ∀ a ∈ cls v, ∀ b ∈ cls v, cdist a b ≤ constB := by
    intro v hv a ha b hb
    have ha' := (hcls v a).1 ha
    have hb' := (hcls v b).1 hb
    rcases trans' a ha'.1 v hv b hb'.1 ha'.2 (symm' _ _ hb'.2) with h | h
    · rw [h, cdist_self]
      exact Nat.zero_le _
    · exact C.cdist_le_of_adj a (hL ha'.1) b (hL hb'.1) h
  have far : ∀ v ∈ L, ∀ v' ∈ L, cls v ≠ cls v' → ∀ a ∈ cls v, ∀ b ∈ cls v',
      constH < cdist a b := by
    intro v hv v' hv' hne a ha b hb
    have ha' := (hcls v a).1 ha
    have hb' := (hcls v' b).1 hb
    have hab : a ≠ b := by
      intro hab
      rw [← hab] at hb
      exact hne ((cls_eq v hv a ha).symm.trans (cls_eq v' hv' a hb))
    have hF : ¬ C.F.Adj a b := by
      intro h
      apply hne
      rw [← cls_eq v hv a ha, ← cls_eq v' hv' b hb]
      exact cls_eq b hb'.1 a ((hcls b a).2 ⟨ha'.1, Or.inr h⟩)
    by_contra hd
    exact hF (hnc a ha'.1 b hb'.1 hab (not_lt.1 hd))
  have hK₀L : cls v₀ ⊆ L := cls_sub v₀
  -- the largest class is a clique, hence inside a designated clique
  obtain ⟨x, i, hi, hK₀des⟩ := C.exists_Ldes_of_clique (cls v₀) (hK₀L.trans hL) hs (by
    intro a ha b hb hab
    have ha' := (hcls v₀ a).1 ha
    have hb' := (hcls v₀ b).1 hb
    rcases trans' a ha'.1 v₀ hv₀ b hb'.1 ha'.2 (symm' _ _ hb'.2) with h | h
    · exact absurd h hab
    · exact h)
  refine ⟨x, i, hi, hK₀des, ?_⟩
  have hAK : adjSet C.w (cls v₀) ⊆ P.D x := by
    intro j hj
    have := adjSet_mono (w := C.w) hK₀des hj
    rw [C.adjSet_Ldes x i hi] at this
    exact mem_of_mem_erase this
  have := C.card_adjSet_of_subset_Ldes x i hi _ hK₀des
  -- the other classes
  obtain ⟨Rst, hRst⟩ : ∃ R, R = L \ cls v₀ := ⟨_, rfl⟩
  have hRstL : Rst ⊆ L := by
    rw [hRst]
    exact sdiff_subset
  obtain ⟨Ks, hKs⟩ : ∃ Ks : Finset (Finset (ZMod P.q)), Ks = Rst.image cls := ⟨_, rfl⟩
  have memKs : ∀ K ∈ Ks, ∃ v ∈ L, v ∉ cls v₀ ∧ K = cls v := by
    intro K hK
    rw [hKs, mem_image] at hK
    obtain ⟨v, hv, rfl⟩ := hK
    rw [hRst, mem_sdiff] at hv
    exact ⟨v, hv.1, hv.2, rfl⟩
  have Ks_ne : ∀ K ∈ Ks, K ≠ cls v₀ := by
    intro K hK
    obtain ⟨v, hv, hv0, rfl⟩ := memKs K hK
    intro h
    exact hv0 (h ▸ self_mem v hv)
  have farK : ∀ K ∈ Ks, ∀ a ∈ cls v₀, ∀ b ∈ K, constH < cdist a b := by
    intro K hK a ha b hb
    have hne := Ks_ne K hK
    obtain ⟨v, hv, -, rfl⟩ := memKs K hK
    exact far v₀ hv₀ v hv hne.symm a ha b hb
  have Ks_sub : ∀ K ∈ Ks, K ⊆ Rst := by
    intro K hK b hb
    obtain ⟨v, hv, hv0, rfl⟩ := memKs K hK
    rw [hRst, mem_sdiff]
    refine ⟨cls_sub v hb, fun hb0 => hv0 ?_⟩
    have h12 : cls v = cls v₀ := (cls_eq v hv b hb).symm.trans (cls_eq v₀ hv₀ b hb0)
    exact h12 ▸ self_mem v hv
  have Rst_eq : Rst = Ks.biUnion id := by
    ext b
    rw [mem_biUnion]
    constructor
    · intro hb
      refine ⟨cls b, ?_, self_mem b (hRstL hb)⟩
      rw [hKs]
      exact mem_image_of_mem cls hb
    · rintro ⟨K, hK, hb⟩
      exact Ks_sub K hK hb
  have Ks_disj : (Ks : Set (Finset (ZMod P.q))).PairwiseDisjoint id := by
    intro K hK K' hK' hne
    obtain ⟨v, hv, -, rfl⟩ := memKs K hK
    obtain ⟨v', hv', -, rfl⟩ := memKs K' hK'
    show Disjoint (cls v) (cls v')
    rw [Finset.disjoint_left]
    intro b hb hb'
    exact hne ((cls_eq v hv b hb).symm.trans (cls_eq v' hv' b hb'))
  have hRst_card : Rst.card = ∑ K ∈ Ks, K.card := by
    rw [Rst_eq, card_biUnion Ks_disj]
    rfl
  have : L.card = (cls v₀).card + Rst.card := by
    rw [hRst, card_sdiff_of_subset hK₀L]
    have := card_le_card hK₀L
    omega
  have hRst_le : Rst.card ≤ (cls v₀).card * Ks.card := by
    rw [hRst_card]
    calc ∑ K ∈ Ks, K.card ≤ ∑ _K ∈ Ks, (cls v₀).card := by
          apply sum_le_sum
          intro K hK
          obtain ⟨v, hv, -, rfl⟩ := memKs K hK
          exact hmax v hv
      _ = (cls v₀).card * Ks.card := by rw [sum_const, smul_eq_mul, mul_comm]
  -- the sumsets `cls v₀ + K` outside `A(cls v₀)`
  have T_sub : ∀ K ∈ Ks, (cls v₀ + K) \ adjSet C.w (cls v₀) ⊆ adjSet C.w L := by
    intro K hK b hb
    obtain ⟨a, ha, u, hu, rfl⟩ := Finset.mem_add.1 (mem_sdiff.1 hb).1
    exact C.add_mem_adjSet hL (hK₀L ha) (hRstL (Ks_sub K hK hu)) (farK K hK a ha u hu)
  have T_card : ∀ K ∈ Ks,
      (cls v₀).card + K.card - 2 ≤ ((cls v₀ + K) \ adjSet C.w (cls v₀)).card := by
    intro K hK
    obtain ⟨v, hv, -, rfl⟩ := memKs K hK
    have := card_le_card hK₀L
    have := card_le_card (cls_sub v)
    have := card_add_ge ⟨v₀, self_mem v₀ hv₀⟩ ⟨v, self_mem v hv⟩ (by omega)
    have hinter : (adjSet C.w (cls v₀) ∩ (cls v₀ + cls v)).card ≤ 1 := by
      apply card_le_one.2
      intro b hb b' hb'
      by_contra hbb
      rw [mem_inter] at hb hb'
      obtain ⟨hb1, hb2⟩ := hb
      obtain ⟨hb1', hb2'⟩ := hb'
      have := P.gap (hAK hb1) (hAK hb1') hbb
      obtain ⟨a, ha, u, hu, rfl⟩ := Finset.mem_add.1 hb2
      obtain ⟨a', ha', u', hu', rfl⟩ := Finset.mem_add.1 hb2'
      have := cdist_add_add_le a a' u u'
      have := close v₀ hv₀ a ha a' ha'
      have := close v hv u hu u' hu'
      omega
    rw [card_sdiff]
    omega
  have T_disj : (Ks : Set (Finset (ZMod P.q))).PairwiseDisjoint
      (fun K => (cls v₀ + K) \ adjSet C.w (cls v₀)) := by
    intro K hK K' hK' hne
    obtain ⟨v, hv, -, rfl⟩ := memKs K hK
    obtain ⟨v', hv', -, rfl⟩ := memKs K' hK'
    show Disjoint ((cls v₀ + cls v) \ adjSet C.w (cls v₀))
      ((cls v₀ + cls v') \ adjSet C.w (cls v₀))
    rw [Finset.disjoint_left]
    intro b hb hb'
    obtain ⟨a, ha, u, hu, rfl⟩ := Finset.mem_add.1 (mem_sdiff.1 hb).1
    obtain ⟨a', ha', u', hu', hb2⟩ := Finset.mem_add.1 (mem_sdiff.1 hb').1
    have := far v hv v' hv' hne u hu u' hu'
    have := close v₀ hv₀ a' ha' a ha
    have : cdist u u' = cdist a' a := by
      unfold cdist
      congr 1
      linear_combination -hb2
    omega
  have hUnion_sub : adjSet C.w (cls v₀) ∪
      Ks.biUnion (fun K => (cls v₀ + K) \ adjSet C.w (cls v₀)) ⊆ adjSet C.w L := by
    apply union_subset (adjSet_mono hK₀L)
    intro b hb
    obtain ⟨K, hK, hb⟩ := mem_biUnion.1 hb
    exact T_sub K hK hb
  have hdisj : Disjoint (adjSet C.w (cls v₀))
      (Ks.biUnion (fun K => (cls v₀ + K) \ adjSet C.w (cls v₀))) := by
    rw [Finset.disjoint_left]
    intro b hb hb'
    obtain ⟨K, -, hb'⟩ := mem_biUnion.1 hb'
    exact (mem_sdiff.1 hb').2 hb
  have hbig := card_le_card hUnion_sub
  rw [card_union_of_disjoint hdisj, card_biUnion T_disj] at hbig
  have hsum : ∑ K ∈ Ks, ((cls v₀).card - 2 + K.card) ≤
      ∑ K ∈ Ks, ((cls v₀ + K) \ adjSet C.w (cls v₀)).card := by
    apply sum_le_sum
    intro K hK
    have := T_card K hK
    omega
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← hRst_card] at hsum
  refine ⟨Ks.card, ?_, ?_, ?_⟩
  · rw [mul_add, mul_one]
    omega
  · omega
  · intro hc
    rw [hc, mul_zero] at hRst_le
    exact eq_of_subset_of_card_le hK₀L (by omega)

/-- Proposition 4.5 for `ℓ < 6 H`: the first two lines of (W3). -/
theorem small_mid {L : Finset (ZMod P.q)} (hL : L ⊆ P.Yset) (hl : L.card < 6 * constH) :
    L.card - 1 ≤ (adjSet C.w L).card ∧
    (41 ≤ L.card → (∀ x, ∀ i ∈ P.D x, P.d x = 41 → C.Ldes x i ≠ L) →
      5 * L.card ≤ 4 * (adjSet C.w L).card) := by
  classical
  have := constH_eq
  by_cases hconn : ∃ u ∈ L, ∃ v ∈ L, u ≠ v ∧ cdist u v ≤ constH ∧ ¬ C.F.Adj u v
  · obtain ⟨u, hu, v, hv, huv, hd, hF⟩ := hconn
    have := C.card_adjSet_of_connector hL hu hv huv hd hF
    constructor
    · omega
    · intro _ _
      omega
  have hnc : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → cdist u v ≤ constH → C.F.Adj u v := by
    intro u hu v hv huv hd
    by_contra hF
    exact hconn ⟨u, hu, v, hv, huv, hd, hF⟩
  by_cases hdeg : ∃ u ∈ L, ∃ v ∈ L, ∃ v' ∈ L, v ≠ v' ∧ C.F.Adj u v ∧ C.F.Adj u v'
  · obtain ⟨u, hu, v, hv, v', hv', hvv, h1, h2⟩ := hdeg
    obtain ⟨cls, hclsdef⟩ : ∃ cls : ZMod P.q → Finset (ZMod P.q),
        cls = fun a => L.filter (fun t => t = a ∨ C.F.Adj t a) := ⟨_, rfl⟩
    have hcls : ∀ a b, b ∈ cls a ↔ b ∈ L ∧ (b = a ∨ C.F.Adj b a) := by
      intro a b
      simp only [hclsdef, mem_filter]
    obtain ⟨v₀, hv₀, hmax⟩ := L.exists_max_image (fun a => (cls a).card) ⟨u, hu⟩
    have hmax' : ∀ v ∈ L, (cls v).card ≤ (cls v₀).card := hmax
    have h3 : 3 ≤ (cls u).card := by
      have hsub : ({u, v, v'} : Finset (ZMod P.q)) ⊆ cls u := by
        intro t ht
        rw [mem_insert, mem_insert, mem_singleton] at ht
        rw [hcls]
        rcases ht with ht | ht | ht
        · exact ⟨ht ▸ hu, Or.inl ht⟩
        · exact ⟨ht ▸ hv, Or.inr (ht ▸ h1.symm)⟩
        · exact ⟨ht ▸ hv', Or.inr (ht ▸ h2.symm)⟩
      have hnot : u ∉ ({v, v'} : Finset (ZMod P.q)) := by
        rw [mem_insert, mem_singleton]
        rintro (h | h)
        · exact h1.ne h
        · exact h2.ne h
      have hc : ({u, v, v'} : Finset (ZMod P.q)).card = 3 := by
        rw [card_insert_of_notMem hnot, card_pair hvv]
      have := card_le_card hsub
      omega
    have h3' := h3.trans (hmax' u hu)
    obtain ⟨x, i, hi, hdes, c, hc1, hc2, hc3⟩ :=
      C.card_adjSet_case_ii hL hl hnc cls hcls hv₀ hmax' (by omega)
    constructor
    · omega
    · intro h41 hexc
      rcases Nat.eq_zero_or_pos c with hc | hc
      · exfalso
        have hLdes : L ⊆ C.Ldes x i := by
          rw [← hc3 hc]
          exact hdes
        have := C.card_Ldes x i hi
        have := P.d_le_41 x
        have := card_le_card hLdes
        have heq : L = C.Ldes x i := eq_of_subset_of_card_le hLdes (by omega)
        exact hexc x i hi (by omega) heq.symm
      · exact mid_arith h3' hc h41 hc1 hc2
  · have hdeg' : ∀ u ∈ L, ∀ v ∈ L, ∀ v' ∈ L, C.F.Adj u v → C.F.Adj u v' → v = v' := by
      intro u hu v hv v' hv' h1 h2
      by_contra hvv
      exact hdeg ⟨u, hu, v, hv, v', hv', hvv, h1, h2⟩
    have := C.card_adjSet_case_i hL hl hnc hdeg'
    refine ⟨?_, fun _ _ => by omega⟩
    rcases Nat.lt_or_ge L.card 3 with h3 | h3
    · rcases Nat.lt_or_ge L.card 2 with h1 | h1
      · omega
      · have h2 : L.card = 2 := by omega
        obtain ⟨u, v, huv, hLuv⟩ := card_eq_two.1 h2
        have hu : u ∈ L := hLuv ▸ mem_insert_self u {v}
        have hv : v ∈ L := hLuv ▸ mem_insert_of_mem (mem_singleton_self v)
        by_cases hF : C.F.Adj u v
        · obtain ⟨x, i, hi, hsub⟩ := C.exists_Ldes_of_clique L hL (by omega) (by
            intro a ha b hb hab
            rw [hLuv, mem_insert, mem_singleton] at ha hb
            rcases ha with ha | ha <;> rcases hb with hb | hb <;> subst ha hb
            · exact absurd rfl hab
            · exact hF
            · exact hF.symm
            · exact absurd rfl hab)
          have := C.card_adjSet_of_subset_Ldes x i hi _ hsub
          omega
        · have hd : constH < cdist u v := by
            by_contra hd
            exact hF (hnc u hu v hv huv (not_lt.1 hd))
          have := card_pos.2 ⟨_, C.add_mem_adjSet hL hu hv hd⟩
          omega
    · omega

/-- (W3), first line: if `ℓ ≤ 40`, then `|A(L)| ≥ ℓ - 1`. -/
theorem w3_small {L : Finset (ZMod P.q)} (hL : L ⊆ P.Yset) (h40 : L.card ≤ 40) :
    L.card - 1 ≤ (adjSet C.w L).card :=
  (C.small_mid hL (by rw [constH_eq]; omega)).1

/-- (W3), second line: if `41 ≤ ℓ ≤ m / 2` and `L` is not a designated `41`-set, then
`|A(L)| ≥ 5 ℓ / 4`. -/
theorem w3_mid {L : Finset (ZMod P.q)} (hL : L ⊆ P.Yset) (h41 : 41 ≤ L.card)
    (hm : 2 * L.card ≤ P.m) (hexc : ∀ x, ∀ i ∈ P.D x, P.d x = 41 → C.Ldes x i ≠ L) :
    5 * L.card ≤ 4 * (adjSet C.w L).card := by
  rcases Nat.lt_or_ge L.card (6 * constH) with h | h
  · exact (C.small_mid hL h).2 h41 hexc
  · have hf := C.card_adjSet_ge_far hL
    have := P.m_le_q
    have := constH_eq
    rcases min_cases P.q (2 * L.card - 4 * constH - 3) with ⟨he, -⟩ | ⟨he, -⟩ <;>
      rw [he] at hf <;> omega

end WordConstruction

end Conjectures.Mathoverflow.KriesellDegreeTwo
