import Conjectures.Cuts.Refutee5c3436d2c0458700fba9da9.WordsConcatExchange

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Luo–Wu, arXiv:2612.38255 (2026).
-/

/-!
# Kriesell degree-two counterexample: Lemma 4.3 (concatenation within a label)

Input (`ConcatInput P`): the prescribed pairs `F` with their labels `lab` (Lemma 4.1) and,
for each label `i`, the four-letter blocks `conn i` as pairs `(s, d)` (Lemma 4.2).  The
block of `(s, d)` under the label `i` with centre `c = i / 2` (`ctr`) is
`(c + s, c - s, c - (s - d), c + (s - d))`.

Output (`ConcatOutput D`, built by `ConcatInput.output`): one word for each label, such that

* every letter is in `Y`, every word has length at least `2`, and consecutive letters differ;
* every position lies in an adjacent pair that occurs only once in the family (W1);
* every distant pair `{u, v}` is adjacent in the word of `u + v`, every prescribed pair is
  adjacent in the word of its label, and every four-letter block is a contiguous subword;
* every adjacent pair in the word of `i` is a distant pair with sum `i`, a prescribed pair
  of label `i`, or a connector pair (`ConcatInput.PairClass`).

The proof applies the exchange argument of `WordsConcatExchange` to one bin after the
other (`ConcatInput.step_bin`, `ConcatInput.exists_label_blocks`).  The last letter of a bin
is the fixed left neighbour of the next bin.
-/

namespace Conjectures.Mathoverflow.KriesellDegreeTwo

namespace ConcatCore

/-! ### Generic facts on adjacent pairs and symmetric pairs -/

section Misc

variable {α : Type*}

theorem adjPairs_subset_append_left (l₁ l₂ : List α) : ∀ e ∈ adjPairs l₁, e ∈ adjPairs (l₁ ++ l₂) := by
  intro e he
  rcases eq_or_ne l₂ [] with rfl | h₂
  · simpa using he
  rcases eq_or_ne l₁ [] with rfl | h₁
  · simp [adjPairs] at he
  rw [adjPairs_append h₁ h₂]
  exact List.mem_append_left _ he

theorem adjPairs_subset_append_right (l₁ l₂ : List α) : ∀ e ∈ adjPairs l₂, e ∈ adjPairs (l₁ ++ l₂) := by
  intro e he
  rcases eq_or_ne l₁ [] with rfl | h₁
  · simpa using he
  rcases eq_or_ne l₂ [] with rfl | h₂
  · simp [adjPairs] at he
  rw [adjPairs_append h₁ h₂]
  exact List.mem_append_right _ (List.mem_cons_of_mem _ he)

theorem adjPairs_subset_flatten : ∀ {bs : List (List α)} {b : List α}, b ∈ bs →
    ∀ e ∈ adjPairs b, e ∈ adjPairs bs.flatten
  | [], _, h => by simp at h
  | c :: rest, b, h => by
    intro e he
    rw [List.flatten_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact adjPairs_subset_append_left _ _ e he
    · exact adjPairs_subset_append_right _ _ e (adjPairs_subset_flatten h e he)

theorem add_cdist_of_eq {q : ℕ} {u v u' v' : ZMod q} (h : s(u, v) = s(u', v')) :
    u + v = u' + v' ∧ cdist u v = cdist u' v' := by
  rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨add_comm _ _, cdist_comm _ _⟩

end Misc

/-! ### The input of Lemma 4.3 -/

section Input

variable (P : Params)

/-- The centre `i / 2` of the label `i`. -/
noncomputable def ctr (i : ZMod P.q) : ZMod P.q := i * (2 : ZMod P.q)⁻¹

theorem two_mul_ctr (i : ZMod P.q) : 2 * ctr P i = i := by
  unfold ctr
  rw [mul_comm, mul_assoc, inv_mul_cancel₀ P.two_ne_zero_zmod, mul_one]

/-- **Input of Lemma 4.3.**  The prescribed pairs `F` with their labels (output of
Lemma 4.1) and, for every label `i`, the four-letter connector blocks given by their pairs
`(s, d)` (output of Lemma 4.2): the block of `(s, d)` under label `i` with centre `c = i / 2`
is `(c + s, c - s, c - (s - d), c + (s - d))`. -/
structure ConcatInput where
  /-- The prescribed pairs. -/
  F : Finset (Sym2 (ZMod P.q))
  /-- The label of a prescribed pair. -/
  lab : Sym2 (ZMod P.q) → ZMod P.q
  /-- The four-letter blocks `(s, d)` of each label. -/
  conn : ZMod P.q → Finset (ℕ × ℕ)
  F_ne : ∀ x y, s(x, y) ∈ F → x ≠ y
  F_Yset : ∀ x y, s(x, y) ∈ F → x ∈ P.Yset
  F_close : ∀ x y, s(x, y) ∈ F → cdist x y < constB
  F_far : ∀ x y, s(x, y) ∈ F → 4 * constH < cdist (2 * x) (lab s(x, y))
  F_deg : ∀ x, (Finset.univ.filter fun y => s(x, y) ∈ F).card ≤ 16000
  F_lab : ∀ i, (F.filter fun e => lab e = i).card ≤ 6400
  conn_d : ∀ i, ∀ sd ∈ conn i, 1 ≤ sd.2 ∧ sd.2 ≤ constH
  conn_lo : ∀ i, ∀ sd ∈ conn i, 3 * constH < sd.1 - sd.2
  conn_hi : ∀ i, ∀ sd ∈ conn i, 10 * sd.1 < P.q
  conn_Yset : ∀ i, ∀ sd ∈ conn i, ∀ y ∈ realize (ctr P i) (.four sd.1 sd.2) true, y ∈ P.Yset
  conn_sep : ∀ i, ∀ sd ∈ conn i, ∀ sd' ∈ conn i, sd ≠ sd' →
    sd.1 + 3 * constH < sd'.1 - sd'.2 ∨ sd'.1 + 3 * constH < sd.1 - sd.2
  conn_mid : ∀ i, ∀ sd ∈ conn i,
    s(pt (ctr P i) false sd.1, pt (ctr P i) false (sd.1 - sd.2)) ∉ F

/-- The radii `s` and `s - d` of a four-letter block. -/
def fourRadii (sd : ℕ × ℕ) : Finset ℕ := {sd.1, sd.1 - sd.2}

/-- The block of a prescribed pair. -/
noncomputable def presItem {q : ℕ} (e : Sym2 (ZMod q)) : Item q :=
  .pres (Quot.out e).1 (Quot.out e).2

theorem mk_out {q : ℕ} (e : Sym2 (ZMod q)) : s((Quot.out e).1, (Quot.out e).2) = e :=
  Quot.out_eq e

/-- The anchor of a special block: the floor of the mean of its first and last radii. -/
def anchor {q : ℕ} (c : ZMod q) (it : Item q) : ℕ := (fRad c it + lRad c it) / 2

namespace ConcatInput

variable {P} (D : ConcatInput P)

/-- Radii used by the four-letter blocks of label `i`. -/
def used (i : ZMod P.q) : Finset ℕ := (D.conn i).biUnion fourRadii

/-- The prescribed pairs of label `i`. -/
noncomputable def presL (i : ZMod P.q) : Finset (Sym2 (ZMod P.q)) :=
  D.F.filter fun e => D.lab e = i

/-- The special blocks of label `i`. -/
noncomputable def specs (i : ZMod P.q) : Finset (Item P.q) :=
  (D.presL i).image presItem ∪ (D.conn i).image fun sd => Item.four sd.1 sd.2

/-- The ordinary radii of label `i`. -/
noncomputable def ordR (i : ZMod P.q) : Finset ℕ :=
  (Finset.Icc Jlo (Jhi P)).filter (OrdOK P (ctr P i) (D.used i))

/-- The special blocks of bin `β` of label `i`. -/
noncomputable def binSp (i : ZMod P.q) (β : ℕ) : Finset (Item P.q) :=
  (D.specs i).filter fun it => binOf P (anchor (ctr P i) it) = β

theorem mem_specs {i : ZMod P.q} {it : Item P.q} : it ∈ D.specs i ↔
    (∃ e ∈ D.F, D.lab e = i ∧ it = presItem e) ∨ (∃ sd ∈ D.conn i, it = .four sd.1 sd.2) := by
  simp only [specs, presL, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro (⟨e, ⟨he, hl⟩, rfl⟩ | ⟨sd, hsd, rfl⟩)
    · exact Or.inl ⟨e, he, hl, rfl⟩
    · exact Or.inr ⟨sd, hsd, rfl⟩
  · rintro (⟨e, he, hl, rfl⟩ | ⟨sd, hsd, rfl⟩)
    · exact Or.inl ⟨e, ⟨he, hl⟩, rfl⟩
    · exact Or.inr ⟨sd, hsd, rfl⟩

theorem isSpec_of_mem_specs {i : ZMod P.q} {it : Item P.q} (h : it ∈ D.specs i) :
    it.isSpec = true ∧ ∀ w, it ≠ .virt w := by
  rcases D.mem_specs.1 h with ⟨e, -, -, rfl⟩ | ⟨sd, -, rfl⟩
  · exact ⟨rfl, fun w h => by cases h⟩
  · exact ⟨rfl, fun w h => by cases h⟩

theorem mem_ordR {i : ZMod P.q} {a : ℕ} : a ∈ D.ordR i ↔
    (Jlo ≤ a ∧ a ≤ Jhi P) ∧ OrdOK P (ctr P i) (D.used i) a := by
  simp [ordR]

/-- Distance bounds for the letters of a prescribed pair. -/
theorem far_rad {x z : ZMod P.q} {i : ZMod P.q} (hF : s(x, z) ∈ D.F) (hlab : D.lab s(x, z) = i) :
    4 * constH < cnorm (2 * (x - ctr P i)) := by
  have h := D.F_far x z hF
  rwa [hlab, cdist, ← two_mul_ctr P i, ← mul_sub] at h

/-- Radii of a prescribed pair: far from the centre, close to each other, equal signs. -/
theorem pres_radii {e : Sym2 (ZMod P.q)} {i : ZMod P.q} (he : e ∈ D.F) (hl : D.lab e = i) :
    let c := ctr P i
    let y := (Quot.out e).1
    let y' := (Quot.out e).2
    (4 * constH < 2 * rrad c y ∧ 4 * constH < P.q - 2 * rrad c y) ∧
    (4 * constH < 2 * rrad c y' ∧ 4 * constH < P.q - 2 * rrad c y') ∧
    rsgn c y = rsgn c y' ∧ (rrad c y - rrad c y') + (rrad c y' - rrad c y) < constB := by
  intro c y y'
  have hF : s(y, y') ∈ D.F := by rw [mk_out]; exact he
  have hF' : s(y', y) ∈ D.F := by rw [Sym2.eq_swap]; exact hF
  have hl1 : D.lab s(y, y') = i := by rw [mk_out]; exact hl
  have hl2 : D.lab s(y', y) = i := by rw [Sym2.eq_swap]; exact hl1
  have h1 := D.far_rad hF hl1
  have h2 := D.far_rad hF' hl2
  have hc := D.F_close y y' hF
  have hq := q_mod_two P
  have hB : constB ≤ 4 * constH := by rw [constB_eq, constH_eq]; omega
  obtain ⟨hs, hr⟩ := pres_sign_rad hq hB h1 h2 hc
  rw [cnorm_two_mul_sub hq] at h1 h2
  exact ⟨⟨lt_of_lt_of_le h1 (min_le_left _ _), lt_of_lt_of_le h1 (min_le_right _ _)⟩,
    ⟨lt_of_lt_of_le h2 (min_le_left _ _), lt_of_lt_of_le h2 (min_le_right _ _)⟩, hs, hr⟩

/-- Every special block has its anchor in `𝒥`, and lies in the window of any bin whose
window contains the anchor. -/
theorem spec_win {i : ZMod P.q} {it : Item P.q} (h : it ∈ D.specs i) :
    (Jlo ≤ anchor (ctr P i) it ∧ anchor (ctr P i) it ≤ Jhi P) ∧
    ∀ l, l ≤ anchor (ctr P i) it → anchor (ctr P i) it < l + 2 * constK →
      Win (ctr P i) l it := by
  have hH := constH_eq
  have hK := constK_eq
  have hB := constB_eq
  have hq := P.large_lit
  rcases D.mem_specs.1 h with ⟨e, he, hl, rfl⟩ | ⟨sd, hsd, rfl⟩
  · obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, -, h5⟩ := D.pres_radii he hl
    simp only [anchor, fRad, lRad, presItem, Jlo, Jhi]
    refine ⟨⟨by omega, by omega⟩, fun l hl1 hl2 => ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩
  · obtain ⟨hd1, hd2⟩ := D.conn_d i sd hsd
    have h3 := D.conn_lo i sd hsd
    have h4 := D.conn_hi i sd hsd
    simp only [anchor, fRad, lRad, Jlo, Jhi]
    refine ⟨⟨by omega, by omega⟩, fun l hl1 hl2 => ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩

/-- At most one four-letter block per bin. -/
theorem card_binSp_le (i : ZMod P.q) (β : ℕ) : (D.binSp i β).card ≤ 6401 := by
  classical
  have hK := constK_eq
  have hH := constH_eq
  have hsub : D.binSp i β ⊆ (D.presL i).image presItem ∪
      ((D.conn i).image fun sd => Item.four sd.1 sd.2).filter
        fun it => binOf P (anchor (ctr P i) it) = β := by
    intro it hit
    obtain ⟨hs, hb⟩ := Finset.mem_filter.1 hit
    rcases Finset.mem_union.1 hs with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h, hb⟩)
  have h1 : ((D.presL i).image presItem).card ≤ 6400 :=
    Finset.card_image_le.trans (D.F_lab i)
  have h2 : (((D.conn i).image fun sd => Item.four sd.1 sd.2).filter
      fun it => binOf P (anchor (ctr P i) it) = β).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
    obtain ⟨hy1, hy2⟩ := Finset.mem_filter.1 hy
    obtain ⟨sd, hsd, rfl⟩ := Finset.mem_image.1 hx1
    obtain ⟨sd', hsd', rfl⟩ := Finset.mem_image.1 hy1
    have hm := D.spec_win (Finset.mem_union_right _ hx1)
    have hm' := D.spec_win (Finset.mem_union_right _ hy1)
    have w1 := mem_window P hm.1.1 hm.1.2
    have w2 := mem_window P hm'.1.1 hm'.1.2
    rw [hx2] at w1
    rw [hy2] at w2
    have wl := window_len P β
    by_contra hne
    have hne' : sd ≠ sd' := fun h => hne (by rw [h])
    have hd := (D.conn_d i sd hsd).1
    have hd' := (D.conn_d i sd' hsd').1
    simp only [anchor, fRad, lRad] at w1 w2
    rcases D.conn_sep i sd hsd sd' hsd' hne' with h | h <;> omega
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

/-- At most two used radii per bin. -/
theorem card_used_le (i : ZMod P.q) {β : ℕ} :
    ((Finset.Ico (lo β) (hi P β)).filter (· ∈ D.used i)).card ≤ 2 := by
  classical
  have hK := constK_eq
  have hH := constH_eq
  have wl := window_len P β
  by_cases hne : ((Finset.Ico (lo β) (hi P β)).filter (· ∈ D.used i)).Nonempty
  · obtain ⟨r0, hr0⟩ := hne
    obtain ⟨hr0w, hr0u⟩ := Finset.mem_filter.1 hr0
    obtain ⟨sd0, hsd0, hr0s⟩ := Finset.mem_biUnion.1 hr0u
    refine (Finset.card_le_card (t := fourRadii sd0) ?_).trans Finset.card_le_two
    intro r hr
    obtain ⟨hrw, hru⟩ := Finset.mem_filter.1 hr
    obtain ⟨sd, hsd, hrs⟩ := Finset.mem_biUnion.1 hru
    by_cases hsdeq : sd = sd0
    · rw [← hsdeq]
      exact hrs
    exfalso
    rw [Finset.mem_Ico] at hrw hr0w
    simp only [fourRadii, Finset.mem_insert, Finset.mem_singleton] at hrs hr0s
    have hd := (D.conn_d i sd hsd).1
    have hd0 := (D.conn_d i sd0 hsd0).1
    rcases D.conn_sep i sd hsd sd0 hsd0 hsdeq with h | h <;>
      rcases hrs with rfl | rfl <;> rcases hr0s with rfl | rfl <;> omega
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
    simp

theorem mem_binOrd_iff {i : ZMod P.q} {β a : ℕ} (hβ : β < nb P) :
    a ∈ binOrd P (ctr P i) (D.used i) β ↔ a ∈ D.ordR i ∧ binOf P a = β := by
  simp only [binOrd, Finset.mem_filter, Finset.mem_Ico, D.mem_ordR]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨j1, j2, j3⟩ := binOf_of_window P hβ h1 h2
    exact ⟨⟨⟨j1, j2⟩, h3⟩, j3⟩
  · rintro ⟨⟨⟨j1, j2⟩, h3⟩, rfl⟩
    exact ⟨mem_window P j1 j2, h3⟩

end ConcatInput

end Input

/-! ### Concatenation within a label -/

section Label

variable {P : Params} (D : ConcatInput P)

namespace ConcatInput

/-- Invariant of the induction over the bins of a label. -/
def Inv (i : ZMod P.q) (β : ℕ) (A : List (Item P.q × Bool)) : Prop :=
  (A.map Prod.fst).Nodup ∧
  (∀ it, it ∈ A.map Prod.fst ↔
    (∃ a, it = .ord a ∧ a ∈ D.ordR i ∧ binOf P a < β) ∨
    (it ∈ D.specs i ∧ binOf P (anchor (ctr P i) it) < β)) ∧
  A.IsChain (JGood D.F (ctr P i))

theorem jgood_of_virt {F : Finset (Sym2 (ZMod P.q))} {c : ZMod P.q} {x y : Item P.q × Bool}
    (h : JGood F c (.virt (some (lSgn c x.1 x.2, lRad c x.1)), true) y) : JGood F c x y := by
  intro u hu w hw
  apply h u _ w hw
  rw [getLast?_realize c x.1 x.2 u hu]
  simp [realize]

/-- One bin of the induction. -/
theorem step_bin (i : ZMod P.q) {β : ℕ} (hβ : β < nb P) (A : List (Item P.q × Bool))
    (hA : D.Inv i β A) (v : Option (Bool × ℕ)) (hvwin : Win (ctr P i) (lo β) (.virt v))
    (hvjoin : ∀ y, JGood D.F (ctr P i) (.virt v, true) y →
      ∀ x ∈ A.getLast?, JGood D.F (ctr P i) x y) :
    ∃ A' : List (Item P.q × Bool), D.Inv i (β + 1) A' ∧
      ∃ x ∈ A'.getLast?, x.1.isSpec = false ∧ lo β ≤ lRad (ctr P i) x.1 ∧
        lRad (ctr P i) x.1 < lo β + 2 * constK := by
  classical
  obtain ⟨hnd, hmemA, hch⟩ := hA
  set rs := (binOrd P (ctr P i) (D.used i) β).toList with hrs
  set sp := (D.binSp i β).toList with hsp
  have hK := constK_eq
  have hH := constH_eq
  have wl := window_len P β
  have hspmem : ∀ s ∈ sp, s ∈ D.specs i ∧ binOf P (anchor (ctr P i) s) = β := fun s hs =>
    Finset.mem_filter.1 (Finset.mem_toList.1 hs)
  have hrsmem : ∀ a ∈ rs, a ∈ D.ordR i ∧ binOf P a = β := fun a ha =>
    (D.mem_binOrd_iff hβ).1 (Finset.mem_toList.1 ha)
  have hrswin : ∀ a ∈ rs, lo β ≤ a ∧ a < hi P β := fun a ha => by
    have := Finset.mem_filter.1 (Finset.mem_toList.1 ha)
    exact Finset.mem_Ico.1 this.1
  have hrsJ : ∀ a ∈ rs, Jlo ≤ a ∧ a ≤ Jhi P := fun a ha => ((D.mem_ordR).1 (hrsmem a ha).1).1
  have hcountO := card_binOrd_ge P (ctr P i) (D.used i) hβ (D.card_used_le i)
  have hcountS := D.card_binSp_le i β
  have hrslen : rs.length = (binOrd P (ctr P i) (D.used i) β).card := Finset.length_toList _
  have hsplen : sp.length = (D.binSp i β).card := Finset.length_toList _
  obtain ⟨Aβ, hperm, hchβ, hlastβ, hneβ⟩ := exists_bin_arrangement D.F 16001
    (fun x => by have := D.F_deg x; omega) (ctr P i) (lSgn (ctr P i) (.virt v) true) v sp rs (lo β)
    (fun s hs => D.isSpec_of_mem_specs (hspmem s hs).1) (Finset.nodup_toList _)
    (Finset.nodup_toList _)
    (fun a ha => rad_bounds P (hrsJ a ha).1 (hrsJ a ha).2)
    (by
      intro it hit
      rcases List.mem_cons.1 hit with rfl | hit
      · exact hvwin
      rcases List.mem_append.1 hit with h | h
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
        have := hrswin a ha
        exact ⟨this.1, by omega⟩
      · obtain ⟨hs1, hs2⟩ := hspmem it h
        have hJ := (D.spec_win hs1).1
        have hw := mem_window P hJ.1 hJ.2
        rw [hs2] at hw
        exact (D.spec_win hs1).2 (lo β) hw.1 (by omega))
    rfl (by omega)
  -- items of the new bin
  have hmemβ : ∀ it, it ∈ Aβ.map Prod.fst ↔
      (∃ a, it = .ord a ∧ a ∈ D.ordR i ∧ binOf P a = β) ∨
      (it ∈ D.specs i ∧ binOf P (anchor (ctr P i) it) = β) := by
    intro it
    rw [hperm.mem_iff, List.mem_append]
    constructor
    · rintro (h | h)
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
        exact Or.inl ⟨a, rfl, hrsmem a ha⟩
      · exact Or.inr (hspmem it h)
    · rintro (⟨a, rfl, ha⟩ | h)
      · exact Or.inl (List.mem_map.2 ⟨a, Finset.mem_toList.2 ((D.mem_binOrd_iff hβ).2 ha), rfl⟩)
      · exact Or.inr (Finset.mem_toList.2 (Finset.mem_filter.2 h))
  have hndβ : (Aβ.map Prod.fst).Nodup := by
    rw [hperm.nodup_iff, List.nodup_append]
    refine ⟨(Finset.nodup_toList _).map fun a b h => Item.ord.inj h, Finset.nodup_toList _, ?_⟩
    intro x hx y hy hxy
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    have := (D.isSpec_of_mem_specs (hspmem y hy).1).1
    rw [← hxy] at this
    simp [Item.isSpec] at this
  refine ⟨A ++ Aβ, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨hnd, hndβ, ?_⟩
    intro x hx y hy hxy
    subst hxy
    rcases (hmemA x).1 hx with ⟨a, rfl, -, ha⟩ | ⟨hs, ha⟩ <;>
      rcases (hmemβ _).1 hy with ⟨b, hb, -, hb'⟩ | ⟨hs', hb'⟩
    · cases hb
      omega
    · exact absurd (D.isSpec_of_mem_specs hs').1 (by simp [Item.isSpec])
    · subst hb
      exact absurd (D.isSpec_of_mem_specs hs).1 (by simp [Item.isSpec])
    · omega
  · intro it
    rw [List.map_append, List.mem_append, hmemA, hmemβ]
    constructor
    · rintro ((⟨a, h1, h2, h3⟩ | ⟨h1, h2⟩) | (⟨a, h1, h2, h3⟩ | ⟨h1, h2⟩))
      · exact Or.inl ⟨a, h1, h2, by omega⟩
      · exact Or.inr ⟨h1, by omega⟩
      · exact Or.inl ⟨a, h1, h2, by omega⟩
      · exact Or.inr ⟨h1, by omega⟩
    · rintro (⟨a, h1, h2, h3⟩ | ⟨h1, h2⟩)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 h3 with h | h
        · exact Or.inl (Or.inl ⟨a, h1, h2, h⟩)
        · exact Or.inr (Or.inl ⟨a, h1, h2, h⟩)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | h
        · exact Or.inl (Or.inr ⟨h1, h⟩)
        · exact Or.inr (Or.inr ⟨h1, h⟩)
  · rw [List.isChain_append]
    refine ⟨hch, (List.isChain_cons.1 hchβ).2, fun x hx y hy => ?_⟩
    exact hvjoin y ((List.isChain_cons.1 hchβ).1 y hy) x hx
  · obtain ⟨x, hx⟩ : ∃ x, Aβ.getLast? = some x :=
      Option.ne_none_iff_exists'.1 fun h => hneβ (List.getLast?_eq_none_iff.1 h)
    have hx' : x ∈ (A ++ Aβ).getLast? := by
      rw [List.getLast?_append, hx]
      exact Option.mem_def.2 rfl
    refine ⟨x, hx', hlastβ x hx, ?_⟩
    have hxm : x.1 ∈ Aβ.map Prod.fst := List.mem_map.2 ⟨x, List.mem_of_getLast? hx, rfl⟩
    rw [hperm.mem_iff, List.mem_append] at hxm
    rcases hxm with h | h
    · obtain ⟨a, ha, hxa⟩ := List.mem_map.1 h
      rw [← hxa]
      have := hrswin a ha
      exact ⟨this.1, by simp only [lRad]; omega⟩
    · exact absurd (D.isSpec_of_mem_specs (hspmem _ h).1).1 (by rw [hlastβ x hx]; simp)

/-- The induction over the bins of a label. -/
theorem exists_label_blocks (i : ZMod P.q) : ∀ β, β ≤ nb P → ∃ A : List (Item P.q × Bool),
    D.Inv i β A ∧ ((A = [] ∧ β = 0) ∨ (0 < β ∧ ∃ x ∈ A.getLast?, x.1.isSpec = false ∧
      lo (β - 1) ≤ lRad (ctr P i) x.1 ∧ lRad (ctr P i) x.1 < lo (β - 1) + 2 * constK))
  | 0, _ => ⟨[], ⟨by simp, by simp, List.IsChain.nil⟩, Or.inl ⟨rfl, rfl⟩⟩
  | β + 1, hβ => by
    obtain ⟨A, hA, hlast⟩ := exists_label_blocks i β (by omega)
    have hK := constK_eq
    have hH := constH_eq
    rcases hlast with ⟨rfl, rfl⟩ | ⟨hβ0, x, hx, hxs, hx1, hx2⟩
    · obtain ⟨A', hA', x, hx, hxs, h1, h2⟩ :=
        D.step_bin i (by omega) [] hA none trivial (fun _ _ _ h => by simp at h)
      exact ⟨A', hA', Or.inr ⟨by omega, x, hx, hxs, by simpa using h1, by simpa using h2⟩⟩
    · have hlo : lo β = lo (β - 1) + constK := by
        simp only [lo, constK_eq]
        omega
      obtain ⟨A', hA', y, hy, hys, h1, h2⟩ :=
        D.step_bin i (by omega) A hA (some (lSgn (ctr P i) x.1 x.2, lRad (ctr P i) x.1))
          (show Near (lo β) (lRad (ctr P i) x.1) from ⟨by omega, by omega⟩)
          (fun y hy x' hx' => by
            obtain rfl := Option.mem_unique hx hx'
            exact jgood_of_virt hy)
      exact ⟨A', hA', Or.inr ⟨by omega, y, hy, hys, by simpa using h1, by simpa using h2⟩⟩

theorem exists_label_list (i : ZMod P.q) : ∃ A : List (Item P.q × Bool),
    (A.map Prod.fst).Nodup ∧
    (∀ it, it ∈ A.map Prod.fst ↔ (∃ a, it = .ord a ∧ a ∈ D.ordR i) ∨ it ∈ D.specs i) ∧
    A.IsChain (JGood D.F (ctr P i)) := by
  obtain ⟨A, ⟨h1, h2, h3⟩, -⟩ := D.exists_label_blocks i (nb P) le_rfl
  refine ⟨A, h1, fun it => ?_, h3⟩
  rw [h2]
  constructor
  · rintro (⟨a, h, ha, -⟩ | ⟨h, -⟩)
    · exact Or.inl ⟨a, h, ha⟩
    · exact Or.inr h
  · rintro (⟨a, h, ha⟩ | h)
    · exact Or.inl ⟨a, h, ha, binOf_lt P a⟩
    · exact Or.inr ⟨h, binOf_lt P _⟩

/-- The arranged blocks of label `i`. -/
noncomputable def blocks (i : ZMod P.q) : List (Item P.q × Bool) :=
  Classical.choose (D.exists_label_list i)

/-- **The words of Lemma 4.3**: the concatenation of the arranged blocks of each label. -/
noncomputable def word (i : ZMod P.q) : List (ZMod P.q) :=
  ((D.blocks i).map fun x => realize (ctr P i) x.1 x.2).flatten

theorem blocks_spec (i : ZMod P.q) :
    ((D.blocks i).map Prod.fst).Nodup ∧
    (∀ it, it ∈ (D.blocks i).map Prod.fst ↔ (∃ a, it = .ord a ∧ a ∈ D.ordR i) ∨ it ∈ D.specs i) ∧
    (D.blocks i).IsChain (JGood D.F (ctr P i)) :=
  Classical.choose_spec (D.exists_label_list i)

end ConcatInput

end Label

/-! ### The words of Lemma 4.3 and their adjacent pairs -/

section Words

variable {P : Params} (D : ConcatInput P)

namespace ConcatInput

/-- Junction pairs: distinct letters, not prescribed, closer than `H`. -/
def JPair (e : Sym2 (ZMod P.q)) : Prop :=
  ∃ u v, e = s(u, v) ∧ u ≠ v ∧ s(u, v) ∉ D.F ∧ cdist u v < constH

/-- The kinds of adjacent pairs in the word of label `i`: a distant pair with sum `i`, a
prescribed pair of label `i`, or a connector pair. -/
def PairClass (i u v : ZMod P.q) : Prop :=
  (constH < cdist u v ∧ u + v = i) ∨ (s(u, v) ∈ D.F ∧ D.lab s(u, v) = i) ∨
  (u ≠ v ∧ cdist u v ≤ constH ∧ s(u, v) ∉ D.F)

/-- The blocks of label `i` as letter lists. -/
noncomputable def blockLists (i : ZMod P.q) : List (List (ZMod P.q)) :=
  (D.blocks i).map fun x => realize (ctr P i) x.1 x.2

theorem word_eq (i : ZMod P.q) : D.word i = (D.blockLists i).flatten := rfl

theorem mem_blocks_item {i : ZMod P.q} {it : Item P.q} (hx : it ∈ (D.blocks i).map Prod.fst) :
    (∃ a, it = .ord a ∧ a ∈ D.ordR i) ∨ it ∈ D.specs i :=
  ((D.blocks_spec i).2.1 it).1 hx

theorem mem_blocks_of {i : ZMod P.q} {it : Item P.q}
    (h : (∃ a, it = .ord a ∧ a ∈ D.ordR i) ∨ it ∈ D.specs i) :
    ∃ x ∈ D.blocks i, x.1 = it := by
  obtain ⟨x, hx, h⟩ := List.mem_map.1 (((D.blocks_spec i).2.1 it).2 h)
  exact ⟨x, hx, h⟩

theorem blockLists_ne_nil (i : ZMod P.q) : ∀ b ∈ D.blockLists i, b ≠ [] := by
  intro b hb
  obtain ⟨⟨it, o⟩, hx, rfl⟩ := List.mem_map.1 hb
  rcases D.mem_blocks_item (List.mem_map.2 ⟨_, hx, rfl⟩) with ⟨a, rfl, -⟩ | h
  · simp [realize]
  · rcases D.mem_specs.1 h with ⟨e, -, -, rfl⟩ | ⟨sd, -, rfl⟩ <;> simp [realize, presItem]

theorem isChain_blockLists (i : ZMod P.q) : (D.blockLists i).IsChain (JRel D.JPair) := by
  unfold blockLists
  rw [List.isChain_map]
  refine (D.blocks_spec i).2.2.imp fun x y h => ?_
  intro u hu v hv
  obtain ⟨h1, h2, h3⟩ := h u hu v hv
  exact ⟨u, v, rfl, h1, h2, h3⟩

theorem mem_word {i : ZMod P.q} {e : Sym2 (ZMod P.q)} (he : e ∈ adjPairs (D.word i)) :
    (∃ it ∈ (D.blocks i).map Prod.fst, e ∈ itemPairs (ctr P i) it) ∨ D.JPair e := by
  rcases mem_adjPairs_flatten (D.blockLists_ne_nil i) (D.isChain_blockLists i) he with
    ⟨b, hb, heb⟩ | h
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
    rw [adjPairs_realize] at heb
    exact Or.inl ⟨x.1, List.mem_map.2 ⟨x, hx, rfl⟩, heb⟩
  · exact Or.inr h

theorem count_word {i : ZMod P.q} {e : Sym2 (ZMod P.q)} (he : ¬ D.JPair e) :
    (adjPairs (D.word i)).count e =
      ∑ it ∈ ((D.blocks i).map Prod.fst).toFinset, (itemPairs (ctr P i) it).count e := by
  have hch : (D.blockLists i).IsChain (JRel (· ≠ e)) :=
    (D.isChain_blockLists i).imp fun b c h u hu v hv hq => he (hq ▸ h u hu v hv)
  rw [word_eq, count_adjPairs_flatten (D.blockLists_ne_nil i) hch,
    List.sum_toFinset _ (D.blocks_spec i).1]
  simp only [blockLists, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  simp [adjPairs_realize]

theorem pairClass_of_eq {i u v u' v' : ZMod P.q} (h : s(u, v) = s(u', v'))
    (hc : D.PairClass i u' v') : D.PairClass i u v := by
  obtain ⟨hs, hd⟩ := add_cdist_of_eq h
  have hne : u' ≠ v' → u ≠ v := by
    rintro h' rfl
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h' (h1.symm.trans h2)
    · exact h' (h2.symm.trans h1)
  rcases hc with h1 | h1 | ⟨h1, h2, h3⟩
  · exact Or.inl (by rw [hs, hd]; exact h1)
  · exact Or.inr (Or.inl (by rw [h]; exact h1))
  · exact Or.inr (Or.inr ⟨hne h1, by rw [hd]; exact h2, by rw [h]; exact h3⟩)

theorem cdist_M {c : ZMod P.q} {a : ℕ} (h1 : Jlo ≤ a) (h2 : a ≤ Jhi P) :
    constH < cdist (pt c true a) (pt c false a) := by
  have := far_of_mem_J P h1 h2
  rw [cdist_pt_opp c (by omega)]
  omega

theorem sum_M (i : ZMod P.q) (a : ℕ) :
    pt (ctr P i) true a + pt (ctr P i) false a = i := by
  have h := two_mul_ctr P i
  rw [pt_true, pt_false]
  linear_combination h

theorem M_eq_iff {c : ZMod P.q} {a b : ℕ} (ha : 1 ≤ a ∧ 2 * a < P.q) (hb : 1 ≤ b ∧ 2 * b < P.q) :
    s(pt c true b, pt c false b) = s(pt c true a, pt c false a) ↔ b = a := by
  constructor
  · intro h
    rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact (pt_inj hb.1 hb.2 ha.1 ha.2 h1).2
    · exact absurd (pt_inj hb.1 hb.2 ha.1 ha.2 h1).1 (by simp)
  · rintro rfl
    rfl

/-- Radius facts for a four-letter block. -/
theorem four_facts {i : ZMod P.q} {sd : ℕ × ℕ} (hsd : sd ∈ D.conn i) :
    (Jlo ≤ sd.1 ∧ sd.1 ≤ Jhi P) ∧ (Jlo ≤ sd.1 - sd.2 ∧ sd.1 - sd.2 ≤ Jhi P) ∧
    sd.1 - sd.2 ≠ sd.1 ∧ 1 ≤ sd.2 ∧ sd.2 ≤ constH := by
  have hH := constH_eq
  have hq := P.large_lit
  obtain ⟨hd1, hd2⟩ := D.conn_d i sd hsd
  have h3 := D.conn_lo i sd hsd
  have h4 := D.conn_hi i sd hsd
  simp only [Jlo, Jhi]
  omega

/-- The middle pair of a four-letter block is a connector pair. -/
theorem mid_facts {i : ZMod P.q} {sd : ℕ × ℕ} (hsd : sd ∈ D.conn i) :
    pt (ctr P i) false sd.1 ≠ pt (ctr P i) false (sd.1 - sd.2) ∧
    cdist (pt (ctr P i) false sd.1) (pt (ctr P i) false (sd.1 - sd.2)) ≤ constH := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6, h7⟩ := D.four_facts hsd
  have r1 := rad_bounds P h1 h2
  have r2 := rad_bounds P h3 h4
  refine ⟨fun h => h5 (pt_inj r1.1 r1.2 r2.1 r2.2 h).2.symm, ?_⟩
  have := cdist_pt_le (ctr P i) false sd.1 (sd.1 - sd.2)
  omega

theorem pairClass_item {i : ZMod P.q} {it : Item P.q} (hit : it ∈ (D.blocks i).map Prod.fst)
    {u v : ZMod P.q} (h : s(u, v) ∈ itemPairs (ctr P i) it) : D.PairClass i u v := by
  have hM : ∀ a, Jlo ≤ a → a ≤ Jhi P →
      D.PairClass i (pt (ctr P i) true a) (pt (ctr P i) false a) := fun a h1 h2 =>
    Or.inl ⟨cdist_M h1 h2, sum_M i a⟩
  rcases D.mem_blocks_item hit with ⟨a, rfl, ha⟩ | hs
  · simp only [itemPairs, List.mem_singleton] at h
    obtain ⟨hJ, -⟩ := (D.mem_ordR).1 ha
    exact D.pairClass_of_eq h (hM a hJ.1 hJ.2)
  rcases D.mem_specs.1 hs with ⟨e, he, hl, rfl⟩ | ⟨sd, hsd, rfl⟩
  · simp only [itemPairs, presItem, List.mem_singleton] at h
    rw [mk_out] at h
    exact Or.inr (Or.inl ⟨by rw [h]; exact he, by rw [h]; exact hl⟩)
  · obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := D.four_facts hsd
    obtain ⟨hm1, hm2⟩ := D.mid_facts hsd
    simp only [itemPairs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h
    · exact D.pairClass_of_eq h (hM _ h1 h2)
    · exact D.pairClass_of_eq h (Or.inr (Or.inr ⟨hm1, hm2, D.conn_mid i sd hsd⟩))
    · exact D.pairClass_of_eq (h.trans Sym2.eq_swap) (hM _ h3 h4)

/-- **Classification of adjacent pairs.** -/
theorem pairClass_word {i u v : ZMod P.q} (h : s(u, v) ∈ adjPairs (D.word i)) :
    D.PairClass i u v := by
  rcases D.mem_word h with ⟨it, hit, h⟩ | ⟨u', v', he, h1, h2, h3⟩
  · exact D.pairClass_item hit h
  · exact D.pairClass_of_eq he (Or.inr (Or.inr ⟨h1, h3.le, h2⟩))

theorem notJ_of_far {e : Sym2 (ZMod P.q)} {u v : ZMod P.q} (he : e = s(u, v))
    (h : constH < cdist u v) : ¬ D.JPair e := by
  rintro ⟨u', v', he', -, -, h'⟩
  rw [he] at he'
  have := (add_cdist_of_eq he').2
  omega

theorem notJ_of_F {e : Sym2 (ZMod P.q)} (he : e ∈ D.F) : ¬ D.JPair e := by
  rintro ⟨u', v', rfl, -, h, -⟩
  exact h he

theorem cdist_F_lt {u v : ZMod P.q} (h : s(u, v) ∈ D.F) : cdist u v < constH := by
  have := D.F_close u v h
  rw [constB_eq] at this
  rw [constH_eq]
  omega

/-- The blocks containing a distant pair of label `i`. -/
theorem M_mem_item {i : ZMod P.q} {a : ℕ} (ha1 : Jlo ≤ a) (ha2 : a ≤ Jhi P) {b : Item P.q}
    (hb : b ∈ (D.blocks i).map Prod.fst)
    (hm : s(pt (ctr P i) true a, pt (ctr P i) false a) ∈ itemPairs (ctr P i) b) :
    (b = .ord a ∧ a ∉ D.used i) ∨ (∃ sd ∈ D.conn i, b = .four sd.1 sd.2 ∧ a ∈ fourRadii sd) := by
  have hra := rad_bounds P ha1 ha2
  have hfar := cdist_M (c := ctr P i) ha1 ha2
  rcases D.mem_blocks_item hb with ⟨a', rfl, ha'⟩ | hs
  · simp only [itemPairs, List.mem_singleton] at hm
    obtain ⟨hJ, -, -, hU⟩ := (D.mem_ordR).1 ha'
    have := (M_eq_iff hra (rad_bounds P hJ.1 hJ.2)).1 hm.symm
    subst this
    exact Or.inl ⟨rfl, hU⟩
  rcases D.mem_specs.1 hs with ⟨e, he, -, rfl⟩ | ⟨sd, hsd, rfl⟩
  · simp only [itemPairs, presItem, List.mem_singleton] at hm
    have hF : s((Quot.out e).1, (Quot.out e).2) ∈ D.F := by rw [mk_out]; exact he
    have h1 := D.cdist_F_lt hF
    have h2 := (add_cdist_of_eq hm).2
    omega
  · obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := D.four_facts hsd
    obtain ⟨-, hm2⟩ := D.mid_facts hsd
    simp only [itemPairs, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm
    · have := (M_eq_iff (rad_bounds P h1 h2) hra).1 hm
      exact Or.inr ⟨sd, hsd, rfl, by simp [fourRadii, this]⟩
    · have := (add_cdist_of_eq hm).2
      omega
    · have := (M_eq_iff (rad_bounds P h3 h4) hra).1 (hm.trans Sym2.eq_swap)
      exact Or.inr ⟨sd, hsd, rfl, by simp [fourRadii, this]⟩

theorem used_unique {i : ZMod P.q} {a : ℕ} {sd sd' : ℕ × ℕ} (hsd : sd ∈ D.conn i)
    (hsd' : sd' ∈ D.conn i) (h : a ∈ fourRadii sd) (h' : a ∈ fourRadii sd') : sd = sd' := by
  by_contra hne
  have hd := (D.conn_d i sd hsd).1
  have hd' := (D.conn_d i sd' hsd').1
  simp only [fourRadii, Finset.mem_insert, Finset.mem_singleton] at h h'
  rcases D.conn_sep i sd hsd sd' hsd' hne with hs | hs <;> omega

/-- The three adjacent pairs of a four-letter block are distinct. -/
theorem four_pairs_nodup {i : ZMod P.q} {sd : ℕ × ℕ} (hsd : sd ∈ D.conn i) :
    (itemPairs (ctr P i) (.four sd.1 sd.2)).Nodup := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, -⟩ := D.four_facts hsd
  obtain ⟨-, hm2⟩ := D.mid_facts hsd
  have c1 := cdist_M (c := ctr P i) h1 h2
  have c3 := cdist_M (c := ctr P i) h3 h4
  have n12 : s(pt (ctr P i) true sd.1, pt (ctr P i) false sd.1) ≠
      s(pt (ctr P i) false sd.1, pt (ctr P i) false (sd.1 - sd.2)) := fun h => by
    have := (add_cdist_of_eq h).2
    omega
  have n13 : s(pt (ctr P i) true sd.1, pt (ctr P i) false sd.1) ≠
      s(pt (ctr P i) false (sd.1 - sd.2), pt (ctr P i) true (sd.1 - sd.2)) := fun h =>
    h5 ((M_eq_iff (rad_bounds P h1 h2) (rad_bounds P h3 h4)).1 (h.trans Sym2.eq_swap).symm)
  have n23 : s(pt (ctr P i) false sd.1, pt (ctr P i) false (sd.1 - sd.2)) ≠
      s(pt (ctr P i) false (sd.1 - sd.2), pt (ctr P i) true (sd.1 - sd.2)) := fun h => by
    have := (add_cdist_of_eq h).2
    rw [cdist_comm (pt (ctr P i) false (sd.1 - sd.2))] at this
    omega
  refine List.nodup_cons.2 ⟨fun h => ?_, List.nodup_cons.2 ⟨fun h => ?_, List.nodup_singleton _⟩⟩
  · rcases List.mem_cons.1 h with h | h
    · exact n12 h
    rcases List.mem_cons.1 h with h | h
    · exact n13 h
    · simp at h
  · rcases List.mem_cons.1 h with h | h
    · exact n23 h
    · simp at h

/-- Distant pairs are private. -/
theorem occ_M {i : ZMod P.q} {a : ℕ} (ha1 : Jlo ≤ a) (ha2 : a ≤ Jhi P)
    (hY1 : pt (ctr P i) true a ∈ P.Yset) (hY2 : pt (ctr P i) false a ∈ P.Yset) :
    occ D.word s(pt (ctr P i) true a, pt (ctr P i) false a) = 1 := by
  classical
  have hra := rad_bounds P ha1 ha2
  have hfar := cdist_M (c := ctr P i) ha1 ha2
  unfold occ
  rw [Finset.sum_eq_single i]
  · rw [D.count_word (D.notJ_of_far rfl hfar)]
    by_cases hu : a ∈ D.used i
    · obtain ⟨sd, hsd, has⟩ := Finset.mem_biUnion.1 hu
      have hmem : Item.four sd.1 sd.2 ∈ ((D.blocks i).map Prod.fst).toFinset := by
        rw [List.mem_toFinset, (D.blocks_spec i).2.1]
        exact Or.inr (D.mem_specs.2 (Or.inr ⟨sd, hsd, rfl⟩))
      rw [Finset.sum_eq_single_of_mem _ hmem]
      · refine List.count_eq_one_of_mem (D.four_pairs_nodup hsd) ?_
        simp only [fourRadii, Finset.mem_insert, Finset.mem_singleton] at has
        rcases has with rfl | rfl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons.2 (Or.inl Sym2.eq_swap)))
      · intro b hb hne
        rw [List.count_eq_zero]
        intro hm
        rcases D.M_mem_item ha1 ha2 (List.mem_toFinset.1 hb) hm with ⟨-, hU⟩ | ⟨sd', hsd', rfl, h'⟩
        · exact hU hu
        · exact hne (by rw [D.used_unique hsd' hsd h' has])
    · have hmem : Item.ord a ∈ ((D.blocks i).map Prod.fst).toFinset := by
        rw [List.mem_toFinset, (D.blocks_spec i).2.1]
        exact Or.inl ⟨a, rfl, (D.mem_ordR).2 ⟨⟨ha1, ha2⟩, hY1, hY2, hu⟩⟩
      rw [Finset.sum_eq_single_of_mem _ hmem]
      · simp [itemPairs]
      · intro b hb hne
        rw [List.count_eq_zero]
        intro hm
        rcases D.M_mem_item ha1 ha2 (List.mem_toFinset.1 hb) hm with ⟨rfl, -⟩ | ⟨sd', hsd', -, h'⟩
        · exact hne rfl
        · exact hu (Finset.mem_biUnion.2 ⟨sd', hsd', h'⟩)
  · intro j _ hji
    rw [List.count_eq_zero]
    intro hm
    rcases D.pairClass_word hm with ⟨-, hsum⟩ | ⟨hF, -⟩ | ⟨-, hd, -⟩
    · exact hji (hsum.symm.trans (sum_M i a))
    · have := D.cdist_F_lt hF
      omega
    · omega
  · intro h
    exact absurd (Finset.mem_univ _) h

end ConcatInput

end Words

/-! ### Lemma 4.3: the output -/

section Output

variable {P : Params}

/-- **Output of Lemma 4.3.**  Words over `Y`, one per label, with distinct consecutive letters,
every position in a private pair (W1), every distant pair `{u, v}` adjacent in the word of
`u + v`, every prescribed pair adjacent in the word of its label, every four-letter block a
contiguous subword, and every adjacent pair of one of the three kinds of `PairClass`. -/
structure ConcatOutput (D : ConcatInput P) where
  /-- The words. -/
  w : ZMod P.q → List (ZMod P.q)
  mem_Yset : ∀ i, ∀ y ∈ w i, y ∈ P.Yset
  two_le_length : ∀ i, 2 ≤ (w i).length
  ne_succ : ∀ i (s : ℕ) (hs : s + 1 < (w i).length), (w i)[s] ≠ (w i)[s + 1]
  priv : ∀ i (s : ℕ) (hs : s < (w i).length), ∃ s' : ℕ, ∃ hs' : s' < (w i).length,
    (s' + 1 = s ∨ s + 1 = s') ∧ occ w s((w i)[s], (w i)[s']) = 1
  distant : ∀ u v, u ∈ P.Yset → v ∈ P.Yset → constH < cdist u v →
    s(u, v) ∈ adjPairs (w (u + v))
  pres : ∀ e ∈ D.F, e ∈ adjPairs (w (D.lab e))
  four : ∀ i, ∀ sd ∈ D.conn i, realize (ctr P i) (.four sd.1 sd.2) true <:+: w i
  classify : ∀ i u v, s(u, v) ∈ adjPairs (w i) → D.PairClass i u v

namespace ConcatInput

variable (D : ConcatInput P)

/-- Prescribed pairs are private. -/
theorem occ_pres {e : Sym2 (ZMod P.q)} (he : e ∈ D.F) : occ D.word e = 1 := by
  classical
  unfold occ
  rw [Finset.sum_eq_single (D.lab e)]
  · rw [D.count_word (D.notJ_of_F he)]
    have hmem : presItem e ∈ ((D.blocks (D.lab e)).map Prod.fst).toFinset := by
      rw [List.mem_toFinset, (D.blocks_spec _).2.1]
      exact Or.inr (D.mem_specs.2 (Or.inl ⟨e, he, rfl, rfl⟩))
    rw [Finset.sum_eq_single_of_mem _ hmem]
    · simp [itemPairs, presItem, mk_out]
    · intro b hb hne
      rw [List.count_eq_zero]
      intro hm
      apply hne
      rcases D.mem_blocks_item (List.mem_toFinset.1 hb) with ⟨a, rfl, ha⟩ | hs
      · simp only [itemPairs, List.mem_singleton] at hm
        obtain ⟨hJ, -⟩ := (D.mem_ordR).1 ha
        have h1 := cdist_M (c := ctr P (D.lab e)) hJ.1 hJ.2
        have h2 := D.cdist_F_lt (hm ▸ he)
        omega
      rcases D.mem_specs.1 hs with ⟨e', -, -, rfl⟩ | ⟨sd, hsd, rfl⟩
      · simp only [itemPairs, presItem, List.mem_singleton] at hm
        rw [mk_out] at hm
        rw [hm]
      · obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := D.four_facts hsd
        simp only [itemPairs, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with hm | hm | hm
        · have := D.cdist_F_lt (hm ▸ he)
          have := cdist_M (c := ctr P (D.lab e)) h1 h2
          omega
        · exact absurd (hm ▸ he) (D.conn_mid _ sd hsd)
        · rw [Sym2.eq_swap] at hm
          have := D.cdist_F_lt (hm ▸ he)
          have := cdist_M (c := ctr P (D.lab e)) h3 h4
          omega
  · intro j _ hj
    rw [List.count_eq_zero]
    intro hm
    rw [← mk_out e] at hm he
    rcases D.pairClass_word hm with ⟨hd, -⟩ | ⟨-, hl⟩ | ⟨-, -, hF⟩
    · have := D.cdist_F_lt he
      omega
    · rw [mk_out] at hl
      exact hj hl.symm
    · exact hF he
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem word_mem_Yset (i : ZMod P.q) : ∀ y ∈ D.word i, y ∈ P.Yset := by
  intro y hy
  rw [word_eq, List.mem_flatten] at hy
  obtain ⟨b, hb, hyb⟩ := hy
  obtain ⟨⟨it, o⟩, hx, rfl⟩ := List.mem_map.1 hb
  rcases D.mem_blocks_item (List.mem_map.2 ⟨_, hx, rfl⟩) with ⟨a, rfl, ha⟩ | hs
  · obtain ⟨-, h1, h2, -⟩ := (D.mem_ordR).1 ha
    simp only [realize, List.mem_cons, List.not_mem_nil, or_false] at hyb
    rcases hyb with rfl | rfl <;> cases o
    · exact h2
    · exact h1
    · exact h1
    · exact h2
  rcases D.mem_specs.1 hs with ⟨e, he, -, rfl⟩ | ⟨sd, hsd, rfl⟩
  · simp only [realize, presItem, List.mem_cons, List.not_mem_nil, or_false] at hyb
    have hF : s((Quot.out e).1, (Quot.out e).2) ∈ D.F := by rw [mk_out]; exact he
    rcases hyb with rfl | rfl
    · exact D.F_Yset _ _ hF
    · exact D.F_Yset _ _ (by rw [Sym2.eq_swap]; exact hF)
  · exact D.conn_Yset i sd hsd y hyb

theorem isChain_ne_word (i : ZMod P.q) : (D.word i).IsChain (· ≠ ·) := by
  rw [word_eq, List.isChain_flatten (fun h => D.blockLists_ne_nil i [] h rfl)]
  refine ⟨?_, (D.isChain_blockLists i).imp fun b c h x hx y hy hxy => ?_⟩
  · intro b hb
    obtain ⟨⟨it, o⟩, hx, rfl⟩ := List.mem_map.1 hb
    rcases D.mem_blocks_item (List.mem_map.2 ⟨_, hx, rfl⟩) with ⟨a, rfl, ha⟩ | hs
    · obtain ⟨hJ, -⟩ := (D.mem_ordR).1 ha
      have r := rad_bounds P hJ.1 hJ.2
      simp only [realize, List.isChain_cons_cons, List.isChain_singleton, and_true]
      intro h
      have := (pt_inj r.1 r.2 r.1 r.2 h).1
      cases o <;> simp at this
    rcases D.mem_specs.1 hs with ⟨e, he, -, rfl⟩ | ⟨sd, hsd, rfl⟩
    · simp only [realize, presItem, List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact D.F_ne _ _ (by rw [mk_out]; exact he)
    · obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := D.four_facts hsd
      have r1 := rad_bounds P h1 h2
      have r2 := rad_bounds P h3 h4
      obtain ⟨hm1, -⟩ := D.mid_facts hsd
      simp only [realize, List.isChain_cons_cons, List.isChain_singleton, and_true]
      refine ⟨fun h => ?_, hm1, fun h => ?_⟩
      · exact absurd (pt_inj r1.1 r1.2 r1.1 r1.2 h).1 (by simp)
      · exact absurd (pt_inj r2.1 r2.2 r2.1 r2.2 h).1 (by simp)
  · obtain ⟨u, v, he, huv, -, -⟩ := h x hx y hy
    subst hxy
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact huv rfl

/-- (W1): every position lies in a private pair. -/
theorem covered_word (i : ZMod P.q) : Covered (fun e => occ D.word e = 1) (D.word i) := by
  rw [word_eq]
  apply covered_flatten
  intro b hb
  obtain ⟨⟨it, o⟩, hx, rfl⟩ := List.mem_map.1 hb
  rcases D.mem_blocks_item (List.mem_map.2 ⟨_, hx, rfl⟩) with ⟨a, rfl, ha⟩ | hs
  · obtain ⟨hJ, h1, h2, -⟩ := (D.mem_ordR).1 ha
    have hocc := D.occ_M hJ.1 hJ.2 h1 h2
    apply covered_pair
    cases o
    · show occ D.word s(pt (ctr P i) false a, pt (ctr P i) true a) = 1
      rw [Sym2.eq_swap]
      exact hocc
    · exact hocc
  rcases D.mem_specs.1 hs with ⟨e, he, -, rfl⟩ | ⟨sd, hsd, rfl⟩
  · apply covered_pair
    show occ D.word s((Quot.out e).1, (Quot.out e).2) = 1
    rw [mk_out]
    exact D.occ_pres he
  · obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := D.four_facts hsd
    have hY := D.conn_Yset i sd hsd
    apply covered_four
    · exact D.occ_M h1 h2 (hY _ (by simp [realize])) (hY _ (by simp [realize]))
    · show occ D.word s(pt (ctr P i) false (sd.1 - sd.2), pt (ctr P i) true (sd.1 - sd.2)) = 1
      rw [Sym2.eq_swap]
      exact D.occ_M h3 h4 (hY _ (by simp [realize])) (hY _ (by simp [realize]))

private theorem mem_flatten_sub {α : Type*} {bs : List (List α)} {b : List α} (h : b ∈ bs) :
    b <:+: bs.flatten := by
  obtain ⟨l₁, l₂, hbs⟩ := List.append_of_mem h
  rw [hbs]
  exact ⟨l₁.flatten, l₂.flatten, by simp [List.append_assoc]⟩

theorem two_le_word (i : ZMod P.q) : 2 ≤ (D.word i).length := by
  obtain ⟨a, ha⟩ : (D.ordR i).Nonempty := by
    have h0 := card_binOrd_ge P (ctr P i) (D.used i) (nb_pos P) (D.card_used_le i)
    have hK := constK_eq
    obtain ⟨a, ha⟩ := Finset.card_pos.1
      (by omega : 0 < (binOrd P (ctr P i) (D.used i) 0).card)
    exact ⟨a, ((D.mem_binOrd_iff (nb_pos P)).1 ha).1⟩
  obtain ⟨x, hx, hx1⟩ := D.mem_blocks_of (Or.inl ⟨a, rfl, ha⟩)
  have hinf : realize (ctr P i) x.1 x.2 <:+: D.word i :=
    mem_flatten_sub (List.mem_map.2 ⟨x, hx, rfl⟩)
  have := hinf.length_le
  rw [hx1] at this
  simpa [realize] using this

theorem mem_word_of_item {i : ZMod P.q} {x : Item P.q × Bool} (hx : x ∈ D.blocks i)
    {e : Sym2 (ZMod P.q)} (he : e ∈ itemPairs (ctr P i) x.1) : e ∈ adjPairs (D.word i) := by
  rw [word_eq]
  refine adjPairs_subset_flatten (List.mem_map.2 ⟨x, hx, rfl⟩) _ ?_
  rw [adjPairs_realize]
  exact he

/-- Every distant pair `{u, v}` is adjacent in the word of `u + v`. -/
theorem distant_word {u v : ZMod P.q} (hu : u ∈ P.Yset) (hv : v ∈ P.Yset)
    (h : constH < cdist u v) : s(u, v) ∈ adjPairs (D.word (u + v)) := by
  obtain ⟨i, hi⟩ : ∃ i, u + v = i := ⟨_, rfl⟩
  rw [hi]
  have hq := q_mod_two P
  have hlt := two_mul_rrad_lt hq (ctr P i) u
  have hu' := pt_rsgn_rrad (ctr P i) u
  have hv' := eq_pt_of_add_eq (ctr P i) u v (by rw [two_mul_ctr, hi])
  generalize rsgn (ctr P i) u = ε at hu' hv'
  generalize rrad (ctr P i) u = a at hu' hv' hlt
  subst hu' hv'
  have hJ : Jlo ≤ a ∧ a ≤ Jhi P := by
    apply mem_J_of_far P
    cases ε
    · rw [Bool.not_false, cdist_comm, cdist_pt_opp _ (by omega)] at h
      omega
    · rw [Bool.not_true, cdist_pt_opp _ (by omega)] at h
      omega
  have hM : s(pt (ctr P i) ε a, pt (ctr P i) (!ε) a) =
      s(pt (ctr P i) true a, pt (ctr P i) false a) := by
    cases ε
    · exact Sym2.eq_swap
    · rfl
  have hY : pt (ctr P i) true a ∈ P.Yset ∧ pt (ctr P i) false a ∈ P.Yset := by
    cases ε
    · exact ⟨hv, hu⟩
    · exact ⟨hu, hv⟩
  rw [hM]
  by_cases hus : a ∈ D.used i
  · obtain ⟨sd, hsd, has⟩ := Finset.mem_biUnion.1 hus
    obtain ⟨x, hx, hx1⟩ :=
      D.mem_blocks_of (i := i) (Or.inr (D.mem_specs.2 (Or.inr ⟨sd, hsd, rfl⟩)))
    refine D.mem_word_of_item hx ?_
    rw [hx1]
    simp only [fourRadii, Finset.mem_insert, Finset.mem_singleton] at has
    rcases has with rfl | rfl
    · simp [itemPairs]
    · exact List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons.2 (Or.inl Sym2.eq_swap)))
  · obtain ⟨x, hx, hx1⟩ :=
      D.mem_blocks_of (i := i) (Or.inl ⟨a, rfl, (D.mem_ordR).2 ⟨hJ, hY.1, hY.2, hus⟩⟩)
    refine D.mem_word_of_item hx ?_
    rw [hx1]
    simp [itemPairs]

/-- Every prescribed pair is adjacent in the word of its label. -/
theorem pres_word {e : Sym2 (ZMod P.q)} (he : e ∈ D.F) : e ∈ adjPairs (D.word (D.lab e)) := by
  obtain ⟨x, hx, hx1⟩ :=
    D.mem_blocks_of (i := D.lab e) (Or.inr (D.mem_specs.2 (Or.inl ⟨e, he, rfl, rfl⟩)))
  refine D.mem_word_of_item hx ?_
  rw [hx1]
  simp [itemPairs, presItem, mk_out]

/-- Every four-letter block is a contiguous subword of the word of its label. -/
theorem four_word {i : ZMod P.q} {sd : ℕ × ℕ} (hsd : sd ∈ D.conn i) :
    realize (ctr P i) (.four sd.1 sd.2) true <:+: D.word i := by
  obtain ⟨x, hx, hx1⟩ :=
    D.mem_blocks_of (i := i) (Or.inr (D.mem_specs.2 (Or.inr ⟨sd, hsd, rfl⟩)))
  have h : realize (ctr P i) x.1 x.2 <:+: D.word i :=
    mem_flatten_sub (List.mem_map.2 ⟨x, hx, rfl⟩)
  rw [hx1] at h
  exact h

/-- **Lemma 4.3.**  The words obtained by concatenating, label by label, the bins arranged by
the exchange argument. -/
noncomputable def output : ConcatOutput D where
  w := D.word
  mem_Yset := D.word_mem_Yset
  two_le_length := D.two_le_word
  ne_succ := fun i s hs => List.isChain_iff_getElem.1 (D.isChain_ne_word i) s hs
  priv := fun i => D.covered_word i
  distant := fun _ _ hu hv h => D.distant_word hu hv h
  pres := fun _ he => D.pres_word he
  four := fun _ _ hsd => D.four_word hsd
  classify := fun _ _ _ h => D.pairClass_word h

/-- **Lemma 4.3**, as an existence statement. -/
theorem exists_output : Nonempty (ConcatOutput D) := ⟨D.output⟩

end ConcatInput

end Output

end ConcatCore

end Conjectures.Mathoverflow.KriesellDegreeTwo
