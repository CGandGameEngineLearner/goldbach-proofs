import Conjectures.Cuts.Refutee5c3436d2c0458700fba9da9.Params

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Luo–Wu, arXiv:2612.38255 (2026).
-/

/-!
# Kriesell degree-two counterexample: endpoint incidences (Lemma 2.1)

For the endpoint sets `E i` of `Params.lean` we prove Lemma 2.1 of Luo–Wu:

* `d_eq` : every hub `x ∈ X` has `d x = 40 ∨ d x = 41`;
* `card_D_inter_le_one` : `|D x ∩ D x'| ≤ 1` for `x ≠ x'`;
* `gap` : two distinct labels of the same `D x` have circular distance `> p / 3`;
* `card_DZ_ge` : `|D(Z)| ≥ max (10 |Z|, 40 |Z| - C(|Z|, 2))`.

We also record `sum_d : ∑ x, d x = 4 q` (each label lies in exactly four sets `D x`).
-/

namespace Conjectures.Mathoverflow.KriesellDegreeTwo

namespace Params

variable (P : Params)

/-! ### Layers inside one `D x` -/

/-- Inside one `D x`, a label is determined by its layer. -/
theorem layer_injOn (x : P.X) : Set.InjOn P.layer (P.D x : Set (ZMod P.q)) := by
  intro i hi i' hi' hlay
  simp only [Finset.mem_coe] at hi hi'
  rw [mem_D_iff] at hi hi'
  have hrem : ((P.rem i : ℕ) : ZMod P.p) = ((P.rem i' : ℕ) : ZMod P.p) := by
    have e1 : ((P.rem i : ℕ) : ZMod P.p) =
        x.2 - ((P.layer i * (P.h + x.1.val) : ℕ) : ZMod P.p) := by
      rw [← hi]; push_cast; ring
    have e2 : ((P.rem i' : ℕ) : ZMod P.p) =
        x.2 - ((P.layer i' * (P.h + x.1.val) : ℕ) : ZMod P.p) := by
      rw [← hi']; push_cast; ring
    rw [e1, e2, hlay]
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (P.rem_lt i),
    Nat.mod_eq_of_lt (P.rem_lt i')] at hrem
  apply ZMod.val_injective
  rw [P.val_eq i, P.val_eq i', hlay, hrem]

/-- Every layer `a < 40` contains a label of `D x`. -/
theorem exists_mem_D_of_layer (x : P.X) {a : ℕ} (ha : a < 40) :
    ∃ i ∈ P.D x, P.layer i = a := by
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = (x.2 - ((a * (P.h + x.1.val) : ℕ) : ZMod P.p)).val :=
    ⟨_, rfl⟩
  have hbp : b < P.p := by rw [hb]; exact ZMod.val_lt _
  have hlt : a * P.p + b < P.q := by
    have h1 : a * P.p ≤ 39 * P.p := Nat.mul_le_mul_right _ (by omega)
    have := P.p_le_q
    omega
  have hl : P.layer ((a * P.p + b : ℕ) : ZMod P.q) = a := by
    unfold layer
    rw [ZMod.val_natCast_of_lt hlt, Nat.add_comm, Nat.add_mul_div_right _ _ P.p_pos,
      Nat.div_eq_of_lt hbp, Nat.zero_add]
  have hr : P.rem ((a * P.p + b : ℕ) : ZMod P.q) = b := by
    unfold rem
    rw [ZMod.val_natCast_of_lt hlt, Nat.add_comm, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hbp]
  refine ⟨((a * P.p + b : ℕ) : ZMod P.q), ?_, hl⟩
  rw [mem_D_iff, hl, hr]
  push_cast
  rw [hb, ZMod.natCast_zmod_val]
  push_cast
  ring

/-- Lemma 2.1, first part: `40 ≤ d x`. -/
theorem forty_le_d (x : P.X) : 40 ≤ P.d x := by
  unfold d
  rw [← Finset.card_image_of_injOn (P.layer_injOn x)]
  have : Finset.range 40 ⊆ (P.D x).image P.layer := by
    intro a ha
    rw [Finset.mem_range] at ha
    obtain ⟨i, hi, hia⟩ := P.exists_mem_D_of_layer x ha
    exact Finset.mem_image.2 ⟨i, hi, hia⟩
  simpa using Finset.card_le_card this

/-- Lemma 2.1, first part: `d x ≤ 41`. -/
theorem d_le_41 (x : P.X) : P.d x ≤ 41 := by
  unfold d
  rw [← Finset.card_image_of_injOn (P.layer_injOn x)]
  have : (P.D x).image P.layer ⊆ Finset.range 41 := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    have := P.layer_le i
    rw [Finset.mem_range]
    omega
  simpa using Finset.card_le_card this

/-- **Lemma 2.1** (degrees): `d x ∈ {40, 41}`. -/
theorem d_eq (x : P.X) : P.d x = 40 ∨ P.d x = 41 := by
  have := P.forty_le_d x
  have := P.d_le_41 x
  omega

theorem D_nonempty (x : P.X) : (P.D x).Nonempty := by
  rw [← Finset.card_pos]
  have := P.forty_le_d x
  unfold d at this
  omega

theorem card_D_erase {x : P.X} {i : ZMod P.q} (hi : i ∈ P.D x) :
    ((P.D x).erase i).card = P.d x - 1 :=
  Finset.card_erase_of_mem hi

/-! ### Two hubs share at most one label -/

/-- **Lemma 2.1** (intersections): `|D x ∩ D x'| ≤ 1` for `x ≠ x'`. -/
theorem card_D_inter_le_one {x x' : P.X} (hxx : x ≠ x') : (P.D x ∩ P.D x').card ≤ 1 := by
  rw [Finset.card_le_one]
  intro i hi i' hi'
  rw [Finset.mem_inter] at hi hi'
  obtain ⟨hix, hix'⟩ := hi
  obtain ⟨hi'x, hi'x'⟩ := hi'
  have e1 := P.mem_D_iff.1 hix
  have e2 := P.mem_D_iff.1 hix'
  have e3 := P.mem_D_iff.1 hi'x
  have e4 := P.mem_D_iff.1 hi'x'
  have hj : x.1 ≠ x'.1 := by
    intro hj
    apply hxx
    have e1' := e1
    rw [hj] at e1'
    exact Prod.ext hj (e1'.symm.trans e2)
  -- subtract the four congruences
  have key : (((P.layer i : ℤ) - P.layer i') * ((x.1.val : ℤ) - x'.1.val) : ℤ) = 0 := by
    have hz : ((((P.layer i : ℤ) - P.layer i') * ((x.1.val : ℤ) - x'.1.val) : ℤ) : ZMod P.p)
        = 0 := by
      push_cast at e1 e2 e3 e4 ⊢
      linear_combination e1 - e3 - e2 + e4
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
    apply Int.eq_zero_of_abs_lt_dvd hz
    have h1 := P.layer_le i
    have h2 := P.layer_le i'
    have h3 := x.1.isLt
    have h4 := x'.1.isLt
    have h5 := P.p_large_lit
    have hA : |((P.layer i : ℤ) - P.layer i')| ≤ 40 := by
      rw [abs_le]
      constructor <;> omega
    have hJ : |((x.1.val : ℤ) - x'.1.val)| ≤ 3 := by
      rw [abs_le]
      constructor <;> omega
    rw [abs_mul]
    calc |((P.layer i : ℤ) - P.layer i')| * |((x.1.val : ℤ) - x'.1.val)|
        ≤ 40 * 3 := mul_le_mul hA hJ (abs_nonneg _) (by norm_num)
      _ < (P.p : ℤ) := by omega
  rcases mul_eq_zero.1 key with h | h
  · exact P.layer_injOn x (Finset.mem_coe.2 hix) (Finset.mem_coe.2 hi'x) (by omega)
  · exfalso
    apply hj
    apply Fin.ext
    omega

/-! ### Label gaps -/

/-- The core arithmetic of the gap estimate, for two labels `i.val < i'.val` of one `D x`:
both the forward and the backward circular gap exceed `p / 3`. -/
theorem gap_lt {x : P.X} {i i' : ZMod P.q} (hi : i ∈ P.D x) (hi' : i' ∈ P.D x)
    (hlt : i.val < i'.val) :
    P.p < 3 * (i'.val - i.val) ∧ P.p < 3 * (P.q - i'.val + i.val) := by
  have hv := P.val_eq i
  have hv' := P.val_eq i'
  have hb := P.rem_lt i
  have hb' := P.rem_lt i'
  have ha := P.layer_le i
  have ha' := P.layer_le i'
  have hq := P.q_eq
  have hr := P.r_lt
  have hiq := ZMod.val_lt i'
  have h80 := P.eighty_h_le_p
  have h80' := P.p_lt_eighty_h
  have hh := P.h_large_lit
  have hx := x.1.isLt
  obtain ⟨g, hg⟩ : ∃ g, P.h + x.1.val = g := ⟨_, rfl⟩
  have hgh : g ≤ P.h + 3 := by omega
  have hgl : P.h ≤ g := by omega
  have e1 := P.mem_D_iff.1 hi
  have e2 := P.mem_D_iff.1 hi'
  rw [hg] at e1 e2
  have hne : P.layer i ≠ P.layer i' := by
    intro he
    have := P.layer_injOn x hi hi' he
    rw [this] at hlt
    exact lt_irrefl _ hlt
  have haa : P.layer i < P.layer i' := by
    by_contra hcon
    have h1 : P.layer i' + 1 ≤ P.layer i := by omega
    have h2 : P.p * (P.layer i' + 1) ≤ P.p * P.layer i := Nat.mul_le_mul_left _ h1
    rw [Nat.mul_add, Nat.mul_one] at h2
    omega
  obtain ⟨k, hk⟩ : ∃ k, P.layer i' = P.layer i + k := ⟨P.layer i' - P.layer i, by omega⟩
  have hk1 : 1 ≤ k := by omega
  have hk40 : k ≤ 40 := by omega
  -- the congruence `b ≡ b' + k g (mod p)`
  have hcong : (P.rem i' + k * g) % P.p = P.rem i := by
    have e : ((P.rem i' + k * g : ℕ) : ZMod P.p) = ((P.rem i : ℕ) : ZMod P.p) := by
      rw [hk] at e2
      push_cast at e1 e2 ⊢
      linear_combination e2 - e1
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (P.rem_lt i)] at e
    exact e
  have hkg : k * g ≤ 40 * g := Nat.mul_le_mul_right _ hk40
  have hkg1 : g ≤ k * g := Nat.le_mul_of_pos_left _ hk1
  have hcase : P.rem i' + k * g = P.rem i ∨ P.rem i' + k * g = P.rem i + P.p := by
    obtain ⟨Q, hQ⟩ : ∃ Q, (P.rem i' + k * g) / P.p = Q := ⟨_, rfl⟩
    have h1 := Nat.div_add_mod (P.rem i' + k * g) P.p
    rw [hcong, hQ] at h1
    have h2 : Q < 2 := by
      rw [← hQ, Nat.div_lt_iff_lt_mul P.p_pos]
      omega
    interval_cases Q
    · left; omega
    · right; omega
  have hpa : P.p * P.layer i' = P.p * P.layer i + P.p * k := by rw [hk, Nat.mul_add]
  have hpk : P.p ≤ P.p * k := Nat.le_mul_of_pos_right _ hk1
  have hkpg : P.p * k ≥ k * g + (P.p - g) := by
    have h1 : k * (P.p - g) ≥ P.p - g := Nat.le_mul_of_pos_left _ hk1
    have h2 : P.p * k = k * g + k * (P.p - g) := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' (by omega : g ≤ P.p), Nat.mul_comm]
    omega
  constructor
  · rcases hcase with hc | hc <;> omega
  · rcases hcase with hc | hc
    · by_cases hk39 : k ≤ 39
      · have : P.p * k ≤ P.p * 39 := Nat.mul_le_mul_left _ hk39
        omega
      · obtain rfl : k = 40 := by omega
        omega
    · by_cases hk38 : k ≤ 38
      · have : P.p * k ≤ P.p * 38 := Nat.mul_le_mul_left _ hk38
        omega
      · by_cases hk39 : k = 39
        · subst hk39
          omega
        · obtain rfl : k = 40 := by omega
          have hl : P.layer i' = 40 := by omega
          have := P.rem_lt_r_of_layer i' hl
          omega

/-- **Lemma 2.1** (gaps): two distinct labels of one `D x` have circular distance
greater than `p / 3`, i.e. `p < 3 ‖i - i'‖`. -/
theorem gap {x : P.X} {i i' : ZMod P.q} (hi : i ∈ P.D x) (hi' : i' ∈ P.D x) (hne : i ≠ i') :
    P.p < 3 * cdist i i' := by
  have key : ∀ {j j' : ZMod P.q}, j ∈ P.D x → j' ∈ P.D x → j.val < j'.val →
      P.p < 3 * cdist j j' := by
    intro j j' hj hj' hlt
    obtain ⟨h1, h2⟩ := P.gap_lt hj hj' hlt
    have hsub : (j' - j).val = j'.val - j.val := ZMod.val_sub hlt.le
    have hne0 : j' - j ≠ 0 := by
      intro h0
      rw [h0, ZMod.val_zero] at hsub
      omega
    have : NeZero (j' - j) := ⟨hne0⟩
    have hneg : (j - j').val = P.q - (j'.val - j.val) := by
      rw [show j - j' = -(j' - j) by ring, ZMod.val_neg_of_ne_zero, hsub]
    have hlt' := ZMod.val_lt j'
    unfold cdist cnorm
    rw [show -(j - j') = j' - j by ring, hneg, hsub]
    rcases min_choice (P.q - (j'.val - j.val)) (j'.val - j.val) with h | h <;> rw [h] <;> omega
  have hv : i.val ≠ i'.val := fun h => hne (ZMod.val_injective _ h)
  rcases lt_or_gt_of_ne hv with hlt | hlt
  · exact key hi hi' hlt
  · rw [cdist_comm]
    exact key hi' hi hlt

/-! ### Double counting -/

/-- Each label lies in exactly four sets `D x`. -/
theorem card_filter_mem_D (i : ZMod P.q) :
    (Finset.univ.filter fun x : P.X => i ∈ P.D x).card = 4 := by
  have : (Finset.univ.filter fun x : P.X => i ∈ P.D x) = P.E i := by
    ext x
    simp [mem_D]
  rw [this, card_E]

/-- `∑ x, d x = 4 q`. -/
theorem sum_d : ∑ x : P.X, P.d x = 4 * P.q := by
  have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (Finset.univ : Finset P.X)) (t := (Finset.univ : Finset (ZMod P.q)))
    (r := fun x i => i ∈ P.D x)
  have h1 : ∀ x : P.X,
      (Finset.bipartiteAbove (fun x i => i ∈ P.D x) Finset.univ x).card = P.d x := by
    intro x
    unfold Finset.bipartiteAbove d
    congr 1
    ext i
    simp
  have h2 : ∀ i : ZMod P.q,
      (Finset.bipartiteBelow (fun x i => i ∈ P.D x) Finset.univ i).card = 4 := by
    intro i
    unfold Finset.bipartiteBelow
    exact P.card_filter_mem_D i
  simp only [h1, h2] at hdc
  rw [hdc, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, Nat.mul_comm]

/-- **Lemma 2.1** (first expansion bound): `10 |Z| ≤ |D(Z)|`. -/
theorem ten_card_le_card_DZ (Z : Finset P.X) : 10 * Z.card ≤ (P.DZ Z).card := by
  have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := Z) (t := P.DZ Z) (r := fun x i => i ∈ P.D x)
  have hab : ∀ x ∈ Z,
      (Finset.bipartiteAbove (fun x i => i ∈ P.D x) (P.DZ Z) x).card = P.d x := by
    intro x hx
    unfold Finset.bipartiteAbove d
    congr 1
    ext i
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    intro hi
    exact P.D_subset_DZ hx hi
  have hbe : ∀ i ∈ P.DZ Z,
      (Finset.bipartiteBelow (fun x i => i ∈ P.D x) Z i).card ≤ 4 := by
    intro i _
    unfold Finset.bipartiteBelow
    calc (Z.filter fun x => i ∈ P.D x).card
        ≤ (Finset.univ.filter fun x : P.X => i ∈ P.D x).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ Z))
      _ = 4 := P.card_filter_mem_D i
  have h1 : Z.card • 40 ≤ ∑ x ∈ Z, P.d x :=
    Finset.card_nsmul_le_sum Z P.d 40 fun x _ => P.forty_le_d x
  have h2 : ∑ x ∈ Z, P.d x = ∑ x ∈ Z,
      (Finset.bipartiteAbove (fun x i => i ∈ P.D x) (P.DZ Z) x).card :=
    Finset.sum_congr rfl fun x hx => (hab x hx).symm
  have h3 : ∑ i ∈ P.DZ Z, (Finset.bipartiteBelow (fun x i => i ∈ P.D x) Z i).card
      ≤ (P.DZ Z).card • 4 :=
    Finset.sum_le_card_nsmul _ _ 4 hbe
  rw [smul_eq_mul] at h1 h3
  omega

/-- **Lemma 2.1** (Bonferroni bound): `40 |Z| ≤ |D(Z)| + C(|Z|, 2)`. -/
theorem forty_card_le_card_DZ_add (Z : Finset P.X) :
    40 * Z.card ≤ (P.DZ Z).card + Z.card.choose 2 := by
  classical
  induction Z using Finset.induction_on with
  | empty => simp
  | insert x Z hx ih =>
    have hDZ : P.DZ (insert x Z) = P.D x ∪ P.DZ Z := by
      unfold DZ
      rw [Finset.biUnion_insert]
    have hinter : (P.D x ∩ P.DZ Z).card ≤ Z.card := by
      have : P.D x ∩ P.DZ Z = Z.biUnion fun x' => P.D x ∩ P.D x' := by
        unfold DZ
        rw [Finset.inter_biUnion]
      rw [this]
      calc (Z.biUnion fun x' => P.D x ∩ P.D x').card
          ≤ ∑ x' ∈ Z, (P.D x ∩ P.D x').card := Finset.card_biUnion_le
        _ ≤ ∑ _x' ∈ Z, 1 := by
          apply Finset.sum_le_sum
          intro x' hx'
          apply P.card_D_inter_le_one
          rintro rfl
          exact hx hx'
        _ = Z.card := by simp
    have hu := Finset.card_union_add_card_inter (P.D x) (P.DZ Z)
    have hd := P.forty_le_d x
    unfold d at hd
    have hc := Nat.choose_succ_succ Z.card 1
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Nat.choose_one_right] at hc
    rw [hDZ, Finset.card_insert_of_notMem hx]
    omega

/-- **Lemma 2.1** (expansion): `|D(Z)| ≥ max (10 |Z|, 40 |Z| - C(|Z|, 2))`. -/
theorem card_DZ_ge (Z : Finset P.X) :
    max (10 * Z.card) (40 * Z.card - Z.card.choose 2) ≤ (P.DZ Z).card := by
  have h1 := P.ten_card_le_card_DZ Z
  have h2 := P.forty_card_le_card_DZ_add Z
  apply max_le h1
  omega

end Params

end Conjectures.Mathoverflow.KriesellDegreeTwo
