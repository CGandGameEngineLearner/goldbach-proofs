import Mathlib

/-! Collisions between two reflected finite layers. -/
namespace LayerParity

open Finset
noncomputable section

def lower (A : Finset ℝ) (t : ℝ) := A.image (fun x => x - t)

def upper (B : Finset ℝ) (t : ℝ) := B.image (fun y => t - y)

def cross (A B : Finset ℝ) (t : ℝ) := lower A t ∩ upper B t

theorem mem_cross {A B : Finset ℝ} {t x : ℝ} :
    x ∈ cross A B t ↔ t + x ∈ A ∧ t - x ∈ B := by
  constructor
  · intro hx
    obtain ⟨ha, hb⟩ := mem_inter.mp hx
    obtain ⟨a, ha₀, rfl⟩ := mem_image.mp ha
    obtain ⟨b, hb, h⟩ := mem_image.mp hb
    rwa [show t + (a - t) = a by ring, show t - (a - t) = b by linarith, and_iff_right ha₀]
  · rintro ⟨ha, hb⟩
    exact mem_inter.mpr ⟨mem_image.mpr ⟨_, ha, by ring⟩, mem_image.mpr ⟨_, hb, by ring⟩⟩

theorem cross_card (A B : Finset ℝ) (t : ℝ) :
    (lower A t ∪ upper B t).card + (cross A B t).card = A.card + B.card := by
  unfold cross
  rw [card_union_add_card_inter, lower, upper, card_image_of_injective _ sub_left_injective,
    card_image_of_injective _ sub_right_injective]

theorem zero_union {A B : Finset ℝ} {t : ℝ} :
    0 ∈ lower A t ∪ upper B t ↔ t ∈ A ∪ B := by
  simp [lower, upper, sub_eq_zero, eq_comm (a := t)]

/-- An additional finite family explains all residual collision parities. -/
def Matches (A B H : Finset ℝ) : Prop :=
  ∀ t : ℝ, t ∈ H ↔ ((cross A B t).card % 2 = 1 ↔ t ∉ A ∪ B)

private theorem empty_above {A B : Finset ℝ} {m n t : ℝ}
    (ha : ∀ a ∈ A, a ≤ m) (hb : ∀ b ∈ B, b ≤ n) (ht : m + n < 2 * t) :
    cross A B t = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨h, k⟩ := mem_cross.mp hx
  linarith [ha _ h, hb _ k]

theorem Matches.above {A B H : Finset ℝ} (h : Matches A B H) {m n t : ℝ}
    (ha : ∀ a ∈ A, a ≤ m) (hb : ∀ b ∈ B, b ≤ n) (ht : m + n < 2 * t) :
    t ∈ H ↔ t ∈ A ∪ B := by
  rw [h t, empty_above ha hb ht, card_empty]
  simp only [Nat.zero_mod, zero_ne_one, false_iff, not_not]

theorem Matches.boundary {A B H : Finset ℝ} (h : Matches A B H) {m n t : ℝ}
    (ma : m ∈ A) (mb : n ∈ B) (ha : ∀ a ∈ A, a ≤ m) (hb : ∀ b ∈ B, b ≤ n)
    (ht : m + n = 2 * t) : t ∈ H ↔ t ∉ A ∪ B := by
  have e : cross A B t = {m - t} := by
    ext x
    rw [mem_cross, mem_singleton]
    constructor
    · rintro ⟨hx, hy⟩
      linarith [ha _ hx, hb _ hy]
    · rintro rfl
      rwa [show t + (m - t) = m by ring, show t - (m - t) = n by linarith, and_iff_right ma]
  simp [h t, e]

def values (A B : Finset ℝ) (c a t : ℝ) :=
  insert (c + a * t) (insert 0 (lower A t ∪ upper B t))

theorem matches_of_even {A B H : Finset ℝ} {a c : ℝ}
    (hp : ∀ t, ¬Odd (values A B c a t).card)
    (hits : ∀ t, t ∈ H ↔ c + a * t ∈ insert 0 (lower A t ∪ upper B t)) :
    Matches A B H := by
  simp only [values, Nat.odd_iff] at hp
  have size (t : ℝ) : (lower A t ∪ upper B t).card + (cross A B t).card = A.card + B.card :=
    cross_card A B t
  have base : (A.card + B.card) % 2 = 0 := by
    let W := insert (0 : ℝ) (A ∪ B ∪ H)
    let m := W.max' (insert_nonempty _ _)
    have hm : ∀ x ∈ W, x ≤ m := fun x hx => le_max' W x hx
    have ha : ∀ x ∈ A, x ≤ m := fun x hx => hm x (by simp [W, hx])
    have hb : ∀ x ∈ B, x ≤ m := fun x hx => hm x (by simp [W, hx])
    have hf : m + 1 ∉ W := fun h => (by linarith [hm _ h])
    have hx : m + 1 ∉ A ∪ B := fun h => hf (mem_insert_of_mem (mem_union_left _ h))
    have hy : m + 1 ∉ H := fun h => hf (mem_insert_of_mem (mem_union_right _ h))
    have bound := hp (m + 1)
    rw [card_insert_of_notMem (mt (hits _).mpr hy),
      card_insert_of_notMem (mt zero_union.mp hx)] at bound
    have s := size (m + 1)
    rw [empty_above ha hb (by linarith), card_empty] at s
    omega
  intro t
  have b := hp t
  have s := size t
  by_cases y : t ∈ H
  · rw [insert_eq_of_mem ((hits _).mp y)] at b
    by_cases x : t ∈ A ∪ B
    · rw [insert_eq_of_mem (zero_union.mpr x)] at b
      simp only [y, x, not_true_eq_false, iff_false, true_iff]
      omega
    · rw [card_insert_of_notMem (mt zero_union.mp x)] at b
      simp only [y, x, not_false_eq_true, iff_true, true_iff]
      omega
  · rw [card_insert_of_notMem (mt (hits _).mpr y)] at b
    by_cases x : t ∈ A ∪ B
    · rw [insert_eq_of_mem (zero_union.mpr x)] at b
      simp only [y, x, not_true_eq_false, iff_false, false_iff]
      omega
    · rw [card_insert_of_notMem (mt zero_union.mp x)] at b
      simp only [y, x, not_false_eq_true, iff_true, false_iff]
      omega

end
end LayerParity

/-! Detect the largest difference of the reflected layers using only parity. -/
namespace LayerParity

open Finset
noncomputable section

/-- A finite symmetric set of offsets has odd cardinality precisely when it contains zero. -/
theorem odd_offset {S : Finset ℝ} (sym : ∀ x ∈ S, -x ∈ S) :
    S.card % 2 = 1 ↔ (0 : ℝ) ∈ S := by
  have e : (S.filter (· < 0)).card = (S.filter (0 < ·)).card := by
    apply card_bij (fun x _ => -x)
    · intro x hx
      obtain ⟨h, l⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨sym x h, neg_pos.mpr l⟩
    · exact fun _ _ _ _ h => neg_injective h
    · intro x hx
      obtain ⟨h, l⟩ := mem_filter.mp hx
      exact ⟨-x, mem_filter.mpr ⟨sym x h, neg_neg_of_pos l⟩, neg_neg x⟩
  have split := card_filter_add_card_filter_not (s := S) (· < 0)
  by_cases h : 0 ∈ S
  · have he : S.filter (fun x => ¬ x < 0) = insert 0 (S.filter (0 < ·)) := by
      ext x
      rcases lt_trichotomy x 0 with hl | rfl | hg
      · simp [hl, hl.ne, not_lt.mpr hl.le]
      · simp [h]
      · simp [hg, hg.ne', hg.le]
    rw [he, card_insert_of_notMem (by simp)] at split
    exact iff_of_true (by omega) h
  · have he : S.filter (fun x => ¬ x < 0) = S.filter (0 < ·) := by
      ext x
      rcases lt_trichotomy x 0 with hl | rfl | hg
      · simp [hl, not_lt.mpr hl.le]
      · simp [h]
      · simp [hg, hg.le]
    rw [he] at split
    exact iff_of_false (by omega) h

theorem core_count (C : Finset ℝ) (t : ℝ) :
    (cross C C t).card % 2 = 1 ↔ t ∈ C := by
  have sym : ∀ x ∈ cross C C t, -x ∈ cross C C t := by
    simpa [mem_cross, sub_eq_add_neg] using
      (fun (x : ℝ) (h : t + x ∈ C ∧ t + -x ∈ C) => h.symm)
  rw [odd_offset sym]
  simp [mem_cross]

theorem Matches.ne {A B H : Finset ℝ} (h : Matches A B H) (hH : H.Nonempty) : A ≠ B := by
  rintro rfl
  obtain ⟨t, ht⟩ := hH
  have f := (h t).mp ht
  rw [core_count, union_idempotent] at f
  exact iff_not_self f

def diff (A B : Finset ℝ) := (A \ B) ∪ (B \ A)

theorem mem_diff {A B : Finset ℝ} {d : ℝ} :
    d ∈ diff A B ↔ (d ∈ A ∧ d ∉ B) ∨ (d ∈ B ∧ d ∉ A) := by
  simp only [diff, mem_union, mem_sdiff]

theorem diff_nonempty {A B : Finset ℝ} (h : A ≠ B) : (diff A B).Nonempty := by
  by_contra hn
  apply h
  ext x
  exact ⟨fun ha => Classical.byContradiction fun hb => hn ⟨x, mem_diff.mpr (.inl ⟨ha, hb⟩)⟩,
    fun hb => Classical.byContradiction fun ha => hn ⟨x, mem_diff.mpr (.inr ⟨hb, ha⟩)⟩⟩

theorem above_diff {A B : Finset ℝ} {d x : ℝ} (hd : ∀ y ∈ diff A B, y ≤ d) (hx : d < x) :
    x ∈ A ∪ B ↔ x ∈ A ∩ B := by
  have h : x ∉ diff A B := fun he => hx.not_ge (hd _ he)
  rw [mem_diff] at h
  rw [mem_inter, mem_union]
  tauto

end
end LayerParity

namespace LayerParity

open Finset
noncomputable section

theorem Matches.swap {A B H : Finset ℝ} (h : Matches A B H) : Matches B A H := by
  intro t
  have he : cross B A t = (cross A B t).image Neg.neg := by
    ext x
    constructor
    · intro hx
      refine mem_image.mpr ⟨-x, ?_, neg_neg x⟩
      simpa [mem_cross, sub_eq_add_neg, and_comm] using hx
    · intro hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      simpa [mem_cross, sub_eq_add_neg, and_comm] using hy
  rw [he, card_image_of_injective _ neg_injective, union_comm B A]
  exact h t

theorem common_subset (A B : Finset ℝ) (t : ℝ) :
    cross (A ∩ B) (A ∩ B) t ⊆ cross A B t := by
  intro x hx
  rw [mem_cross, mem_inter, mem_inter] at hx
  exact mem_cross.mpr ⟨hx.1.1, hx.2.2⟩

variable {A B H : Finset ℝ} {m d t : ℝ}

theorem no_higher (h : Matches A B H)
    (ha : ∀ x ∈ A, x ≤ m) (hb : ∀ x ∈ B, x ≤ m)
    (hd : ∀ x ∈ diff A B, x ≤ d) (lt : d < m) (ht : m + d < 2 * t) :
    t ∉ H := by
  have e : cross A B t = cross (A ∩ B) (A ∩ B) t := by
    refine Subset.antisymm ?_ (common_subset A B t)
    intro x hx
    obtain ⟨hx, hy⟩ := mem_cross.mp hx
    exact mem_cross.mpr ⟨(above_diff hd (by linarith [hb _ hy] : d < t + x)).mp
      (mem_union_left _ hx), (above_diff hd (by linarith [ha _ hx] : d < t - x)).mp
      (mem_union_right _ hy)⟩
  intro h₀
  have b := (h t).mp h₀
  rw [e, core_count, above_diff hd (by linarith : d < t)] at b
  exact iff_not_self b

theorem hit_from_left (h : Matches A B H) (mb : m ∈ B)
    (ha : ∀ x ∈ A, x ≤ m) (hb : ∀ x ∈ B, x ≤ m)
    (hd : ∀ x ∈ diff A B, x ≤ d) (da : d ∈ A) (db : d ∉ B)
    (lt : d < m) (ht : m + d = 2 * t) : t ∈ H := by
  have e : cross A B t = insert (d - t) (cross (A ∩ B) (A ∩ B) t) := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨hx, hy⟩ := mem_cross.mp hx
      rcases eq_or_ne (t + x) d with he | ne
      · exact mem_insert.mpr (Or.inl (by linarith))
      have h₁ : d < t + x := lt_of_le_of_ne (by linarith [hb _ hy]) ne.symm
      have h₂ : d < t - x := lt_of_le_of_ne (by linarith [ha _ hx])
        (fun eq => db (eq.symm ▸ hy))
      exact mem_insert_of_mem <| mem_cross.mpr
        ⟨(above_diff hd h₁).mp (mem_union_left _ hx), (above_diff hd h₂).mp (mem_union_right _ hy)⟩
    · refine insert_subset ?_ (common_subset A B t)
      rw [mem_cross, show t + (d - t) = d by ring, show t - (d - t) = m by linarith]
      exact ⟨da, mb⟩
  have hn : d - t ∉ cross (A ∩ B) (A ∩ B) t := by
    rw [mem_cross, show t + (d - t) = d by ring]
    exact fun hh => db (mem_inter.mp hh.1).2
  rw [h t, e, card_insert_of_notMem hn, above_diff hd (by linarith : d < t),
    ← core_count (A ∩ B) t]
  omega

/-- The support of the residual set determines the maximum scalar disagreement. -/
theorem max_difference (h : Matches A B H) (hH : H.Nonempty)
    (ma : m ∈ A) (mb : m ∈ B) (ha : ∀ x ∈ A, x ≤ m) (hb : ∀ x ∈ B, x ≤ m) :
    2 * H.max' hH - m ∈ diff A B ∧ 2 * H.max' hH - m < m := by
  let d := (diff A B).max' (diff_nonempty (h.ne hH))
  have hd : ∀ x ∈ diff A B, x ≤ d := fun _ hx => le_max' _ _ hx
  have he : d ∈ diff A B := max'_mem _ _
  have lt : d < m := by
    rcases mem_diff.mp he with ⟨a, b⟩ | ⟨a, b⟩
    · exact lt_of_le_of_ne (ha d a) fun e => b (e.symm ▸ mb)
    · exact lt_of_le_of_ne (hb d a) fun e => b (e.symm ▸ ma)
  have hit : (m + d) / 2 ∈ H := by
    rcases mem_diff.mp he with ⟨a, b⟩ | ⟨a, b⟩
    · exact hit_from_left h mb ha hb hd a b lt (by ring)
    · have hd' : ∀ x ∈ diff B A, x ≤ d := by
        simpa only [diff, union_comm] using hd
      exact hit_from_left h.swap ma hb ha hd' a b lt (by ring)
  have bound : 2 * H.max' hH - m = d := by
    have l : (m + d) / 2 ≤ H.max' hH := le_max' _ _ hit
    have u : ¬ m + d < 2 * H.max' hH := fun bad =>
      no_higher h ha hb hd lt bad (max'_mem _ _)
    linarith
  rw [bound]
  exact ⟨he, lt⟩

end
end LayerParity
