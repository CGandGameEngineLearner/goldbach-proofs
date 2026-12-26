import Mathlib

/-! Finite ranks, with ties in the integer key broken by a fixed numbering. -/
namespace WAM.StarRank

variable {Y : Type} [Fintype Y]

noncomputable def key (b : Y → ℤ) (y : Y) : ℤ ×ₗ Fin (Fintype.card Y) :=
  toLex (b y, Fintype.equivFin Y y)

lemma key_injective (b : Y → ℤ) : Function.Injective (key b) := by
  intro y z h
  exact (Fintype.equivFin Y).injective (congrArg (fun t => (ofLex t).2) h)

lemma key_le {b : Y → ℤ} {y z : Y} (h : key b y ≤ key b z) : b y ≤ b z :=
  (Prod.Lex.le_iff.mp h).elim le_of_lt (fun h' => le_of_eq h'.1)

lemma key_lt {b : Y → ℤ} {y z : Y} (h : b y < b z) : key b y < key b z :=
  Prod.Lex.lt_iff.mpr (.inl h)

noncomputable def rank (s : Finset Y) (b : Y → ℤ) (y : Y) : ℕ :=
  (s.filter (fun z => key b z ≤ key b y)).card

lemma rank_le {s : Finset Y} {b : Y → ℤ} {y z : Y} (h : key b y ≤ key b z) :
    rank s b y ≤ rank s b z := by
  apply Finset.card_le_card
  intro t ht
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2.trans h⟩

lemma rank_lt {s : Finset Y} {b : Y → ℤ} {y z : Y} (hz : z ∈ s)
    (h : key b y < key b z) : rank s b y < rank s b z := by
  apply Finset.card_lt_card
  constructor
  · intro t ht
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2.trans h.le⟩
  · intro hs
    exact h.not_ge (Finset.mem_filter.mp (hs (Finset.mem_filter.mpr ⟨hz, le_rfl⟩))).2

lemma rank_bijOn (b : Y → ℤ) :
    Set.BijOn (rank Finset.univ b) Set.univ (Set.Icc 1 (Fintype.card Y)) := by
  have hI : Function.Injective (rank Finset.univ b) := by
    intro y z h
    rcases lt_trichotomy (key b y) (key b z) with h'|h'|h'
    · exact False.elim ((rank_lt (Finset.mem_univ _) h').ne h)
    · exact key_injective b h'
    · exact False.elim ((rank_lt (Finset.mem_univ _) h').ne h.symm)
  have hR (y : Y) : rank Finset.univ b y ∈ Finset.Icc 1 (Fintype.card Y) := by
    rw [Finset.mem_Icc]
    constructor
    · exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
    · exact (Finset.card_filter_le _ _).trans (le_of_eq (Finset.card_univ))
  have he : Finset.univ.image (rank Finset.univ b) = Finset.Icc 1 (Fintype.card Y) := by
    apply Finset.eq_of_subset_of_card_le
    · intro n hn
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hn
      exact hR y
    · simp [Finset.card_image_of_injective _ hI, Nat.card_Icc]
  refine ⟨fun y _ => Finset.mem_Icc.mp (hR y), Set.injOn_univ.mpr hI, ?_⟩
  intro n hn
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (he.symm ▸ Finset.mem_Icc.mpr hn :
    n ∈ Finset.univ.image (rank Finset.univ b))
  exact ⟨y, Set.mem_univ _, rfl⟩

/-- The gap just after a leaf, in the order of its initial offset. -/
noncomputable def pos (s : Finset Y) (b : Y → ℤ) (y : Y) : ℤ := b y + rank s b y

lemma pos_lt {s : Finset Y} {b : Y → ℤ} {y z : Y} (hz : z ∈ s)
    (h : key b y < key b z) : pos s b y < pos s b z := by
  exact add_lt_add_of_le_of_lt (key_le h.le) (by exact_mod_cast rank_lt hz h)

lemma pos_le_iff {s : Finset Y} {b : Y → ℤ} {y z : Y} (hy : y ∈ s) :
    pos s b y ≤ pos s b z ↔ key b y ≤ key b z := by
  constructor
  · exact fun h => le_of_not_gt (fun h' => (pos_lt hy h').not_ge h)
  · exact fun h => add_le_add (key_le h) (by exact_mod_cast (rank_le (s := s) h))

lemma pos_inj (s : Finset Y) (b : Y → ℤ) : Set.InjOn (pos s b) (↑s : Set Y) := by
  intro y hy z hz h
  exact key_injective b (le_antisymm ((pos_le_iff hy).mp h.le) ((pos_le_iff hz).mp h.ge))

end WAM.StarRank
