import Mathlib

theorem HgupAux.pairs {V : Type} [DecidableEq V] (W E1 : Finset V) (m j : ℕ)
    (hE1 : E1 ∈ W.powersetCard m) (hj : j ≤ m) :
    ((W.powersetCard m).filter (fun E2 => (E1 ∩ E2).card = j)).card =
      m.choose j * (W.card - m).choose (m - j) := by
  rw [Finset.mem_powersetCard] at hE1
  obtain ⟨hEW, hEc⟩ := hE1
  subst hEc
  have hc : (W \ E1).card = W.card - E1.card := Finset.card_sdiff_of_subset hEW
  rw [← Finset.card_powersetCard j E1, ← hc,
    ← Finset.card_powersetCard (E1.card - j) (W \ E1), ← Finset.card_product]
  refine Finset.card_bij' (fun E2 _ => (E1 ∩ E2, E2 \ E1)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro E2 hE2
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hE2
    obtain ⟨⟨h1, h2⟩, h3⟩ := hE2
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
    refine ⟨⟨Finset.inter_subset_left, h3⟩, Finset.sdiff_subset_sdiff h1 le_rfl, ?_⟩
    rw [Finset.card_sdiff, h2, h3]
  · intro p hp
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hp
    obtain ⟨⟨hA1, hA2⟩, hB1, hB2⟩ := hp
    have hdis : Disjoint p.1 p.2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have := hB1 hx2
      rw [Finset.mem_sdiff] at this
      exact this.2 (hA1 hx1)
    have hint : E1 ∩ (p.1 ∪ p.2) = p.1 := by
      ext x
      constructor
      · intro hx
        rw [Finset.mem_inter, Finset.mem_union] at hx
        rcases hx.2 with h | h
        · exact h
        · have := hB1 h
          rw [Finset.mem_sdiff] at this
          exact absurd hx.1 this.2
      · intro hx
        exact Finset.mem_inter.2 ⟨hA1 hx, Finset.mem_union_left _ hx⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard, hint, Finset.card_union_of_disjoint hdis,
      hA2, hB2]
    refine ⟨⟨Finset.union_subset (hA1.trans hEW) (hB1.trans Finset.sdiff_subset), ?_⟩, rfl⟩
    omega
  · intro E2 _
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  · rintro ⟨A, B⟩ hp
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hp
    obtain ⟨⟨hA1, _⟩, hB1, _⟩ := hp
    refine Prod.ext ?_ ?_
    · ext x
      have h1 := @hA1 x
      have h2 := @hB1 x
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at h1 h2 ⊢
      tauto
    · ext x
      have h1 := @hA1 x
      have h2 := @hB1 x
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at h1 h2 ⊢
      tauto

theorem HgupAux.cnt {V : Type} [DecidableEq V] (W E1 E2 : Finset V) (m k d : ℕ)
    (hE1 : E1 ∈ W.powersetCard m) (hE2 : E2 ∈ W.powersetCard m) :
    (((W.powersetCard k).powersetCard d).filter
      (fun D => (∀ T ∈ D, ¬ T ⊆ E1) ∧ (∀ T ∈ D, ¬ T ⊆ E2))).card =
      ((W.powersetCard k).card + (E1 ∩ E2).card.choose k - 2 * m.choose k).choose d := by
  rw [Finset.mem_powersetCard] at hE1 hE2
  set L := W.powersetCard k
  have hf : (L.powersetCard d).filter
      (fun D => (∀ T ∈ D, ¬ T ⊆ E1) ∧ (∀ T ∈ D, ¬ T ⊆ E2)) =
      (L.filter (fun T => ¬ (T ⊆ E1 ∨ T ⊆ E2))).powersetCard d := by
    ext D
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨fun T hT => ⟨h1 hT, fun h => h.elim (h3 T hT) (h4 T hT)⟩, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun T hT => (h1 hT).1, h2⟩, fun T hT h => (h1 hT).2 (Or.inl h),
        fun T hT h => (h1 hT).2 (Or.inr h)⟩
  have hP : L.filter (fun T => T ⊆ E1 ∨ T ⊆ E2) = E1.powersetCard k ∪ E2.powersetCard k := by
    ext T
    simp only [L, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_union]
    constructor
    · rintro ⟨⟨_, h2⟩, h | h⟩
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr ⟨h, h2⟩
    · rintro (⟨h, h2⟩ | ⟨h, h2⟩)
      · exact ⟨⟨h.trans hE1.1, h2⟩, Or.inl h⟩
      · exact ⟨⟨h.trans hE2.1, h2⟩, Or.inr h⟩
  have hU := Finset.card_union_add_card_inter (E1.powersetCard k) (E2.powersetCard k)
  rw [← Finset.powersetCard_inter, Finset.card_powersetCard, Finset.card_powersetCard,
    Finset.card_powersetCard, hE1.2, hE2.2, ← hP] at hU
  have hS := Finset.card_filter_add_card_filter_not (s := L) (fun T => T ⊆ E1 ∨ T ⊆ E2)
  rw [hf, Finset.card_powersetCard]
  congr 1
  omega

theorem HgupAux.main {V : Type} [DecidableEq V] (W : Finset V) (m k d : ℕ) :
    (∑ D ∈ (W.powersetCard k).powersetCard d,
      ((W.powersetCard m).filter (fun E => ∀ T ∈ D, ¬ T ⊆ E)).card ^ 2) =
    W.card.choose m * ∑ j ∈ Finset.range (m+1),
      m.choose j * (W.card-m).choose (m-j) *
        ((W.powersetCard k).card + j.choose k - 2*m.choose k).choose d := by
  set M := W.powersetCard m
  set L := W.powersetCard k
  have h1 : (∑ D ∈ L.powersetCard d, (M.filter (fun E => ∀ T ∈ D, ¬ T ⊆ E)).card ^ 2) =
      ∑ E1 ∈ M, ∑ E2 ∈ M, ((L.powersetCard d).filter
        (fun D => (∀ T ∈ D, ¬ T ⊆ E1) ∧ (∀ T ∈ D, ¬ T ⊆ E2))).card := by
    simp only [Finset.card_filter, sq, Finset.sum_mul_sum, ite_zero_mul_ite_zero, mul_one]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun E1 _ => ?_
    rw [Finset.sum_comm]
  rw [h1]
  have h2 : ∀ E1 ∈ M, ∑ E2 ∈ M, ((L.powersetCard d).filter
        (fun D => (∀ T ∈ D, ¬ T ⊆ E1) ∧ (∀ T ∈ D, ¬ T ⊆ E2))).card =
      ∑ j ∈ Finset.range (m+1),
        m.choose j * (W.card-m).choose (m-j) * (L.card + j.choose k - 2*m.choose k).choose d := by
    intro E1 hE1
    rw [Finset.sum_congr rfl fun E2 hE2 => HgupAux.cnt W E1 E2 m k d hE1 hE2]
    have hmt : ∀ E2 ∈ M, (E1 ∩ E2).card ∈ Finset.range (m+1) := by
      intro E2 _
      rw [Finset.mem_range, Nat.lt_succ_iff]
      have := Finset.card_le_card (Finset.inter_subset_left (s₁ := E1) (s₂ := E2))
      rw [Finset.mem_powersetCard] at hE1
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmt]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hj
    rw [Finset.sum_congr rfl fun E2 hE2 => by rw [(Finset.mem_filter.1 hE2).2],
      Finset.sum_const, smul_eq_mul, HgupAux.pairs W E1 m j hE1 hj]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]

theorem Conjectures.Erdos.Hgt2UncoveredPairs : (∀ (V : Type) [DecidableEq V] (W : Finset V) (m k d : ℕ),
  let M := W.powersetCard m
  let L := W.powersetCard k
  let missed := fun D : Finset (Finset V) =>
    (M.filter (fun E => ∀ T ∈ D, ¬ T ⊆ E)).card
  (∑ D ∈ L.powersetCard d, (missed D)^2) =
    W.card.choose m * ∑ j ∈ Finset.range (m+1),
      m.choose j * (W.card-m).choose (m-j) *
        (L.card + j.choose k - 2*m.choose k).choose d) := by
  intro V _ W m k d
  exact HgupAux.main W m k d
