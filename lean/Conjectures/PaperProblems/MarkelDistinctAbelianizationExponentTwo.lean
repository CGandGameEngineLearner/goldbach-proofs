import Mathlib

open scoped commutatorElement

theorem Conjectures.PaperProblems.MarkelDistinctAbelianizationExponentTwo : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → ∀ x : G ⧸ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆, x ^ 2 = 1 ∧ x⁻¹ = x) := by
  intro G _ _ hdist q
  have hsquare : ∀ x : G, x ^ 2 ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ := by
    intro x
    have hmem : ∀ a b : G, a ∈ (ConjClasses.mk b).carrier →
        a⁻¹ ∈ (ConjClasses.mk b⁻¹).carrier := by
      intro a b ha
      have hconj : IsConj a b := ConjClasses.mk_eq_mk_iff_isConj.mp
        (ConjClasses.mem_carrier_iff_mk_eq.mp ha)
      obtain ⟨c, hc⟩ := isConj_iff.mp hconj
      apply ConjClasses.mem_carrier_iff_mk_eq.mpr
      apply ConjClasses.mk_eq_mk_iff_isConj.mpr
      exact isConj_iff.mpr ⟨c, by rw [← hc]; group⟩
    have hcard : Nat.card (ConjClasses.mk x⁻¹).carrier =
        Nat.card (ConjClasses.mk x).carrier := by
      apply Nat.card_congr
      exact { toFun := fun y => ⟨y.1⁻¹, by
                have h := hmem y.1 x⁻¹ y.2
                simpa using h⟩
              invFun := fun y => ⟨y.1⁻¹, hmem y.1 x y.2⟩
              left_inv := fun y => by ext; simp
              right_inv := fun y => by ext; simp }
    have hmk : ConjClasses.mk x⁻¹ = ConjClasses.mk x := hdist _ _ hcard
    have hconj : IsConj x⁻¹ x := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
    obtain ⟨g, hg⟩ := isConj_iff.mp hconj
    have hcomm : x ^ 2 = ⁅x, g⁆ := by
      rw [commutatorElement_def]
      calc x ^ 2 = x * (g * x⁻¹ * g⁻¹) := by rw [hg, pow_two]
        _ = x * g * x⁻¹ * g⁻¹ := by group
    rw [hcomm]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x)
      (Subgroup.mem_top g)
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ q
  have h2 : (QuotientGroup.mk' ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ x) ^ 2 = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (hsquare x)
  refine ⟨h2, ?_⟩
  have h : ((QuotientGroup.mk' ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ x)⁻¹) ^ 2 = 1 := by
    rw [inv_pow, h2, inv_one]
  calc (QuotientGroup.mk' ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ x)⁻¹
      = ((QuotientGroup.mk' ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ x)⁻¹) ^ 2 *
        QuotientGroup.mk' ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ x := by group
    _ = QuotientGroup.mk' ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ x := by
        rw [h]; simp
