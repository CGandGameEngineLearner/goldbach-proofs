import Mathlib

open scoped commutatorElement

variable {G : Type} [Group G] [Fintype G]

theorem b33_conj_inv (h : ∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) (z : G) : ∃ g : G, g * z * g⁻¹ = z⁻¹ := by
  have hcard : Nat.card (ConjClasses.mk z).carrier = Nat.card (ConjClasses.mk z⁻¹).carrier := by
    apply Nat.card_congr
    refine ⟨fun x => ⟨x.1⁻¹, ?_⟩, fun x => ⟨x.1⁻¹, ?_⟩, fun x => ?_, fun x => ?_⟩
    · have hx := x.2
      rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at hx ⊢
      obtain ⟨c, hc⟩ := hx
      refine ⟨c, ?_⟩
      have : c * x.1⁻¹ * c⁻¹ = (c * x.1 * c⁻¹)⁻¹ := by group
      rw [this, hc]
    · have hx := x.2
      rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at hx ⊢
      obtain ⟨c, hc⟩ := hx
      refine ⟨c, ?_⟩
      have : c * x.1⁻¹ * c⁻¹ = (c * x.1 * c⁻¹)⁻¹ := by group
      rw [this, hc]
      simp
    · simp
    · simp
  have hmk := h _ _ hcard
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at hmk
  exact hmk

theorem square_mem_derived (h : ∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) (z : G) : z ^ 2 ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ := by
  obtain ⟨g, hg⟩ := b33_conj_inv h z
  have hcomm : ⁅g, z⁆ ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top z)
  have heq : (⁅g, z⁆)⁻¹ = z ^ 2 := by
    simp only [commutatorElement_def, hg]
    group
  rw [← heq]
  exact Subgroup.inv_mem _ hcomm

theorem Conjectures.PaperProblems.MarkelDistinctOddOrderMemDerived : ∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → ∀ z : G, Odd (orderOf z) → z ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ := by
  intro G _ _ h z hz
  obtain ⟨k, hk⟩ := hz
  have hsq := square_mem_derived h z
  have hzpow : z = (z ^ 2) ^ (k + 1) := by
    rw [← pow_mul]
    have : 2 * (k + 1) = orderOf z + 1 := by omega
    rw [this, pow_succ, pow_orderOf_eq_one, one_mul]
  rw [hzpow]
  exact Subgroup.pow_mem _ hsq _
