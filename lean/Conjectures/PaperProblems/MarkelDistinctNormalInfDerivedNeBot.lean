import Mathlib

open scoped commutatorElement

variable {G : Type} [Group G] [Fintype G]

theorem Conjectures.PaperProblems.MarkelDistinctNormalInfDerivedNeBot : ∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → N ⊓ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ≠ ⊥ := by
  intro G _ _ h N hN hNbot
  haveI := hN
  have hexz : ∃ z : G, z ∈ N ∧ z ≠ 1 := by
    by_contra hcon
    apply hNbot
    apply le_antisymm _ bot_le
    intro z hz
    by_contra hz1
    exact hcon ⟨z, hz, by simpa using hz1⟩
  obtain ⟨z, hzN, hz1⟩ := hexz
  -- exists g not commuting with z
  have hex : ∃ g : G, g * z ≠ z * g := by
    by_contra hcon
    push_neg at hcon
    apply hz1
    have hcard : Nat.card (ConjClasses.mk z).carrier = Nat.card (ConjClasses.mk (1 : G)).carrier := by
      have h1 : (ConjClasses.mk z).carrier = {z} := by
        ext x
        simp only [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨c, hc⟩
          have h1 : x = c⁻¹ * z * c := by
            rw [← hc]
            group
          rw [h1, hcon c⁻¹]
          group
        · intro hx
          exact ⟨1, by rw [hx]; group⟩
      have h2 : (ConjClasses.mk (1 : G)).carrier = {1} := by
        ext x
        simp only [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨c, hc⟩
          have h1 : x = c⁻¹ * (1 : G) * c := by
            rw [← hc]
            group
          rw [h1]
          group
        · intro hx
          exact ⟨1, by rw [hx]; group⟩
      rw [h1, h2]
      simp
    have hmk := h _ _ hcard
    rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at hmk
    obtain ⟨g, hg⟩ := hmk
    have : g * z * g⁻¹ = 1 := hg
    have hz : z = 1 := by
      have := congrArg (fun x => g⁻¹ * x * g) this
      simpa [mul_assoc] using this
    exact hz
  obtain ⟨g, hg⟩ := hex
  intro hbot
  have hwN : ⁅g, z⁆ ∈ N := by
    have hconj : g * z * g⁻¹ ∈ N := hN.conj_mem z hzN g
    have heq : ⁅g, z⁆ = (g * z * g⁻¹) * z⁻¹ := by
      simp [commutatorElement_def, mul_assoc]
    rw [heq]
    exact Subgroup.mul_mem _ hconj (Subgroup.inv_mem _ hzN)
  have hwD : ⁅g, z⁆ ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top z)
  have hw : ⁅g, z⁆ ∈ N ⊓ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ := ⟨hwN, hwD⟩
  rw [hbot] at hw
  rw [Subgroup.mem_bot] at hw
  apply hg
  have heq : ⁅g, z⁆ = (g * z * g⁻¹) * z⁻¹ := by
    simp [commutatorElement_def, mul_assoc]
  rw [heq] at hw
  have h2 : g * z * g⁻¹ = z := by
    have := congrArg (fun x => x * z) hw
    simpa [mul_assoc] using this
  have := congrArg (fun x => x * g) h2
  simpa [mul_assoc] using this
