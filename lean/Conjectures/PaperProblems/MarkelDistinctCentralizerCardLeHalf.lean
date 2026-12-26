import Mathlib

theorem Conjectures.PaperProblems.MarkelDistinctCentralizerCardLeHalf : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → ∀ z : G, z ≠ 1 → 2 * Nat.card (Subgroup.centralizer ({z} : Set G)) ≤ Nat.card G ∧ Nat.card (Subgroup.centralizer ({z} : Set G)) ∣ Nat.card G) := by
  intro G _ _ hdist z hz
  have hsing : ∀ a : G, Nat.card (ConjClasses.mk a).carrier = 1 →
      a = 1 ∨ ¬ ∀ g : G, g * a = a * g := by
    intro a ha
    by_cases hcent : ∀ g : G, g * a = a * g
    · left
      have hone : Nat.card (ConjClasses.mk (1 : G)).carrier = 1 := by
        have key : (ConjClasses.mk (1 : G)).carrier = {1} := by
          ext h
          constructor
          · intro hh
            have hconj : IsConj h (1 : G) :=
              ConjClasses.mk_eq_mk_iff_isConj.mp
                (ConjClasses.mem_carrier_iff_mk_eq.mp hh)
            exact Set.mem_singleton_iff.mpr (isConj_one_left.mp hconj)
          · intro hh
            rw [Set.mem_singleton_iff] at hh
            subst hh
            exact ConjClasses.mem_carrier_mk
        rw [key]
        simp
      have hmk : ConjClasses.mk a = ConjClasses.mk (1 : G) :=
        hdist _ _ (by rw [ha, hone])
      exact isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hmk)
    · exact Or.inr hcent
  have hnotcent : ¬ ∀ g : G, g * z = z * g := by
    intro hcent
    have hcard : Nat.card (ConjClasses.mk z).carrier = 1 := by
      have key : (ConjClasses.mk z).carrier = {z} := by
        ext x
        constructor
        · intro hx
          have hconj : IsConj x z :=
            ConjClasses.mk_eq_mk_iff_isConj.mp
              (ConjClasses.mem_carrier_iff_mk_eq.mp hx)
          obtain ⟨c, hc⟩ := isConj_iff.mp hconj
          apply Set.mem_singleton_iff.mpr
          calc x = c⁻¹ * (c * x * c⁻¹) * c := by group
            _ = c⁻¹ * z * c := by rw [hc]
            _ = z * c⁻¹ * c := by rw [hcent c⁻¹]
            _ = z := by group
        · intro hx
          rw [Set.mem_singleton_iff] at hx
          subst hx
          exact ConjClasses.mem_carrier_mk
      rw [key]
      simp
    rcases hsing z hcard with h | h
    · exact hz h
    · exact h hcent
  push_neg at hnotcent
  obtain ⟨g, hg⟩ := hnotcent
  have hne : Subgroup.centralizer ({z} : Set G) ≠ ⊤ := by
    intro htop
    have hgmem : g ∈ Subgroup.centralizer ({z} : Set G) := by
      rw [htop]
      exact Subgroup.mem_top g
    have hcomm : z * g = g * z :=
      (Subgroup.mem_centralizer_iff.mp hgmem) z rfl
    exact hg hcomm.symm
  have hindex1 : (Subgroup.centralizer ({z} : Set G)).index ≠ 1 := by
    intro h1
    exact hne (Subgroup.index_eq_one.mp h1)
  have hindex0 : (Subgroup.centralizer ({z} : Set G)).index ≠ 0 :=
    Subgroup.index_ne_zero_of_finite
  have hindex2 : 2 ≤ (Subgroup.centralizer ({z} : Set G)).index := by omega
  have hmul := Subgroup.index_mul_card (Subgroup.centralizer ({z} : Set G))
  constructor
  · calc 2 * Nat.card (Subgroup.centralizer ({z} : Set G))
        ≤ (Subgroup.centralizer ({z} : Set G)).index *
            Nat.card (Subgroup.centralizer ({z} : Set G)) :=
          Nat.mul_le_mul_right _ hindex2
      _ = Nat.card G := hmul
  · exact ⟨(Subgroup.centralizer ({z} : Set G)).index, by rw [mul_comm]; exact hmul.symm⟩
