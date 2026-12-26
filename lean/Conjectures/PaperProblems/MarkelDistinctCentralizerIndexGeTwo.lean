import Mathlib

theorem Conjectures.PaperProblems.MarkelDistinctCentralizerIndexGeTwo : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → ∀ z : G, z ≠ 1 → 2 ≤ (Subgroup.centralizer ({z} : Set G)).index ∧ (Subgroup.centralizer ({z} : Set G)).index ∣ Nat.card G ∧ Subgroup.centralizer ({z} : Set G) ≠ ⊤) := by
  intro G _ _ h z hz
  have aux (x : G) (t : Subgroup.centralizer ({x} : Set G) = ⊤) :
      (ConjClasses.mk x).carrier = {x} := by
    ext y
    rw [Set.mem_singleton_iff, ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
    constructor
    · intro e
      obtain ⟨u,hu⟩ := isConj_iff.mp e.symm
      have hc : u ∈ Subgroup.centralizer ({x} : Set G) := by rw [t]; trivial
      have hh := Subgroup.mem_centralizer_iff.mp hc x (Set.mem_singleton x)
      grind [mul_inv_cancel_right]
    · rintro rfl; exact IsConj.refl _
  have ht : Subgroup.centralizer ({z} : Set G) ≠ ⊤ := by
    intro t
    have e := h (ConjClasses.mk z) (ConjClasses.mk 1) (by
      rw [aux z t, aux 1 (by ext; simp [Subgroup.mem_centralizer_iff])]
      simp)
    have w := ConjClasses.mk_eq_mk_iff_isConj.mp e
    exact hz (by simpa using w)
  refine ⟨?_, Subgroup.index_dvd_card _, ht⟩
  have a := (Subgroup.centralizer ({z} : Set G)).index_pos
  have b := mt Subgroup.index_eq_one.mp ht
  omega
