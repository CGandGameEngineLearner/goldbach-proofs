import Mathlib

open ConjClasses

private theorem proper : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∀ z : G, z ≠ 1 → Subgroup.centralizer ({z} : Set G) ≠ ⊤) := by
  classical
  intro G _ _ hd _ z hz h
  have c : (ConjClasses.mk z).carrier = {z} := by
    ext a
    rw [mem_carrier_iff_mk_eq, mk_eq_mk_iff_isConj, Set.mem_singleton_iff]
    constructor
    · intro ha
      obtain ⟨g,he⟩ := isConj_iff.mp ha.symm
      have hg : g ∈ Subgroup.centralizer ({z} : Set G) := by rw [h]; trivial
      have eg := Subgroup.mem_centralizer_singleton_iff.mp hg
      rw [← he, eg.eq, mul_inv_cancel_right]
    · rintro rfl
      exact IsConj.refl _
  have e : (ConjClasses.mk (1:G)).carrier = {1} := by
    ext y
    simp [mem_carrier_iff_mk_eq,mk_eq_mk_iff_isConj]
  have eq := hd (ConjClasses.mk z) (ConjClasses.mk (1:G)) (by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, c, e, Set.ncard_singleton, Set.ncard_singleton])
  exact hz (by simpa [mk_eq_mk_iff_isConj] using eq)

theorem Conjectures.PaperProblems.MarkelDistinctInvolutionCentralizerCountEven : (∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → ∀ a : G, a ≠ 1 → a ^ 2 = 1 → Even (Nat.card {x : G // x * a = a * x}) ∧ 2 ≤ Nat.card {x : G // x * a = a * x} ∧ Nat.card {x : G // x * a = a * x} < Nat.card G) := by
  intro G _ _ _ hd a ha h2
  let C := Subgroup.centralizer ({a} : Set G)
  let z : C := ⟨a, Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl _)⟩
  have hz : orderOf z = 2 := by
    apply orderOf_eq_prime _ (fun e => ha (congrArg Subtype.val e))
    exact Subtype.ext h2
  have he : {x : G // x * a = a * x} ≃ C := Equiv.subtypeEquivRight fun x => by
    change x * a = a * x ↔ x ∈ Subgroup.centralizer ({a} : Set G)
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact Iff.rfl
  rw [Nat.card_congr he]
  have d : 2 ∣ Nat.card C := hz ▸ orderOf_dvd_natCard z
  refine ⟨even_iff_two_dvd.mpr d, Nat.le_of_dvd Nat.card_pos d, ?_⟩
  have p : C ≠ ⊤ := proper G hd ⟨a,ha⟩ a ha
  exact lt_of_le_of_ne C.card_le_card_group fun e => p (Subgroup.eq_top_of_card_eq C e)
