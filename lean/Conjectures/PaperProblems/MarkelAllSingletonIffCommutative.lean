import Mathlib

theorem Conjectures.PaperProblems.MarkelAllSingletonIffCommutative : (∀ (G : Type) [Group G] [Fintype G], (∀ z : G, Nat.card (ConjClasses.mk z).carrier = 1) ↔ ∀ a b : G, a * b = b * a) := by
  intro G _ _
  have hcenter : ∀ z : G, Nat.card (ConjClasses.mk z).carrier = 1 ↔ z ∈ Subgroup.center G := by
    intro z
    constructor
    · intro hcard
      rw [Subgroup.mem_center_iff]
      intro g
      have hncard : (ConjClasses.mk z).carrier.ncard = 1 := by
        rw [← Nat.card_coe_set_eq]
        exact hcard
      obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hncard
      have hzmem : z ∈ (ConjClasses.mk z).carrier := ConjClasses.mem_carrier_mk
      have hwmem : g * z * g⁻¹ ∈ (ConjClasses.mk z).carrier := by
        rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj,
          isConj_iff]
        exact ⟨g⁻¹, by group⟩
      rw [ha] at hzmem hwmem
      have hw : g * z * g⁻¹ = z := by
        rw [Set.mem_singleton_iff] at hzmem hwmem
        rw [hwmem, hzmem]
      have h := congrArg (fun x => x * g) hw
      simpa [mul_assoc] using h
    · intro hz
      rw [Subgroup.mem_center_iff] at hz
      have key : (ConjClasses.mk z).carrier = {z} := by
        ext h
        constructor
        · intro hh
          have hmk : ConjClasses.mk h = ConjClasses.mk z :=
            ConjClasses.mem_carrier_iff_mk_eq.mp hh
          have hconj : IsConj h z := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
          obtain ⟨c, hc⟩ := isConj_iff.mp hconj
          have h1 : c * h = z * c := by
            calc c * h = c * h * c⁻¹ * c := by simp [mul_assoc]
            _ = z * c := by rw [hc]
          have h2 : c * h = c * z := by rw [h1, ← hz c]
          exact Set.mem_singleton_iff.mpr (mul_left_cancel h2)
        · intro hh
          rw [Set.mem_singleton_iff] at hh
          subst hh
          exact ConjClasses.mem_carrier_mk
      rw [key]
      simp
  constructor
  · intro hall a b
    have ha : a ∈ Subgroup.center G := (hcenter a).mp (hall a)
    rw [Subgroup.mem_center_iff] at ha
    exact (ha b).symm
  · intro hcomm z
    apply (hcenter z).mpr
    rw [Subgroup.mem_center_iff]
    intro g
    exact hcomm g z
