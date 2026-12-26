import Mathlib

open Finset

private theorem isConj_inv_of_isConj_ie36 {G : Type} [Group G] {a b : G}
    (hab : IsConj a b) : IsConj a⁻¹ b⁻¹ := by
  obtain ⟨c, hc⟩ := isConj_iff.mp hab
  refine isConj_iff.mpr ⟨c, ?_⟩
  have hcc : c * a⁻¹ * c⁻¹ = (c * a * c⁻¹)⁻¹ := by group
  rw [hcc, hc]

private theorem exists_inverting_ie36 {G : Type} [Group G] [Fintype G]
    (h : ∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d)
    (x : G) : ∃ g : G, g * x * g⁻¹ = x⁻¹ := by
  have hcard : Nat.card (ConjClasses.mk x).carrier
      = Nat.card (ConjClasses.mk x⁻¹).carrier := by
    apply Nat.card_congr
    refine ⟨fun b => ⟨b.1⁻¹, ?_⟩, fun b => ⟨b.1⁻¹, ?_⟩, fun b => ?_, fun b => ?_⟩
    · have hb : ConjClasses.mk b.1 = ConjClasses.mk x :=
        ConjClasses.mem_carrier_iff_mk_eq.mp b.2
      have hconj : IsConj b.1⁻¹ x⁻¹ :=
        isConj_inv_of_isConj_ie36 (ConjClasses.mk_eq_mk_iff_isConj.mp hb)
      exact ConjClasses.mem_carrier_iff_mk_eq.mpr
        (ConjClasses.mk_eq_mk_iff_isConj.mpr hconj)
    · have hb : ConjClasses.mk b.1 = ConjClasses.mk x⁻¹ :=
        ConjClasses.mem_carrier_iff_mk_eq.mp b.2
      have hconj : IsConj b.1⁻¹ x⁻¹⁻¹ :=
        isConj_inv_of_isConj_ie36 (ConjClasses.mk_eq_mk_iff_isConj.mp hb)
      rw [inv_inv] at hconj
      exact ConjClasses.mem_carrier_iff_mk_eq.mpr
        (ConjClasses.mk_eq_mk_iff_isConj.mpr hconj)
    · ext; simp
    · ext; simp
  have hmk : ConjClasses.mk x = ConjClasses.mk x⁻¹ := h _ _ hcard
  have hconj : IsConj x x⁻¹ := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
  exact isConj_iff.mp hconj

theorem Conjectures.PaperProblems.MarkelDistinctInvertingElementEvenOrder : ∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → ∀ z : G, z⁻¹ ≠ z → ∃ c : G, c * z * c⁻¹ = z⁻¹ ∧ Even (orderOf c) := by
  intro G _ _ h z hz
  obtain ⟨c, hc⟩ := exists_inverting_ie36 h z
  refine ⟨c, hc, ?_⟩
  rcases Nat.even_or_odd (orderOf c) with heven | hodd
  · exact heven
  · exfalso
    have h1 : c ^ 2 * z * (c ^ 2)⁻¹ = z := by
      calc c ^ 2 * z * (c ^ 2)⁻¹ = c * (c * z * c⁻¹) * c⁻¹ := by simp only [pow_two]; group
        _ = c * z⁻¹ * c⁻¹ := by rw [hc]
        _ = (c * z * c⁻¹)⁻¹ := by group
        _ = z := by rw [hc]; simp
    have hcomm2 : c ^ 2 * z = z * c ^ 2 := by
      calc c ^ 2 * z = (c ^ 2 * z * (c ^ 2)⁻¹) * c ^ 2 := by simp only [pow_two]; group
        _ = z * c ^ 2 := by rw [h1]
    have hcomm : Commute (c ^ 2) z := hcomm2
    obtain ⟨t, ht⟩ := hodd
    have hceq : c = (c ^ 2) ^ (t + 1) := by
      have h2 : (c ^ 2) ^ (t + 1) = c := by
        calc (c ^ 2) ^ (t + 1) = c ^ (orderOf c + 1) := by
              rw [← pow_mul]
              congr 1
              omega
          _ = c := by rw [pow_succ, pow_orderOf_eq_one, one_mul]
      exact h2.symm
    have hcz : c * z = z * c := by
      rw [hceq]
      exact hcomm.pow_left (t + 1)
    have hconjz : c * z * c⁻¹ = z := by
      calc c * z * c⁻¹ = z * c * c⁻¹ := by rw [hcz]
        _ = z := by group
    rw [hc] at hconjz
    exact hz hconjz
