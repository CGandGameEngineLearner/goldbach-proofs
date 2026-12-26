import Mathlib

open Finset

private theorem card_carrier_mk_eq_one_ns36 {G : Type} [Group G] {z : G}
    (hz : ∀ g : G, g * z = z * g) : Nat.card (ConjClasses.mk z).carrier = 1 := by
  have hset : (ConjClasses.mk z).carrier = {z} := by
    ext b
    simp only [ConjClasses.mem_carrier_iff_mk_eq, Set.mem_singleton_iff]
    constructor
    · intro hb
      have hconj : IsConj b z := ConjClasses.mk_eq_mk_iff_isConj.mp hb
      obtain ⟨c, hc⟩ := isConj_iff.mp hconj
      have h1 : b = c⁻¹ * z * c := by
        rw [← hc]; group
      rw [h1, hz c⁻¹]; group
    · intro hb; rw [hb]
  rw [hset]; simp

private theorem exists_not_commute_ns36 {G : Type} [Group G] [Fintype G]
    (h : ∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d)
    {z : G} (hz : z ≠ 1) : ∃ g : G, g * z ≠ z * g := by
  by_contra hcon
  push_neg at hcon
  have h1 : Nat.card (ConjClasses.mk z).carrier = 1 :=
    card_carrier_mk_eq_one_ns36 hcon
  have h2 : Nat.card (ConjClasses.mk (1 : G)).carrier = 1 :=
    card_carrier_mk_eq_one_ns36 (fun g => by simp)
  have hmk : ConjClasses.mk z = ConjClasses.mk (1 : G) := h _ _ (by rw [h1, h2])
  have hconj : IsConj z (1 : G) := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
  obtain ⟨c, hc⟩ := isConj_iff.mp hconj
  apply hz
  have hzz : z = c⁻¹ * (1 : G) * c := by rw [← hc]; group
  rw [hzz]; group

private theorem even_card_filter_ns36 {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {p : G → Prop} [DecidablePred p]
    (hp : ∀ x : G, p x → p x⁻¹) (hfix : ∀ x : G, p x → x⁻¹ ≠ x) :
    Even (Finset.univ.filter p).card := by
  have hsum : ∑ x ∈ Finset.univ.filter p, (1 : ZMod 2) = 0 := by
    apply Finset.sum_involution (fun x _ => x⁻¹)
    · intro x hx
      decide
    · intro x hx _
      exact hfix x (Finset.mem_filter.mp hx).2
    · intro x hx
      simp
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hp x (Finset.mem_filter.mp hx).2⟩
  have hz : ((Finset.univ.filter p).card : ZMod 2) = 0 := by
    simpa using hsum
  exact ZMod.natCast_eq_zero_iff_even.mp hz

theorem Conjectures.PaperProblems.MarkelDistinctNonSelfInverseCountEvenGeTwo : ∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → Even (Nat.card {x : G // x⁻¹ ≠ x}) ∧ 2 ≤ Nat.card {x : G // x⁻¹ ≠ x} := by
  intro G _ _ _ h
  classical
  obtain ⟨z, hz⟩ := exists_ne (1 : G)
  obtain ⟨g, hg⟩ := exists_not_commute_ns36 h hz
  have hex : ∃ x : G, x⁻¹ ≠ x := by
    by_contra hcon
    push_neg at hcon
    apply hg
    have h1 : (g * z)⁻¹ = g * z := hcon (g * z)
    have h2 : (g * z)⁻¹ = z * g := by
      rw [mul_inv_rev, hcon z, hcon g]
    rw [h2] at h1
    exact h1.symm
  obtain ⟨x, hx⟩ := hex
  have heven : Even (Finset.univ.filter (fun y : G => y⁻¹ ≠ y)).card := by
    apply even_card_filter_ns36
    · intro y hy
      rw [inv_inv]
      exact Ne.symm hy
    · intro y hy
      exact hy
  have hge2 : 2 ≤ (Finset.univ.filter (fun y : G => y⁻¹ ≠ y)).card := by
    have hsub : ({x, x⁻¹} : Finset G)
        ⊆ Finset.univ.filter (fun y : G => y⁻¹ ≠ y) := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · simp [hx]
      · simp [Ne.symm hx]
    have hcard : ({x, x⁻¹} : Finset G).card = 2 := Finset.card_pair (Ne.symm hx)
    calc 2 = ({x, x⁻¹} : Finset G).card := hcard.symm
      _ ≤ _ := Finset.card_le_card hsub
  have hconv : Nat.card {y : G // y⁻¹ ≠ y}
      = (Finset.univ.filter (fun y : G => y⁻¹ ≠ y)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hconv]
  exact ⟨heven, hge2⟩
