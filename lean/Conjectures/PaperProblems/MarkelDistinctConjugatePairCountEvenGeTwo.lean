import Mathlib

open Finset


private theorem card_carrier_mk_eq_one_q37 {G : Type} [Group G] {z : G}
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

private theorem exists_not_commute_q37 {G : Type} [Group G] [Fintype G]
    (h : ∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d)
    {z : G} (hz : z ≠ 1) : ∃ g : G, g * z ≠ z * g := by
  by_contra hcon
  push_neg at hcon
  have h1 : Nat.card (ConjClasses.mk z).carrier = 1 :=
    card_carrier_mk_eq_one_q37 hcon
  have h2 : Nat.card (ConjClasses.mk (1 : G)).carrier = 1 :=
    card_carrier_mk_eq_one_q37 (fun g => by simp)
  have hmk : ConjClasses.mk z = ConjClasses.mk (1 : G) := h _ _ (by rw [h1, h2])
  have hconj : IsConj z (1 : G) := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
  obtain ⟨c, hc⟩ := isConj_iff.mp hconj
  apply hz
  have hzz : z = c⁻¹ * (1 : G) * c := by rw [← hc]; group
  rw [hzz]; group

private theorem even_card_filter_invol_q37 {α : Type} [Fintype α] [DecidableEq α]
    {p : α → Prop} [DecidablePred p] {f : α → α}
    (hinv : ∀ x : α, f (f x) = x)
    (hp : ∀ x : α, p x → p (f x)) (hfix : ∀ x : α, p x → f x ≠ x) :
    Even (Finset.univ.filter p).card := by
  have hsum : ∑ x ∈ Finset.univ.filter p, (1 : ZMod 2) = 0 := by
    apply Finset.sum_involution (fun x _ => f x)
    · intro x hx
      decide
    · intro x hx _
      exact hfix x (Finset.mem_filter.mp hx).2
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hp x (Finset.mem_filter.mp hx).2⟩
    · intro x hx
      exact hinv x
  have hz : ((Finset.univ.filter p).card : ZMod 2) = 0 := by
    simpa using hsum
  exact ZMod.natCast_eq_zero_iff_even.mp hz


theorem Conjectures.PaperProblems.MarkelDistinctConjugatePairCountEvenGeTwo : ∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → Even (Nat.card {q : G × G // IsConj q.1 q.2 ∧ q.1 ≠ q.2}) ∧ 2 ≤ Nat.card {q : G × G // IsConj q.1 q.2 ∧ q.1 ≠ q.2} := by
  intro G _ _ _ h
  classical
  obtain ⟨z, hz⟩ := exists_ne (1 : G)
  obtain ⟨g, hg⟩ := exists_not_commute_q37 h hz
  set b : G := g * z * g⁻¹ with hbdef
  have hzb : z ≠ b := by
    intro heq
    apply hg
    have h1 : g * z = b * g := by rw [hbdef]; group
    rw [← heq] at h1
    exact h1
  have hconj : IsConj z b := isConj_iff.mpr ⟨g, rfl⟩
  have heven : Even (Finset.univ.filter
      (fun q : G × G => IsConj q.1 q.2 ∧ q.1 ≠ q.2)).card := by
    apply even_card_filter_invol_q37 (f := Prod.swap)
    · intro q
      exact Prod.swap_swap q
    · intro q hq
      exact ⟨hq.1.symm, Ne.symm hq.2⟩
    · intro q hq hswap
      apply hq.2
      have h1 : q.2 = q.1 := by
        have := congrArg Prod.fst hswap
        simpa using this
      exact h1.symm
  have hge2 : 2 ≤ (Finset.univ.filter
      (fun q : G × G => IsConj q.1 q.2 ∧ q.1 ≠ q.2)).card := by
    have hpairne : (z, b) ≠ (b, z) := by
      intro heq
      apply hzb
      exact congrArg Prod.fst heq
    have hsub : ({(z, b), (b, z)} : Finset (G × G)) ⊆ Finset.univ.filter
        (fun q : G × G => IsConj q.1 q.2 ∧ q.1 ≠ q.2) := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hconj, hzb⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hconj.symm, Ne.symm hzb⟩
    have hcard : ({(z, b), (b, z)} : Finset (G × G)).card = 2 :=
      Finset.card_pair hpairne
    calc 2 = ({(z, b), (b, z)} : Finset (G × G)).card := hcard.symm
      _ ≤ _ := Finset.card_le_card hsub
  have hconv : Nat.card {q : G × G // IsConj q.1 q.2 ∧ q.1 ≠ q.2}
      = (Finset.univ.filter
          (fun q : G × G => IsConj q.1 q.2 ∧ q.1 ≠ q.2)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hconv]
  exact ⟨heven, hge2⟩
