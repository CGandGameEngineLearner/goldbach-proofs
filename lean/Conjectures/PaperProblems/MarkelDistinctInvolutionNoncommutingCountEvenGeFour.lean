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


theorem Conjectures.PaperProblems.MarkelDistinctInvolutionNoncommutingCountEvenGeFour : ∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → ∀ a : G, a ≠ 1 → a ^ 2 = 1 → Even (Nat.card {x : G // x * a ≠ a * x}) ∧ 4 ≤ Nat.card {x : G // x * a ≠ a * x} := by
  intro G _ _ _ h a ha1 ha2
  classical
  have haa : a * a = 1 := by rw [← pow_two]; exact ha2
  obtain ⟨g, hg⟩ := exists_not_commute_q37 h ha1
  have hpres : ∀ x : G, x * a ≠ a * x → (x * a) * a ≠ a * (x * a) := by
    intro x hx heq
    apply hx
    have h1 : x = a * x * a := by
      have h2 : (x * a) * a = x := by
        calc (x * a) * a = x * (a * a) := by rw [mul_assoc]
          _ = x := by rw [haa, mul_one]
      rw [h2] at heq
      calc x = a * (x * a) := heq
        _ = a * x * a := by rw [mul_assoc]
    calc x * a = (a * x * a) * a := congrArg (fun t : G => t * a) h1
      _ = a * x := by
        calc (a * x * a) * a = a * x * (a * a) := by
              rw [mul_assoc (a * x) a a]
          _ = a * x := by rw [haa, mul_one]
  have hge3 : 3 ≤ (Finset.univ.filter (fun x : G => x * a ≠ a * x)).card := by
    have hga : (g * a) * a ≠ a * (g * a) := hpres g hg
    have hag : (a * g) * a ≠ a * (a * g) := by
      intro heq
      apply hg
      have h1 : a * (a * g) = g := by
        calc a * (a * g) = (a * a) * g := by rw [mul_assoc]
          _ = g := by rw [haa, one_mul]
      rw [h1] at heq
      have h2 : a * ((a * g) * a) = g * a := by
        calc a * ((a * g) * a) = (a * (a * g)) * a := (mul_assoc a (a * g) a).symm
          _ = g * a := by rw [h1]
      calc g * a = a * ((a * g) * a) := h2.symm
        _ = a * g := by rw [heq]
    have hne1 : g ≠ g * a := by
      intro heq
      apply ha1
      have h1 : g * a = g * 1 := by rw [mul_one]; exact heq.symm
      exact mul_left_cancel h1
    have hne2 : g ≠ a * g := by
      intro heq
      apply ha1
      have h1 : a * g = 1 * g := by rw [one_mul]; exact heq.symm
      exact mul_right_cancel h1
    have hsub : ({g, g * a, a * g} : Finset G) ⊆ Finset.univ.filter
        (fun x : G => x * a ≠ a * x) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [hg, hga, hag]
    have hcard : ({g, g * a, a * g} : Finset G).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hg]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      push_neg
      exact ⟨hne1, hne2⟩
    calc 3 = ({g, g * a, a * g} : Finset G).card := hcard.symm
      _ ≤ _ := Finset.card_le_card hsub
  have heven : Even (Finset.univ.filter (fun x : G => x * a ≠ a * x)).card := by
    apply even_card_filter_invol_q37 (f := fun x : G => x * a)
    · intro x
      calc (x * a) * a = x * (a * a) := by rw [mul_assoc]
        _ = x := by rw [haa, mul_one]
    · intro x hx
      exact hpres x hx
    · intro x hx hfix
      apply ha1
      have h1 : x * a = x * 1 := by rw [mul_one]; exact hfix
      exact mul_left_cancel h1
  have hconv : Nat.card {x : G // x * a ≠ a * x}
      = (Finset.univ.filter (fun x : G => x * a ≠ a * x)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hconv]
  obtain ⟨k, hk⟩ := heven
  exact ⟨⟨k, hk⟩, by omega⟩
