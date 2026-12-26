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


private theorem isConj_inv_of_isConj_q37 {G : Type} [Group G] {a b : G}
    (hab : IsConj a b) : IsConj a⁻¹ b⁻¹ := by
  obtain ⟨c, hc⟩ := isConj_iff.mp hab
  refine isConj_iff.mpr ⟨c, ?_⟩
  have hcc : c * a⁻¹ * c⁻¹ = (c * a * c⁻¹)⁻¹ := by group
  rw [hcc, hc]

private theorem exists_inverting_q37 {G : Type} [Group G] [Fintype G]
    (h : ∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d)
    (x : G) : ∃ g : G, g * x * g⁻¹ = x⁻¹ := by
  have hcard : Nat.card (ConjClasses.mk x).carrier
      = Nat.card (ConjClasses.mk x⁻¹).carrier := by
    apply Nat.card_congr
    refine ⟨fun b => ⟨b.1⁻¹, ?_⟩, fun b => ⟨b.1⁻¹, ?_⟩, fun b => ?_, fun b => ?_⟩
    · have hb : ConjClasses.mk b.1 = ConjClasses.mk x :=
        ConjClasses.mem_carrier_iff_mk_eq.mp b.2
      have hconj : IsConj b.1⁻¹ x⁻¹ :=
        isConj_inv_of_isConj_q37 (ConjClasses.mk_eq_mk_iff_isConj.mp hb)
      exact ConjClasses.mem_carrier_iff_mk_eq.mpr
        (ConjClasses.mk_eq_mk_iff_isConj.mpr hconj)
    · have hb : ConjClasses.mk b.1 = ConjClasses.mk x⁻¹ :=
        ConjClasses.mem_carrier_iff_mk_eq.mp b.2
      have hconj : IsConj b.1⁻¹ x⁻¹⁻¹ :=
        isConj_inv_of_isConj_q37 (ConjClasses.mk_eq_mk_iff_isConj.mp hb)
      rw [inv_inv] at hconj
      exact ConjClasses.mem_carrier_iff_mk_eq.mpr
        (ConjClasses.mk_eq_mk_iff_isConj.mpr hconj)
    · ext; simp
    · ext; simp
  have hmk : ConjClasses.mk x = ConjClasses.mk x⁻¹ := h _ _ hcard
  have hconj : IsConj x x⁻¹ := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
  exact isConj_iff.mp hconj

private theorem even_card_filter_inv_q37 {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {p : G → Prop} [DecidablePred p]
    (hp : ∀ x : G, p x → p x⁻¹) (hfix : ∀ x : G, p x → x⁻¹ ≠ x) :
    Even (Finset.univ.filter p).card :=
  even_card_filter_invol_q37 (fun x => inv_inv x) hp hfix

private theorem exists_involution_of_even_order_q37 {G : Type} [Group G] [Fintype G]
    {z : G} (hz : z ≠ 1) (heven : Even (orderOf z)) :
    ∃ a : G, a ≠ 1 ∧ a ^ 2 = 1 := by
  obtain ⟨k, hk⟩ := heven
  have hpos : 0 < orderOf z := orderOf_pos _
  have hkpos : 0 < k := by omega
  refine ⟨z ^ k, ?_, ?_⟩
  · intro hzk
    have hdvd : orderOf z ∣ k := orderOf_dvd_iff_pow_eq_one.mpr hzk
    have hle : orderOf z ≤ k := Nat.le_of_dvd hkpos hdvd
    omega
  · have h2 : z ^ (2 * k) = 1 := by
      have hkk : 2 * k = orderOf z := by omega
      rw [hkk]; exact pow_orderOf_eq_one z
    calc (z ^ k) ^ 2 = z ^ (2 * k) := by rw [← pow_mul]; ring_nf
      _ = 1 := h2

private theorem conj_pow_inverting_q37 {G : Type} [Group G] {g z : G}
    (hg : g * z * g⁻¹ = z⁻¹) :
    ∀ n : ℕ, g ^ n * z * (g ^ n)⁻¹ = if Even n then z else z⁻¹ := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : g ^ (n + 1) * z * (g ^ (n + 1))⁻¹
        = g * (g ^ n * z * (g ^ n)⁻¹) * g⁻¹ := by
      rw [pow_succ]; group
    rw [hstep, ih]
    by_cases hn : Even n
    · have hnot : ¬ Even (n + 1) := by
        intro hev
        obtain ⟨s, hs⟩ := hev
        obtain ⟨t, ht⟩ := Even.add_one hn
        omega
      rw [if_pos hn, if_neg hnot]
      exact hg
    · have hodd : Even (n + 1) := Nat.even_add_one.mpr hn
      rw [if_neg hn, if_pos hodd]
      have hg2 : g * z⁻¹ * g⁻¹ = (g * z * g⁻¹)⁻¹ := by group
      rw [hg2, hg, inv_inv]

private theorem exists_involution_q37 {G : Type} [Group G] [Fintype G] [Nontrivial G]
    (h : ∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) :
    ∃ a : G, a ≠ 1 ∧ a ^ 2 = 1 := by
  obtain ⟨z, hz⟩ := exists_ne (1 : G)
  rcases Nat.even_or_odd (orderOf z) with heven | hodd
  · exact exists_involution_of_even_order_q37 hz heven
  · obtain ⟨g, hg⟩ := exists_inverting_q37 h z
    have hzne : z ≠ z⁻¹ := by
      intro hzz
      have hz2 : z ^ 2 = 1 := by
        rw [pow_two]; exact inv_eq_iff_mul_eq_one.mp hzz.symm
      have hdvd : orderOf z ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr hz2
      have hord1 : orderOf z = 1 := by
        have hle : orderOf z ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
        have hpos : 0 < orderOf z := orderOf_pos _
        obtain ⟨t, ht⟩ := hodd
        omega
      exact hz (orderOf_eq_one_iff.mp hord1)
    have hg1 : g ≠ 1 := by
      intro hg1
      rw [hg1] at hg
      simp at hg
      exact hzne hg
    rcases Nat.even_or_odd (orderOf g) with heven | hoddg
    · exact exists_involution_of_even_order_q37 hg1 heven
    · exfalso
      have hform := conj_pow_inverting_q37 hg (orderOf g)
      have hnot : ¬ Even (orderOf g) := by
        intro hev
        obtain ⟨s, hs⟩ := hev
        obtain ⟨t, ht⟩ := hoddg
        omega
      rw [if_neg hnot, pow_orderOf_eq_one] at hform
      simp at hform
      exact hzne hform

private theorem involution_filter_card_q37 {G : Type} [Group G] [Fintype G]
    [Nontrivial G] [DecidableEq G]
    (h : ∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) :
    Odd (Finset.univ.filter (fun x : G => x ≠ 1 ∧ x ^ 2 = 1)).card ∧
      3 ≤ (Finset.univ.filter (fun x : G => x ≠ 1 ∧ x ^ 2 = 1)).card := by
  classical
  obtain ⟨a, ha1, ha2⟩ := exists_involution_q37 h
  obtain ⟨g, hg⟩ := exists_not_commute_q37 h ha1
  set b : G := g * a * g⁻¹ with hbdef
  have hb1 : b ≠ 1 := by
    intro hb
    apply ha1
    have h1 : a = g⁻¹ * b * g := by rw [hbdef]; group
    rw [h1, hb]; group
  have hb2 : b ^ 2 = 1 := by
    have h1 : b ^ 2 = g * a ^ 2 * g⁻¹ := by
      simp only [hbdef, pow_two]; group
    rw [h1, ha2]; group
  have hab : a ≠ b := by
    intro hab
    apply hg
    have h1 : g * a = b * g := by rw [hbdef]; group
    rw [← hab] at h1
    exact h1
  have hge2 : 2 ≤ (Finset.univ.filter
      (fun x : G => x ≠ 1 ∧ x ^ 2 = 1)).card := by
    have hsub : ({a, b} : Finset G) ⊆ Finset.univ.filter
        (fun x : G => x ≠ 1 ∧ x ^ 2 = 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [ha1, ha2, hb1, hb2]
    have hcard : ({a, b} : Finset G).card = 2 := Finset.card_pair hab
    calc 2 = ({a, b} : Finset G).card := hcard.symm
      _ ≤ _ := Finset.card_le_card hsub
  have htotal : Even (Fintype.card G) := by
    have hord : orderOf a = 2 := by
      have hdvd : orderOf a ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr ha2
      have hle : orderOf a ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      have hpos : 0 < orderOf a := orderOf_pos a
      have hne1 : orderOf a ≠ 1 := by
        intro h1; exact ha1 (orderOf_eq_one_iff.mp h1)
      omega
    obtain ⟨t, ht⟩ : 2 ∣ Fintype.card G := by
      have hdvd : orderOf a ∣ Fintype.card G := orderOf_dvd_card
      rwa [hord] at hdvd
    exact ⟨t, by omega⟩
  have hq : Even (Finset.univ.filter (fun x : G => ¬ x ^ 2 = 1)).card := by
    apply even_card_filter_inv_q37
    · intro x hx hxi
      apply hx
      have h1 : ((x⁻¹) ^ 2)⁻¹ = x ^ 2 := by group
      rw [hxi] at h1
      simpa using h1.symm
    · intro x hx hxx
      apply hx
      rw [pow_two]; exact inv_eq_iff_mul_eq_one.mp hxx
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset G)) (p := fun x : G => x ^ 2 = 1)
  rw [Finset.card_univ] at hpart
  have hsq : Even (Finset.univ.filter (fun x : G => x ^ 2 = 1)).card := by
    obtain ⟨u, hu⟩ := htotal
    obtain ⟨v, hv⟩ := hq
    exact ⟨u - v, by omega⟩
  have hinsert : Finset.univ.filter (fun x : G => x ^ 2 = 1)
      = insert 1 (Finset.univ.filter (fun x : G => x ≠ 1 ∧ x ^ 2 = 1)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hx
      by_cases hx1 : x = 1
      · exact Or.inl hx1
      · exact Or.inr ⟨hx1, hx⟩
    · rintro (rfl | ⟨-, hx⟩)
      · simp
      · exact hx
  have hcard1 : (Finset.univ.filter (fun x : G => x ^ 2 = 1)).card
      = (Finset.univ.filter (fun x : G => x ≠ 1 ∧ x ^ 2 = 1)).card + 1 := by
    rw [hinsert, Finset.card_insert_of_notMem]
    simp
  obtain ⟨u, hu⟩ := hsq
  have hodd : Odd (Finset.univ.filter
      (fun x : G => x ≠ 1 ∧ x ^ 2 = 1)).card := ⟨u - 1, by omega⟩
  exact ⟨hodd, by omega⟩


theorem Conjectures.PaperProblems.MarkelDistinctCommutingPairCountEvenGeEight : ∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → Even (Nat.card {q : G × G // q.1 * q.2 = q.2 * q.1}) ∧ 8 ≤ Nat.card {q : G × G // q.1 * q.2 = q.2 * q.1} := by
  intro G _ _ _ h
  classical
  obtain ⟨a, ha1, ha2⟩ := exists_involution_q37 h
  obtain ⟨g, hg⟩ := exists_not_commute_q37 h ha1
  set b : G := g * a * g⁻¹ with hbdef
  have hb1 : b ≠ 1 := by
    intro hb
    apply ha1
    have h1 : a = g⁻¹ * b * g := by rw [hbdef]; group
    rw [h1, hb]; group
  have hab : a ≠ b := by
    intro hab
    apply hg
    have h1 : g * a = b * g := by rw [hbdef]; group
    rw [← hab] at h1
    exact h1
  have htotal_even : Even (Fintype.card G) := by
    have hord : orderOf a = 2 := by
      have hdvd : orderOf a ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr ha2
      have hle : orderOf a ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      have hpos : 0 < orderOf a := orderOf_pos a
      have hne1 : orderOf a ≠ 1 := by
        intro h1; exact ha1 (orderOf_eq_one_iff.mp h1)
      omega
    obtain ⟨t, ht⟩ : 2 ∣ Fintype.card G := by
      have hdvd : orderOf a ∣ Fintype.card G := orderOf_dvd_card
      rwa [hord] at hdvd
    exact ⟨t, by omega⟩
  have hdiag : Finset.univ.filter
        (fun q : G × G => q.1 * q.2 = q.2 * q.1 ∧ q.1 = q.2)
      = Finset.univ.image (fun x : G => (x, x)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨-, hdiag⟩
      refine ⟨q.1, ?_⟩
      show (q.1, q.1) = q
      ext <;> simp [hdiag]
    · rintro ⟨x, -, rfl⟩
      exact And.intro rfl rfl
  have hdiag_card : (Finset.univ.filter
        (fun q : G × G => q.1 * q.2 = q.2 * q.1 ∧ q.1 = q.2)).card
      = Fintype.card G := by
    rw [hdiag, Finset.card_image_of_injective]
    · simp
    · intro x y hxy
      exact congrArg Prod.fst hxy
  have hoff_even : Even (Finset.univ.filter
      (fun q : G × G => q.1 * q.2 = q.2 * q.1 ∧ ¬ q.1 = q.2)).card := by
    apply even_card_filter_invol_q37 (f := Prod.swap)
    · intro q
      exact Prod.swap_swap q
    · intro q hq
      exact ⟨hq.1.symm, fun heq => hq.2 heq.symm⟩
    · intro q hq hswap
      apply hq.2
      have h1 : q.2 = q.1 := by
        have := congrArg Prod.fst hswap
        simpa using this
      exact h1.symm
  have hpart := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun q : G × G => q.1 * q.2 = q.2 * q.1))
    (p := fun q : G × G => q.1 = q.2)
  rw [Finset.filter_filter, Finset.filter_filter] at hpart
  have heven : Even (Finset.univ.filter
      (fun q : G × G => q.1 * q.2 = q.2 * q.1)).card := by
    obtain ⟨u, hu⟩ := htotal_even
    obtain ⟨v, hv⟩ := hoff_even
    exact ⟨u + v, by omega⟩
  have hge7 : 7 ≤ (Finset.univ.filter
      (fun q : G × G => q.1 * q.2 = q.2 * q.1)).card := by
    have hsub : ({(1, 1), (1, a), (1, b), (a, 1), (b, 1), (a, a), (b, b)}
        : Finset (G × G)) ⊆ Finset.univ.filter
        (fun q : G × G => q.1 * q.2 = q.2 * q.1) := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hcard : ({(1, 1), (1, a), (1, b), (a, 1), (b, 1), (a, a), (b, b)}
        : Finset (G × G)).card = 7 := by
      have h1a : (1 : G) ≠ a := Ne.symm ha1
      have h1b : (1 : G) ≠ b := Ne.symm hb1
      simp [Finset.card_insert_of_notMem, ha1, hb1, hab, h1a, h1b,
        Ne.symm hab]
    calc 7 = ({(1, 1), (1, a), (1, b), (a, 1), (b, 1), (a, a), (b, b)}
          : Finset (G × G)).card := hcard.symm
      _ ≤ _ := Finset.card_le_card hsub
  have hconv : Nat.card {q : G × G // q.1 * q.2 = q.2 * q.1}
      = (Finset.univ.filter (fun q : G × G => q.1 * q.2 = q.2 * q.1)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hconv]
  obtain ⟨k, hk⟩ := heven
  exact ⟨⟨k, hk⟩, by omega⟩
