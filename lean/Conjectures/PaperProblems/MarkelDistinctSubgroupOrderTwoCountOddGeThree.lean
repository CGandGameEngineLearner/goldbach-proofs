import Mathlib

open Finset

private theorem card_carrier_mk_eq_one_of_commute_all {G : Type} [Group G] {z : G}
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

private theorem exists_not_commute_b35 {G : Type} [Group G] [Fintype G]
    (h : ∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d)
    {z : G} (hz : z ≠ 1) : ∃ g : G, g * z ≠ z * g := by
  by_contra hcon
  push_neg at hcon
  have h1 : Nat.card (ConjClasses.mk z).carrier = 1 :=
    card_carrier_mk_eq_one_of_commute_all hcon
  have h2 : Nat.card (ConjClasses.mk (1 : G)).carrier = 1 :=
    card_carrier_mk_eq_one_of_commute_all (fun g => by simp)
  have hmk : ConjClasses.mk z = ConjClasses.mk (1 : G) := h _ _ (by rw [h1, h2])
  have hconj : IsConj z (1 : G) := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
  obtain ⟨c, hc⟩ := isConj_iff.mp hconj
  apply hz
  have hzz : z = c⁻¹ * (1 : G) * c := by rw [← hc]; group
  rw [hzz]; group

private theorem isConj_inv_of_isConj_b35 {G : Type} [Group G] {a b : G}
    (hab : IsConj a b) : IsConj a⁻¹ b⁻¹ := by
  obtain ⟨c, hc⟩ := isConj_iff.mp hab
  refine isConj_iff.mpr ⟨c, ?_⟩
  have hcc : c * a⁻¹ * c⁻¹ = (c * a * c⁻¹)⁻¹ := by group
  rw [hcc, hc]

private theorem exists_inverting_b35 {G : Type} [Group G] [Fintype G]
    (h : ∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d)
    (x : G) : ∃ g : G, g * x * g⁻¹ = x⁻¹ := by
  have hcard : Nat.card (ConjClasses.mk x).carrier
      = Nat.card (ConjClasses.mk x⁻¹).carrier := by
    apply Nat.card_congr
    refine ⟨fun b => ⟨b.1⁻¹, ?_⟩, fun b => ⟨b.1⁻¹, ?_⟩, fun b => ?_, fun b => ?_⟩
    · have hb : ConjClasses.mk b.1 = ConjClasses.mk x :=
        ConjClasses.mem_carrier_iff_mk_eq.mp b.2
      have hconj : IsConj b.1⁻¹ x⁻¹ :=
        isConj_inv_of_isConj_b35 (ConjClasses.mk_eq_mk_iff_isConj.mp hb)
      exact ConjClasses.mem_carrier_iff_mk_eq.mpr
        (ConjClasses.mk_eq_mk_iff_isConj.mpr hconj)
    · have hb : ConjClasses.mk b.1 = ConjClasses.mk x⁻¹ :=
        ConjClasses.mem_carrier_iff_mk_eq.mp b.2
      have hconj : IsConj b.1⁻¹ x⁻¹⁻¹ :=
        isConj_inv_of_isConj_b35 (ConjClasses.mk_eq_mk_iff_isConj.mp hb)
      rw [inv_inv] at hconj
      exact ConjClasses.mem_carrier_iff_mk_eq.mpr
        (ConjClasses.mk_eq_mk_iff_isConj.mpr hconj)
    · ext; simp
    · ext; simp
  have hmk : ConjClasses.mk x = ConjClasses.mk x⁻¹ := h _ _ hcard
  have hconj : IsConj x x⁻¹ := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
  exact isConj_iff.mp hconj

private theorem even_card_filter_b35 {G : Type} [Group G] [Fintype G] [DecidableEq G]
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

private theorem exists_involution_of_even_order_b35 {G : Type} [Group G] [Fintype G]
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

private theorem conj_pow_inverting_b35 {G : Type} [Group G] {g z : G}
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
    · rw [if_pos hn, if_neg ((by intro hev; obtain ⟨s, hs⟩ := hev; obtain ⟨t, ht⟩ := Even.add_one hn; omega))]
      exact hg
    · have hodd : Even (n + 1) := Nat.even_add_one.mpr hn
      rw [if_neg hn, if_pos hodd]
      have hg2 : g * z⁻¹ * g⁻¹ = (g * z * g⁻¹)⁻¹ := by group
      rw [hg2, hg, inv_inv]

private theorem exists_involution_b35 {G : Type} [Group G] [Fintype G] [Nontrivial G]
    (h : ∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) :
    ∃ a : G, a ≠ 1 ∧ a ^ 2 = 1 := by
  obtain ⟨z, hz⟩ := exists_ne (1 : G)
  rcases Nat.even_or_odd (orderOf z) with heven | hodd
  · exact exists_involution_of_even_order_b35 hz heven
  · obtain ⟨g, hg⟩ := exists_inverting_b35 h z
    have hzne : z ≠ z⁻¹ := by
      intro hzz
      have hz2 : z ^ 2 = 1 := by rw [pow_two]; exact inv_eq_iff_mul_eq_one.mp hzz.symm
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
    · exact exists_involution_of_even_order_b35 hg1 heven
    · exfalso
      have hform := conj_pow_inverting_b35 hg (orderOf g)
      rw [if_neg ((by intro hev; obtain ⟨s, hs⟩ := hev; obtain ⟨t, ht⟩ := hoddg; omega)), pow_orderOf_eq_one] at hform
      simp at hform
      exact hzne hform

private theorem involution_count_b35 : ∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → Odd (Nat.card {x : G // x ≠ 1 ∧ x ^ 2 = 1}) ∧ 3 ≤ Nat.card {x : G // x ≠ 1 ∧ x ^ 2 = 1} := by
  intro G _ _ _ h
  classical
  obtain ⟨a, ha1, ha2⟩ := exists_involution_b35 h
  obtain ⟨g, hg⟩ := exists_not_commute_b35 h ha1
  set b : G := g * a * g⁻¹ with hbdef
  have hb1 : b ≠ 1 := by
    intro hb
    apply ha1
    have h1 : a = g⁻¹ * b * g := by rw [hbdef]; group
    rw [h1, hb]; group
  have hb2 : b ^ 2 = 1 := by
    have h1 : b ^ 2 = g * a ^ 2 * g⁻¹ := by simp only [hbdef, pow_two]; group
    rw [h1, ha2]; group
  have hab : a ≠ b := by
    intro hab
    apply hg
    have h1 : g * a = b * g := by rw [hbdef]; group
    rw [← hab] at h1
    exact h1
  have hge2 : 2 ≤ (Finset.univ.filter (fun x : G => x ≠ 1 ∧ x ^ 2 = 1)).card := by
    have hsub : ({a, b} : Finset G) ⊆ Finset.univ.filter (fun x : G => x ≠ 1 ∧ x ^ 2 = 1) := by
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
    apply even_card_filter_b35
    · intro x hx
      intro hxi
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
  have hodd : Odd (Finset.univ.filter (fun x : G => x ≠ 1 ∧ x ^ 2 = 1)).card :=
    ⟨u - 1, by omega⟩
  have hconv : Nat.card {x : G // x ≠ 1 ∧ x ^ 2 = 1}
      = (Finset.univ.filter (fun x : G => x ≠ 1 ∧ x ^ 2 = 1)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hconv]
  exact ⟨hodd, by omega⟩


private theorem exists_involution_of_card_two_b35 {G : Type} [Group G] [Fintype G]
    {H : Subgroup G} (hH : Nat.card H = 2) :
    ∃ a : G, a ∈ H ∧ a ≠ 1 ∧ a ^ 2 = 1 ∧ ∀ b : G, b ∈ H → b ≠ 1 → b = a := by
  classical
  have hcard : Fintype.card H = 2 := by rw [← Nat.card_eq_fintype_card]; exact hH
  obtain ⟨u, hu⟩ : ∃ u : H, u ≠ 1 := by
    by_contra hcon
    push_neg at hcon
    have : Fintype.card H = 1 := Fintype.card_eq_one_iff.mpr ⟨1, fun x => hcon x⟩
    omega
  refine ⟨u.1, u.2, fun h1 => hu (Subtype.ext h1), ?_, ?_⟩
  · have hdvd : orderOf u.1 ∣ Nat.card H := by
      have hle : Subgroup.zpowers u.1 ≤ H := Subgroup.zpowers_le.mpr u.2
      have h3 := Subgroup.card_dvd_of_le hle
      rwa [Nat.card_zpowers] at h3
    rw [hH] at hdvd
    have hle : orderOf u.1 ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hpos : 0 < orderOf u.1 := orderOf_pos _
    have hne1 : orderOf u.1 ≠ 1 := by
      intro h1; exact (fun hh : u.1 = 1 => hu (Subtype.ext hh)) (orderOf_eq_one_iff.mp h1)
    have hord : orderOf u.1 = 2 := by omega
    have := pow_orderOf_eq_one u.1
    rwa [hord] at this
  · intro b hb hb1
    by_contra hba
    have hsub : ({⟨1, H.one_mem⟩, u, ⟨b, hb⟩} : Finset H).card ≤ Fintype.card H := by
      calc _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
        _ = Fintype.card H := Finset.card_univ
    have h3 : ({⟨1, H.one_mem⟩, u, ⟨b, hb⟩} : Finset H).card = 3 := by
      apply Finset.card_eq_three.mpr
      refine ⟨⟨1, H.one_mem⟩, u, ⟨b, hb⟩, ?_, ?_, ?_, rfl⟩
      · intro hh; exact hu hh.symm
      · intro hh; exact hb1 (congrArg Subtype.val hh).symm
      · intro hh; exact hba (congrArg Subtype.val hh).symm
    omega

theorem Conjectures.PaperProblems.MarkelDistinctSubgroupOrderTwoCountOddGeThree : ∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → Odd (Nat.card {H : Subgroup G // Nat.card H = 2}) ∧ 3 ≤ Nat.card {H : Subgroup G // Nat.card H = 2} := by
  intro G _ _ _ h
  classical
  have key : ∀ H : Subgroup G, Nat.card H = 2 →
      ∃ a : G, a ∈ H ∧ a ≠ 1 ∧ a ^ 2 = 1 ∧ ∀ b : G, b ∈ H → b ≠ 1 → b = a :=
    fun H hH => exists_involution_of_card_two_b35 hH
  choose! a ha_mem ha_ne ha_sq ha_uniq using key
  have hord : ∀ x : G, x ≠ 1 → x ^ 2 = 1 → orderOf x = 2 := by
    intro x hx hx2
    have hdvd : orderOf x ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr hx2
    have hle : orderOf x ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hpos : 0 < orderOf x := orderOf_pos x
    have hne1 : orderOf x ≠ 1 := by
      intro h1; exact hx (orderOf_eq_one_iff.mp h1)
    omega
  let e : {H : Subgroup G // Nat.card H = 2} ≃ {x : G // x ≠ 1 ∧ x ^ 2 = 1} :=
    { toFun := fun H => ⟨a H.1, ha_ne H.1 H.2, ha_sq H.1 H.2⟩
      invFun := fun x => ⟨Subgroup.zpowers x.1, by
        rw [Nat.card_zpowers]; exact hord x.1 x.2.1 x.2.2⟩
      left_inv := by
        intro H
        apply Subtype.ext
        apply le_antisymm
        · rw [Subgroup.zpowers_le]
          exact ha_mem H.1 H.2
        · intro b hb
          by_cases hb1 : b = 1
          · rw [hb1]; exact Subgroup.one_mem _
          · have hba : b = a H.1 := ha_uniq H.1 H.2 b hb hb1
            rw [hba]; exact Subgroup.mem_zpowers _
      right_inv := by
        intro x
        apply Subtype.ext
        have huniq := ha_uniq (Subgroup.zpowers x.1) (by
          rw [Nat.card_zpowers]; exact hord x.1 x.2.1 x.2.2)
        exact (huniq x.1 (Subgroup.mem_zpowers x.1) x.2.1).symm }
  have hcard : Nat.card {H : Subgroup G // Nat.card H = 2}
      = Nat.card {x : G // x ≠ 1 ∧ x ^ 2 = 1} := Nat.card_congr e
  rw [hcard]
  exact involution_count_b35 G h
