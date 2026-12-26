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

private theorem exists_not_commute_b34 {G : Type} [Group G] [Fintype G]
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

private theorem isConj_inv_of_isConj_b34 {G : Type} [Group G] {a b : G}
    (hab : IsConj a b) : IsConj a⁻¹ b⁻¹ := by
  obtain ⟨c, hc⟩ := isConj_iff.mp hab
  refine isConj_iff.mpr ⟨c, ?_⟩
  have hcc : c * a⁻¹ * c⁻¹ = (c * a * c⁻¹)⁻¹ := by group
  rw [hcc, hc]

private theorem exists_inverting_b34 {G : Type} [Group G] [Fintype G]
    (h : ∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d)
    (x : G) : ∃ g : G, g * x * g⁻¹ = x⁻¹ := by
  have hcard : Nat.card (ConjClasses.mk x).carrier
      = Nat.card (ConjClasses.mk x⁻¹).carrier := by
    apply Nat.card_congr
    refine ⟨fun b => ⟨b.1⁻¹, ?_⟩, fun b => ⟨b.1⁻¹, ?_⟩, fun b => ?_, fun b => ?_⟩
    · have hb : ConjClasses.mk b.1 = ConjClasses.mk x :=
        ConjClasses.mem_carrier_iff_mk_eq.mp b.2
      have hconj : IsConj b.1⁻¹ x⁻¹ :=
        isConj_inv_of_isConj_b34 (ConjClasses.mk_eq_mk_iff_isConj.mp hb)
      exact ConjClasses.mem_carrier_iff_mk_eq.mpr
        (ConjClasses.mk_eq_mk_iff_isConj.mpr hconj)
    · have hb : ConjClasses.mk b.1 = ConjClasses.mk x⁻¹ :=
        ConjClasses.mem_carrier_iff_mk_eq.mp b.2
      have hconj : IsConj b.1⁻¹ x⁻¹⁻¹ :=
        isConj_inv_of_isConj_b34 (ConjClasses.mk_eq_mk_iff_isConj.mp hb)
      rw [inv_inv] at hconj
      exact ConjClasses.mem_carrier_iff_mk_eq.mpr
        (ConjClasses.mk_eq_mk_iff_isConj.mpr hconj)
    · ext; simp
    · ext; simp
  have hmk : ConjClasses.mk x = ConjClasses.mk x⁻¹ := h _ _ hcard
  have hconj : IsConj x x⁻¹ := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
  exact isConj_iff.mp hconj

private theorem even_card_filter_b34 {G : Type} [Group G] [Fintype G] [DecidableEq G]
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

private theorem exists_involution_of_even_order_b34 {G : Type} [Group G] [Fintype G]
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

private theorem conj_pow_inverting_b34 {G : Type} [Group G] {g z : G}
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

private theorem exists_involution_b34 {G : Type} [Group G] [Fintype G] [Nontrivial G]
    (h : ∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) :
    ∃ a : G, a ≠ 1 ∧ a ^ 2 = 1 := by
  obtain ⟨z, hz⟩ := exists_ne (1 : G)
  rcases Nat.even_or_odd (orderOf z) with heven | hodd
  · exact exists_involution_of_even_order_b34 hz heven
  · obtain ⟨g, hg⟩ := exists_inverting_b34 h z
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
    · exact exists_involution_of_even_order_b34 hg1 heven
    · exfalso
      have hform := conj_pow_inverting_b34 hg (orderOf g)
      rw [if_neg ((by intro hev; obtain ⟨s, hs⟩ := hev; obtain ⟨t, ht⟩ := hoddg; omega)), pow_orderOf_eq_one] at hform
      simp at hform
      exact hzne hform

theorem Conjectures.PaperProblems.MarkelDistinctNormalCardGeThree : ∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → 3 ≤ Nat.card N := by
  intro G _ _ h N hN hNbot
  classical
  obtain ⟨z, hzN, hz1⟩ : ∃ z : G, z ∈ N ∧ z ≠ 1 := by
    by_contra hcon
    push_neg at hcon
    apply hNbot
    ext x
    simp only [Subgroup.mem_bot]
    constructor
    · intro hx
      by_contra hx1
      exact hx1 (hcon x hx)
    · intro hx; rw [hx]; exact N.one_mem
  obtain ⟨g, hg⟩ := exists_not_commute_b34 h hz1
  have hcard3 : ∀ u v : G, u ∈ N → v ∈ N → u ≠ 1 → v ≠ 1 → u ≠ v →
      3 ≤ Nat.card N := by
    intro u v hu hv hu1 hv1 huv
    have hsub : ({(1 : N), ⟨u, hu⟩, ⟨v, hv⟩} : Finset N) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hcard : ({(1 : N), ⟨u, hu⟩, ⟨v, hv⟩} : Finset N).card = 3 := by
      have hnotmem : (1 : N) ∉ ({⟨u, hu⟩, ⟨v, hv⟩} : Finset N) := by
        intro hcontra
        rw [Finset.mem_insert, Finset.mem_singleton] at hcontra
        rcases hcontra with hcontra | hcontra
        · exact hu1 (by
            have hval := congrArg Subtype.val hcontra
            simpa using hval.symm)
        · exact hv1 (by
            have hval := congrArg Subtype.val hcontra
            simpa using hval.symm)
      have hne : (⟨u, hu⟩ : N) ≠ ⟨v, hv⟩ := by
        intro hcontra
        exact huv (congrArg Subtype.val hcontra)
      rw [Finset.card_insert_of_notMem hnotmem, Finset.card_pair hne]
    calc 3 = ({(1 : N), ⟨u, hu⟩, ⟨v, hv⟩} : Finset N).card := hcard.symm
      _ ≤ Finset.univ.card := Finset.card_le_card hsub
      _ = Nat.card N := by rw [Finset.card_univ, Nat.card_eq_fintype_card]
  by_cases hz2 : z ^ 2 = 1
  · set w : G := g * z * g⁻¹ with hwdef
    have hwN : w ∈ N := hN.conj_mem z hzN g
    have hw1 : w ≠ 1 := by
      intro hw
      apply hz1
      have h1 : z = g⁻¹ * w * g := by rw [hwdef]; group
      rw [h1, hw]; group
    have hzw : z ≠ w := by
      intro hzw
      apply hg
      have h1 : g * z = w * g := by rw [hwdef]; group
      rw [← hzw] at h1
      exact h1
    exact hcard3 z w hzN hwN hz1 hw1 hzw
  · have hzinvN : z⁻¹ ∈ N := N.inv_mem hzN
    have hzinv1 : z⁻¹ ≠ 1 := by
      simp [hz1]
    have hzzinv : z ≠ z⁻¹ := by
      intro hzz
      apply hz2
      rw [pow_two]; exact inv_eq_iff_mul_eq_one.mp hzz.symm
    exact hcard3 z z⁻¹ hzN hzinvN hz1 hzinv1 hzzinv

