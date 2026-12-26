import Mathlib

open Finset

private theorem card_carrier_mk_eq_one_op36 {G : Type} [Group G] {z : G}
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

private theorem exists_not_commute_op36 {G : Type} [Group G] [Fintype G]
    (h : ∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d)
    {z : G} (hz : z ≠ 1) : ∃ g : G, g * z ≠ z * g := by
  by_contra hcon
  push_neg at hcon
  have h1 : Nat.card (ConjClasses.mk z).carrier = 1 :=
    card_carrier_mk_eq_one_op36 hcon
  have h2 : Nat.card (ConjClasses.mk (1 : G)).carrier = 1 :=
    card_carrier_mk_eq_one_op36 (fun g => by simp)
  have hmk : ConjClasses.mk z = ConjClasses.mk (1 : G) := h _ _ (by rw [h1, h2])
  have hconj : IsConj z (1 : G) := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
  obtain ⟨c, hc⟩ := isConj_iff.mp hconj
  apply hz
  have hzz : z = c⁻¹ * (1 : G) * c := by rw [← hc]; group
  rw [hzz]; group

private theorem even_card_filter_op36 {G : Type} [Group G] [Fintype G] [DecidableEq G]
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

private theorem exists_odd_order_op36 {G : Type} [Group G] [Fintype G] [Nontrivial G]
    (h : ∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) :
    ∃ z : G, z ≠ 1 ∧ Odd (orderOf z) := by
  by_contra hcon
  have hcon' : ∀ z : G, z ≠ 1 → ¬ Odd (orderOf z) :=
    fun z hz hodd => hcon ⟨z, hz, hodd⟩
  have hpgroup : IsPGroup 2 G := by
    intro x
    have hn : orderOf x ≠ 0 := (orderOf_pos x).ne'
    obtain ⟨k, m, hm_odd, hm⟩ := Nat.exists_eq_two_pow_mul_odd hn
    refine ⟨k, ?_⟩
    by_contra hx
    have hodd_y : Odd (orderOf (x ^ 2 ^ k)) := by
      have hdvd : orderOf (x ^ 2 ^ k) ∣ m := by
        rw [orderOf_dvd_iff_pow_eq_one, ← pow_mul, ← hm]
        exact pow_orderOf_eq_one x
      rcases Nat.even_or_odd (orderOf (x ^ 2 ^ k)) with hev | hod
      · exfalso
        have hnot : ¬ Even m := by
          intro hev2; obtain ⟨s, hs⟩ := hev2; obtain ⟨t, ht⟩ := hm_odd; omega
        have hevm : Even m := by
          obtain ⟨s, hs⟩ := hev
          obtain ⟨t, ht⟩ := hdvd
          exact ⟨s * t, by rw [ht, hs]; ring⟩
        exact hnot hevm
      · exact hod
    exact hx (by
      by_contra hy
      exact hcon' _ hy hodd_y)
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hcenter := hpgroup.center_nontrivial
  obtain ⟨⟨z, hzcenter⟩, hz1⟩ := exists_ne (1 : Subgroup.center G)
  have hz1' : z ≠ 1 := by
    intro hz
    apply hz1
    ext
    simp [hz]
  obtain ⟨g, hg⟩ := exists_not_commute_op36 h hz1'
  apply hg
  exact (Subgroup.mem_center_iff.mp hzcenter) g

theorem Conjectures.PaperProblems.MarkelDistinctOddPrimeDivisorCountEvenGeTwo : ∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → Even (Nat.card {x : G // ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ orderOf x}) ∧ 2 ≤ Nat.card {x : G // ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ orderOf x} := by
  intro G _ _ _ h
  classical
  obtain ⟨z, hz1, hzodd⟩ := exists_odd_order_op36 h
  have hordgt : orderOf z ≠ 1 := by
    intro h1
    exact hz1 (orderOf_eq_one_iff.mp h1)
  obtain ⟨p, hpprime, hpdvd⟩ := Nat.exists_prime_and_dvd hordgt
  have hpodd : Odd p := by
    rcases hpprime.eq_two_or_odd with rfl | hodd
    · obtain ⟨t, ht⟩ := hzodd
      obtain ⟨s, hs⟩ := hpdvd
      omega
    · exact Nat.odd_iff.mpr hodd
  have hzmem : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ∣ orderOf z :=
    ⟨p, hpprime, hpodd, hpdvd⟩
  have hzinvmem : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ∣ orderOf z⁻¹ := by
    rw [orderOf_inv]
    exact hzmem
  have hzzinv : z ≠ z⁻¹ := by
    intro hzz
    have hz2 : z ^ 2 = 1 := by
      rw [pow_two]; exact inv_eq_iff_mul_eq_one.mp hzz.symm
    have hdvd : orderOf z ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr hz2
    have hle : orderOf z ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hpos : 0 < orderOf z := orderOf_pos z
    obtain ⟨t, ht⟩ := hzodd
    omega
  have heven : Even (Finset.univ.filter
      (fun x : G => ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ∣ orderOf x)).card := by
    apply even_card_filter_op36
    · intro x hx
      obtain ⟨q, hq1, hq2, hq3⟩ := hx
      refine ⟨q, hq1, hq2, ?_⟩
      rw [orderOf_inv]
      exact hq3
    · intro x hx hxx
      obtain ⟨q, hqprime, hqodd, hqdvd⟩ := hx
      have hx2 : x ^ 2 = 1 := by
        rw [pow_two]; exact inv_eq_iff_mul_eq_one.mp hxx
      have hdvd2 : orderOf x ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr hx2
      have hq2 : q ∣ 2 := dvd_trans hqdvd hdvd2
      have hqle : q ≤ 2 := Nat.le_of_dvd (by norm_num) hq2
      have hqge : 2 ≤ q := hqprime.two_le
      obtain ⟨t, ht⟩ := hqodd
      omega
  have hge2 : 2 ≤ (Finset.univ.filter
      (fun x : G => ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ∣ orderOf x)).card := by
    have hsub : ({z, z⁻¹} : Finset G) ⊆ Finset.univ.filter
        (fun x : G => ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ∣ orderOf x) := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzmem⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzinvmem⟩
    have hcard : ({z, z⁻¹} : Finset G).card = 2 := Finset.card_pair hzzinv
    calc 2 = ({z, z⁻¹} : Finset G).card := hcard.symm
      _ ≤ _ := Finset.card_le_card hsub
  have hconv : Nat.card {x : G // ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ∣ orderOf x}
      = (Finset.univ.filter
        (fun x : G => ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ∣ orderOf x)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hconv]
  exact ⟨heven, hge2⟩
