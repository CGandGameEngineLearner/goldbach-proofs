import Mathlib

open ConjClasses

/-- The nonidentity class sizes of any nontrivial finite group have gcd one. -/
private lemma nonidentity_class_avoiding {G : Type*} [Group G] [Fintype G]
    (x : G) (hx : x ≠ 1) (d : ℕ) (hd : d ≠ 1) :
    ∃ c : ConjClasses G, c ≠ ConjClasses.mk (1 : G) ∧ ¬ d ∣ Nat.card c.carrier := by
  classical
  by_contra! hn
  have hx' : ConjClasses.mk x ≠ ConjClasses.mk (1:G) := by
    simpa [mk_eq_mk_iff_isConj] using hx
  have dg : d ∣ Nat.card G := by
    have e := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct G) x
    rw [ConjAct.card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, ConjAct.orbit_eq_carrier_conjClasses] at e
    exact (hn _ hx').trans ⟨_,e.symm⟩
  have eq := Group.sum_card_conj_classes_eq_card G
  let c := ConjClasses.mk (1:G)
  rw [finsum_eq_sum_of_fintype, ← Finset.add_sum_erase _ _ (Finset.mem_univ c)] at eq
  have hc : c.carrier = {1} := by
    ext z
    simp [c, mem_carrier_iff_mk_eq, mk_eq_mk_iff_isConj]
  rw [hc,Set.ncard_singleton] at eq
  rw [← eq] at dg
  have ds : d ∣ ∑ b ∈ Finset.univ.erase c, b.carrier.ncard := by
    apply Finset.dvd_sum
    intro b hb
    simpa only [Nat.card_coe_set_eq] using hn b (Finset.ne_of_mem_erase hb)
  exact hd (Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_left ds).mpr dg))

private lemma hasOddPrime : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ Nat.card G) := by
  classical
  rintro G _ _ hd ⟨x,hx⟩
  obtain ⟨c,hc,h⟩ := nonidentity_class_avoiding x hx 2 (by decide)
  have ho : (ConjClasses.mk (1:G)).carrier = {1} := by
    ext z
    simp [mem_carrier_iff_mk_eq, mk_eq_mk_iff_isConj]
  have hn : Nat.card c.carrier ≠ 1 := by
    intro he
    apply hc
    apply hd
    rw [he,ho,Nat.card_coe_set_eq,Set.ncard_singleton]
  obtain ⟨p,hp,hpc⟩ := Nat.exists_prime_and_dvd hn
  refine ⟨p,hp,hp.odd_of_ne_two (fun e => h (e ▸ hpc)),hpc.trans ?_⟩
  obtain ⟨y,rfl⟩ := c.exists_rep
  have e := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct G) y
  rw [ConjAct.card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card, ConjAct.orbit_eq_carrier_conjClasses] at e
  exact ⟨_,e.symm⟩

open ConjClasses

private lemma centralTrivial {G : Type} [Group G] [Fintype G]
    (hd : ∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d)
    (x : G) (hx : x ∈ Subgroup.center G) : x = 1 := by
  have hs (z : G) (hz : z ∈ Subgroup.center G) : (ConjClasses.mk z).carrier = {z} := by
    ext y
    rw [mem_carrier_iff_mk_eq,mk_eq_mk_iff_isConj,Set.mem_singleton_iff]
    constructor
    · intro h
      obtain ⟨g,eg⟩ := isConj_iff.mp h.symm
      rw [← eg, Subgroup.mem_center_iff.mp hz g, mul_inv_cancel_right]
    · rintro rfl
      exact IsConj.refl _
  have e := hd (ConjClasses.mk x) (ConjClasses.mk (1:G)) (by
    rw [hs x hx, hs 1 (Subgroup.one_mem _), Nat.card_coe_set_eq, Nat.card_coe_set_eq,
      Set.ncard_singleton, Set.ncard_singleton])
  simpa [mk_eq_mk_iff_isConj] using e

theorem Conjectures.PaperProblems.MarkelDistinctSylowOddProperNontrivial : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∃ (p : ℕ) (P : Sylow p G), p.Prime ∧ Odd p ∧ (P : Subgroup G) ≠ ⊥ ∧ (P : Subgroup G) ≠ ⊤) := by
  intro G _ _ hd hx
  obtain ⟨p,hp,odd,dv⟩ := hasOddPrime G hd hx
  let : Fact p.Prime := ⟨hp⟩
  let P : Sylow p G := Classical.arbitrary _
  refine ⟨p,P,hp,odd,?_,?_⟩
  · intro h
    apply P.not_dvd_index
    rw [h, Subgroup.index_bot]
    exact dv
  · intro h
    obtain ⟨y,hy⟩ := hx
    let : Nontrivial G := ⟨y,1,hy⟩
    have hg : IsPGroup p G := P.isPGroup.of_surjective (P : Subgroup G).subtype
      (fun z => ⟨⟨z,h.symm ▸ Subgroup.mem_top z⟩,rfl⟩)
    exact hg.bot_lt_center.not_ge (fun z hz => Subgroup.mem_bot.mpr (centralTrivial hd z hz))
