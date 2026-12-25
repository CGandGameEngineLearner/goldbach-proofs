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

theorem Conjectures.PaperProblems.MarkelDistinctExistsSubgroupOrderOddPrime : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∃ (H : Subgroup G) (p : ℕ), p.Prime ∧ Odd p ∧ Nat.card H = p) := by
  intro G _ _ hd hx
  obtain ⟨p,hp,odd,dvd⟩ := hasOddPrime G hd hx
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' p dvd
  exact ⟨Subgroup.zpowers z,p,hp,odd,(Nat.card_zpowers z).trans hz⟩
