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

theorem Conjectures.PaperProblems.MarkelDistinctExistsOddNonidentityClass : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∃ c : ConjClasses G, c ≠ ConjClasses.mk (1 : G) ∧ Odd (Nat.card c.carrier)) := by
  rintro G _ _ _ ⟨x,hx⟩
  obtain ⟨c,hc,h⟩ := nonidentity_class_avoiding x hx 2 (by decide)
  exact ⟨c,hc, Nat.not_even_iff_odd.mp (fun he => h (even_iff_two_dvd.mp he))⟩
