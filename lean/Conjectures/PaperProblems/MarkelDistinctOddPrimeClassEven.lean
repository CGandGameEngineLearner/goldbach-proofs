import Mathlib

open ConjClasses Finset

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

private lemma avoidingPrime (q : ℕ) (hq : q ≠ 1) : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∃ p : ℕ, p.Prime ∧ p ≠ q ∧ p ∣ Nat.card G) := by
  classical
  rintro G _ _ hd ⟨x,hx⟩
  obtain ⟨c,hc,h⟩ := nonidentity_class_avoiding x hx q hq
  have ho : (ConjClasses.mk (1:G)).carrier = {1} := by
    ext z
    simp [mem_carrier_iff_mk_eq, mk_eq_mk_iff_isConj]
  have hn : Nat.card c.carrier ≠ 1 := by
    intro he
    apply hc
    apply hd
    rw [he,ho,Nat.card_coe_set_eq,Set.ncard_singleton]
  obtain ⟨p,hp,hpc⟩ := Nat.exists_prime_and_dvd hn
  refine ⟨p,hp,fun e => h (e ▸ hpc),?_⟩
  apply hpc.trans
  obtain ⟨y,rfl⟩ := c.exists_rep
  have e := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct G) y
  rw [ConjAct.card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card, ConjAct.orbit_eq_carrier_conjClasses] at e
  exact ⟨_,e.symm⟩


theorem Conjectures.PaperProblems.MarkelDistinctOddPrimeClassEven : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∃ (p : ℕ) (z : G), p.Prime ∧ Odd p ∧ orderOf z = p ∧ Even (Nat.card (ConjClasses.mk z).carrier)) := by
  classical
  intro G _ _ hd hh
  obtain ⟨p,hp,hne,dv⟩ := avoidingPrime 2 (by decide) G hd hh
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx'⟩ := exists_prime_orderOf_dvd_card' p dv
  refine ⟨p,x,hp,hp.odd_of_ne_two hne,hx',?_⟩
  have hx : x⁻¹ ≠ x := by
    intro h
    have d : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [sq]; simpa only [h] using inv_mul_cancel x)
    rw [hx'] at d
    exact hne ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp d)
  have inverse (a b : G) (he : IsConj a b) : IsConj a⁻¹ b⁻¹ := by
    obtain ⟨g,rfl⟩ := isConj_iff.mp he
    exact isConj_iff.mpr ⟨g,by group⟩
  have eq : ConjClasses.mk x = ConjClasses.mk x⁻¹ := by
    apply hd
    simp only [Nat.card_coe_set_eq]
    apply Set.ncard_congr (fun z _ => z⁻¹)
    · intro z hz
      simp only [mem_carrier_iff_mk_eq,mk_eq_mk_iff_isConj] at *
      exact inverse _ _ hz
    · intro a b _ _ e
      exact inv_injective e
    · intro z hz
      refine ⟨z⁻¹,?_,inv_inv _⟩
      simp only [mem_carrier_iff_mk_eq,mk_eq_mk_iff_isConj] at hz ⊢
      simpa using inverse _ _ hz
  let S := (ConjClasses.mk x).carrier.toFinset
  have count : ∑ _i ∈ S, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun g _ => g⁻¹) ?_ ?_ ?_ ?_
    · intros; decide
    · intro y hy _ e
      have cy := (Set.mem_toFinset.mp hy)
      rw [mem_carrier_iff_mk_eq,mk_eq_mk_iff_isConj] at cy
      obtain ⟨a,rfl⟩ := isConj_iff.mp cy
      apply hx
      rw [mul_inv_rev,mul_inv_rev,inv_inv,e,mul_assoc]
    · intro y hy
      apply Set.mem_toFinset.mpr
      rw [mem_carrier_iff_mk_eq,eq,mk_eq_mk_iff_isConj]
      apply inverse
      simpa only [S,Set.mem_toFinset,mem_carrier_iff_mk_eq,mk_eq_mk_iff_isConj] using hy
    · exact fun _ _ => inv_inv _
  rw [even_iff_two_dvd,← ZMod.natCast_eq_zero_iff]
  simpa [S] using count
