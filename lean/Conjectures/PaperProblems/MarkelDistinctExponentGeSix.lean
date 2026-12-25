import Mathlib

-- Auxiliary arguments from verified MarkelDistinctTwoDvdExponent and
-- MarkelDistinctExistsElementOrderOddPrime (same repository, Apache-2.0).

private theorem markelTwoAux : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → 2 ∣ Monoid.exponent G) := by
  intro G _ _ hdistinct hnontrivial
  obtain ⟨z, hz⟩ := hnontrivial
  have inv_mem {x y : G} (h : x ∈ (ConjClasses.mk y).carrier) :
      x⁻¹ ∈ (ConjClasses.mk y⁻¹).carrier := by
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj,
      isConj_iff] at h ⊢
    obtain ⟨a, ha⟩ := h
    exact ⟨a, by rw [← conj_inv, ha]⟩
  let e : (ConjClasses.mk z).carrier ≃ (ConjClasses.mk z⁻¹).carrier :=
    { toFun := fun x => ⟨x.val⁻¹, inv_mem x.property⟩
      invFun := fun x => ⟨x.val⁻¹, by simpa only [inv_inv] using inv_mem x.property⟩
      left_inv := fun x => Subtype.ext (inv_inv x.val)
      right_inv := fun x => Subtype.ext (inv_inv x.val) }
  have hc := hdistinct (ConjClasses.mk z) (ConjClasses.mk z⁻¹) (Nat.card_congr e)
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at hc
  obtain ⟨g, hg⟩ := hc
  rw [mul_inv_eq_iff_eq_mul] at hg
  have hs : (z * g) ^ 2 = g ^ 2 := by
    rw [pow_two, ← mul_assoc, mul_assoc z g z, hg, ← mul_assoc z,
      mul_inv_cancel, one_mul, pow_two]
  by_contra hodd
  have hn : 2 * (Monoid.exponent G / 2 + 1) = Monoid.exponent G + 1 := by omega
  have recover (x : G) : (x ^ 2) ^ (Monoid.exponent G / 2 + 1) = x := by
    rw [← pow_mul, hn, pow_succ, Monoid.pow_exponent_eq_one, one_mul]
  have heq : z * g = 1 * g := by
    calc
      z * g = ((z * g) ^ 2) ^ (Monoid.exponent G / 2 + 1) := (recover _).symm
      _ = g := by rw [hs, recover]
      _ = 1 * g := (one_mul g).symm
  exact hz (mul_right_cancel heq)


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

private theorem markelOddAux : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∃ (z : G) (p : ℕ), p.Prime ∧ Odd p ∧ orderOf z = p) := by
  intro G _ _ hd hx
  obtain ⟨p,hp,odd,dvd⟩ := hasOddPrime G hd hx
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' p dvd
  exact ⟨z,p,hp,odd,hz⟩


theorem Conjectures.PaperProblems.MarkelDistinctExponentGeSix : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → 6 ≤ Monoid.exponent G) := by
  intro G _ _ hd hx
  have htwo := markelTwoAux G hd hx
  obtain ⟨z, p, hp, ho, hz⟩ := markelOddAux G hd hx
  have hpdiv : p ∣ Monoid.exponent G := by
    rw [← hz]
    exact Monoid.order_dvd_exponent z
  have hmul := (Nat.coprime_two_left.mpr ho).mul_dvd_of_dvd_of_dvd htwo hpdiv
  have hpos : 0 < Monoid.exponent G := Nat.pos_of_ne_zero (Monoid.exponent_ne_zero_of_finite (G := G))
  have hge : 2*p ≤ Monoid.exponent G := Nat.le_of_dvd hpos hmul
  have hp2 := hp.two_le
  obtain ⟨a, ha⟩ := ho
  omega
