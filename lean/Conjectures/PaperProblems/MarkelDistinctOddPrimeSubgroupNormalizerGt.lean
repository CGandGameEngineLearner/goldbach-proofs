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

theorem Conjectures.PaperProblems.MarkelDistinctOddPrimeSubgroupNormalizerGt : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∃ (p : ℕ) (H : Subgroup G) (g : G), p.Prime ∧ Odd p ∧ Nat.card H = p ∧ g ∉ H ∧ ∀ x ∈ H, g * x * g⁻¹ ∈ H) := by
  intro G _ _ h hx
  obtain ⟨p,hp,odd,dvd⟩ := hasOddPrime G h hx
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' p dvd
  have invm (x y : G) (hy : y ∈ (ConjClasses.mk x).carrier) : y⁻¹ ∈ (ConjClasses.mk x⁻¹).carrier := by
    rw [mem_carrier_iff_mk_eq,mk_eq_mk_iff_isConj,isConj_iff] at hy ⊢
    obtain ⟨c,hc⟩ := hy
    exact ⟨c,by rw [← conj_inv, hc]⟩
  let E : (ConjClasses.mk x⁻¹).carrier ≃ (ConjClasses.mk x).carrier :=
    ⟨fun y => ⟨(y:G)⁻¹,by simpa using invm _ _ y.2⟩,
     fun y => ⟨(y:G)⁻¹,invm _ _ y.2⟩,fun y => Subtype.ext (inv_inv _),
     fun y => Subtype.ext (inv_inv _)⟩
  obtain ⟨g,hg⟩ := isConj_iff.mp (mk_eq_mk_iff_isConj.mp (h _ _ (Nat.card_congr E.symm)))
  refine ⟨p,Subgroup.zpowers x,g,hp,odd,(Nat.card_zpowers x).trans hx,?_,?_⟩
  · intro mem
    obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp mem
    rw [((Commute.refl x).zpow_left k).eq,mul_assoc,mul_inv_cancel,mul_one] at hg
    have z : x ^ 2 = 1 := by rw [pow_two]; exact mul_eq_one_iff_eq_inv.mpr hg
    have w := orderOf_dvd_of_pow_eq_one z
    rw [hx] at w
    have := Nat.le_of_dvd (by decide : 0 < 2) w
    have := hp.two_le
    obtain ⟨m,hm⟩ := odd
    omega
  · intro y mem
    obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp mem
    rw [← conj_zpow,hg]
    exact Subgroup.zpow_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers _)) _
