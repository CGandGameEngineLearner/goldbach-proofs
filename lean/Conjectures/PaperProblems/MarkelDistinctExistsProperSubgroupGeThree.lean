import Mathlib

theorem Conjectures.PaperProblems.MarkelDistinctExistsProperSubgroupGeThree : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∃ H : Subgroup G, H ≠ ⊤ ∧ 3 ≤ Nat.card H) := by
  intro G _ _ hdist ⟨z0, hz0⟩
  have hodd : ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ Nat.card G := by
    classical
    have hcore : ∃ z : G, z ≠ z⁻¹ := by
      by_cases hex : ∃ z : G, z ≠ z⁻¹
      · exact hex
      exfalso
      push_neg at hex
      have hcomm : ∀ a b : G, a * b = b * a := by
        intro a b
        calc a * b = (a * b)⁻¹ := hex _
          _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
          _ = b * a := by rw [← hex a, ← hex b]
      have hone : Nat.card (ConjClasses.mk (1 : G)).carrier = 1 := by
        have key1 : (ConjClasses.mk (1 : G)).carrier = {1} := by
          ext h
          constructor
          · intro hh
            have hmk : ConjClasses.mk h = ConjClasses.mk (1 : G) :=
              ConjClasses.mem_carrier_iff_mk_eq.mp hh
            have hconj : IsConj h (1 : G) := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
            exact Set.mem_singleton_iff.mpr (isConj_one_left.mp hconj)
          · intro hh
            rw [Set.mem_singleton_iff] at hh
            subst hh
            exact ConjClasses.mem_carrier_mk
        rw [key1]
        simp
      have hsing : (ConjClasses.mk z0).carrier = {z0} := by
        ext x
        constructor
        · intro hx
          have hmk : ConjClasses.mk x = ConjClasses.mk z0 :=
            ConjClasses.mem_carrier_iff_mk_eq.mp hx
          have hconj : IsConj x z0 := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
          obtain ⟨c, hc⟩ := isConj_iff.mp hconj
          apply Set.mem_singleton_iff.mpr
          calc x = c * x * c⁻¹ := by rw [hcomm c x]; group
            _ = z0 := hc
        · intro hx
          rw [Set.mem_singleton_iff] at hx
          subst hx
          exact ConjClasses.mem_carrier_mk
      have hcard : Nat.card (ConjClasses.mk z0).carrier = 1 := by
        rw [hsing]
        simp
      have hmk : ConjClasses.mk z0 = ConjClasses.mk (1 : G) :=
        hdist _ _ (by rw [hcard, hone])
      exact hz0 (isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hmk))
    have heven : Even (Nat.card G) := by
      obtain ⟨z, hz⟩ := hcore
      have key : ∀ x y : G, x ∈ (ConjClasses.mk y).carrier →
          x⁻¹ ∈ (ConjClasses.mk y⁻¹).carrier := by
        intro x y hx
        rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] at hx ⊢
        obtain ⟨c, hc⟩ := isConj_iff.mp hx
        rw [isConj_iff]
        exact ⟨c, by rw [← hc]; group⟩
      have hsize : Nat.card (ConjClasses.mk z⁻¹).carrier =
          Nat.card (ConjClasses.mk z).carrier :=
        Nat.card_congr
          { toFun := fun x => ⟨x.1⁻¹, by
              have h := key x.1 z⁻¹ x.2
              simpa using h⟩
            invFun := fun x => ⟨x.1⁻¹, key x.1 z x.2⟩
            left_inv := fun x => by ext; simp
            right_inv := fun x => by ext; simp }
      have hmk : ConjClasses.mk z⁻¹ = ConjClasses.mk z := hdist _ _ hsize
      have hconj : IsConj z z⁻¹ := ConjClasses.mk_eq_mk_iff_isConj.mp hmk.symm
      obtain ⟨c, hc⟩ := isConj_iff.mp hconj
      have hc2 : c ^ 2 * z = z * c ^ 2 := by
        have h1 : c * z = z⁻¹ * c := by
          have h := congrArg (fun w => w * c) hc
          simpa [mul_assoc] using h
        have h2 : c * z⁻¹ = z * c := by
          have e : c * z⁻¹ * c⁻¹ = z := by
            have ee : c * z⁻¹ * c⁻¹ = (c * z * c⁻¹)⁻¹ := by group
            rw [ee, hc, inv_inv]
          have h := congrArg (fun w => w * c) e
          simpa [mul_assoc] using h
        calc c ^ 2 * z = c * (c * z) := by rw [sq, mul_assoc]
          _ = c * (z⁻¹ * c) := by rw [h1]
          _ = (c * z⁻¹) * c := by rw [mul_assoc]
          _ = (z * c) * c := by rw [h2]
          _ = z * c ^ 2 := by rw [sq, mul_assoc]
      by_cases hev : Even (orderOf c)
      · obtain ⟨k, hk⟩ := hev
        obtain ⟨m, hm⟩ := orderOf_dvd_natCard c
        exact ⟨k * m, by rw [hm, hk]; ring⟩
      · exfalso
        have hcop : Nat.Coprime 2 (orderOf c) :=
          (Nat.prime_two.coprime_iff_not_dvd).mpr
            (fun hdvd => hev (even_iff_two_dvd.mpr hdvd))
        obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hcop
        have hcomm : c * z = z * c := by
          have h := (show Commute (c ^ 2) z from hc2).pow_left m
          rw [hm] at h
          exact h
        have hzz : z⁻¹ = z := by
          calc z⁻¹ = c * z * c⁻¹ := hc.symm
            _ = z := by rw [hcomm]; group
        exact hz hzz.symm
    obtain ⟨c, hcne, hodd⟩ : ∃ c : ConjClasses G, c ≠ ConjClasses.mk (1 : G) ∧ Odd (Nat.card c.carrier) := by
      by_contra hcon
      push_neg at hcon
      have hone : Nat.card (ConjClasses.mk (1 : G)).carrier = 1 := by
        have key1 : (ConjClasses.mk (1 : G)).carrier = {1} := by
          ext h
          constructor
          · intro hh
            have hmk : ConjClasses.mk h = ConjClasses.mk (1 : G) :=
              ConjClasses.mem_carrier_iff_mk_eq.mp hh
            have hconj : IsConj h (1 : G) := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
            exact Set.mem_singleton_iff.mpr (isConj_one_left.mp hconj)
          · intro hh
            rw [Set.mem_singleton_iff] at hh
            subst hh
            exact ConjClasses.mem_carrier_mk
        rw [key1]
        simp
      have hsum := sum_conjClasses_card_eq_card G
      have hconv : ∀ c : ConjClasses G, c.carrier.toFinset.card = Nat.card c.carrier := by
        intro c
        rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
      have hsum2 : (∑ c : ConjClasses G, Nat.card c.carrier) = Fintype.card G := by
        rw [← hsum]
        exact Finset.sum_congr rfl (fun c _ => (hconv c).symm)
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun c : ConjClasses G => Nat.card c.carrier) (Finset.mem_univ (ConjClasses.mk (1 : G)))
      rw [hsum2] at hsplit
      have hevsum : Even (∑ c ∈ Finset.univ.erase (ConjClasses.mk (1 : G)),
          Nat.card c.carrier) := by
        apply Finset.even_sum
        intro c hc
        rw [Finset.mem_erase] at hc
        exact hcon c hc.1
      obtain ⟨k, hk⟩ := heven
      obtain ⟨m, hm⟩ := hevsum
      rw [hone, hm] at hsplit
      have hcard : Fintype.card G = Nat.card G := (Nat.card_eq_fintype_card).symm
      rw [hcard, hk] at hsplit
      omega

    have hone : Nat.card (ConjClasses.mk (1 : G)).carrier = 1 := by
      have key1 : (ConjClasses.mk (1 : G)).carrier = {1} := by
        ext h
        constructor
        · intro hh
          have hmk : ConjClasses.mk h = ConjClasses.mk (1 : G) :=
            ConjClasses.mem_carrier_iff_mk_eq.mp hh
          have hconj : IsConj h (1 : G) := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
          exact Set.mem_singleton_iff.mpr (isConj_one_left.mp hconj)
        · intro hh
          rw [Set.mem_singleton_iff] at hh
          subst hh
          exact ConjClasses.mem_carrier_mk
      rw [key1]
      simp
    have hcard_ne_one : Nat.card c.carrier ≠ 1 := by
      intro h
      apply hcne
      apply hdist
      rw [h, hone]
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hcard_ne_one
    refine ⟨p, hp, ?_, dvd_trans hpdvd ?_⟩
    · rcases hp.eq_two_or_odd with rfl | hoddp
      · exfalso
        obtain ⟨k, hk⟩ := hodd
        obtain ⟨m, hm⟩ := hpdvd
        omega
      · exact Nat.odd_iff.mpr hoddp
    · obtain ⟨x, rfl⟩ := ConjClasses.exists_rep c
      have h : Nat.card (MulAction.orbit (ConjAct G) x) *
          Nat.card (MulAction.stabilizer (ConjAct G) x) = Nat.card (ConjAct G) := by
        rw [← Nat.card_prod]
        exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (ConjAct G) x)
      rw [ConjAct.orbit_eq_carrier_conjClasses] at h
      refine ⟨Nat.card (MulAction.stabilizer (ConjAct G) x), ?_⟩
      rw [h]
      exact Nat.card_congr ConjAct.toConjAct.toEquiv
  have htwo : ∃ z : G, orderOf z = 2 ∧ z ≠ 1 ∧ z ^ 2 = 1 := by
    classical
    have hcore : ∃ z : G, z ≠ z⁻¹ := by
      by_cases hex : ∃ z : G, z ≠ z⁻¹
      · exact hex
      exfalso
      push_neg at hex
      have hcomm : ∀ a b : G, a * b = b * a := by
        intro a b
        calc a * b = (a * b)⁻¹ := hex _
          _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
          _ = b * a := by rw [← hex a, ← hex b]
      have hone : Nat.card (ConjClasses.mk (1 : G)).carrier = 1 := by
        have key1 : (ConjClasses.mk (1 : G)).carrier = {1} := by
          ext h
          constructor
          · intro hh
            have hmk : ConjClasses.mk h = ConjClasses.mk (1 : G) :=
              ConjClasses.mem_carrier_iff_mk_eq.mp hh
            have hconj : IsConj h (1 : G) := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
            exact Set.mem_singleton_iff.mpr (isConj_one_left.mp hconj)
          · intro hh
            rw [Set.mem_singleton_iff] at hh
            subst hh
            exact ConjClasses.mem_carrier_mk
        rw [key1]
        simp
      have hsing : (ConjClasses.mk z0).carrier = {z0} := by
        ext x
        constructor
        · intro hx
          have hmk : ConjClasses.mk x = ConjClasses.mk z0 :=
            ConjClasses.mem_carrier_iff_mk_eq.mp hx
          have hconj : IsConj x z0 := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
          obtain ⟨c, hc⟩ := isConj_iff.mp hconj
          apply Set.mem_singleton_iff.mpr
          calc x = c * x * c⁻¹ := by rw [hcomm c x]; group
            _ = z0 := hc
        · intro hx
          rw [Set.mem_singleton_iff] at hx
          subst hx
          exact ConjClasses.mem_carrier_mk
      have hcard : Nat.card (ConjClasses.mk z0).carrier = 1 := by
        rw [hsing]
        simp
      have hmk : ConjClasses.mk z0 = ConjClasses.mk (1 : G) :=
        hdist _ _ (by rw [hcard, hone])
      exact hz0 (isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hmk))
    have heven : Even (Nat.card G) := by
      obtain ⟨z, hz⟩ := hcore
      have key : ∀ x y : G, x ∈ (ConjClasses.mk y).carrier →
          x⁻¹ ∈ (ConjClasses.mk y⁻¹).carrier := by
        intro x y hx
        rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] at hx ⊢
        obtain ⟨c, hc⟩ := isConj_iff.mp hx
        rw [isConj_iff]
        exact ⟨c, by rw [← hc]; group⟩
      have hsize : Nat.card (ConjClasses.mk z⁻¹).carrier =
          Nat.card (ConjClasses.mk z).carrier :=
        Nat.card_congr
          { toFun := fun x => ⟨x.1⁻¹, by
              have h := key x.1 z⁻¹ x.2
              simpa using h⟩
            invFun := fun x => ⟨x.1⁻¹, key x.1 z x.2⟩
            left_inv := fun x => by ext; simp
            right_inv := fun x => by ext; simp }
      have hmk : ConjClasses.mk z⁻¹ = ConjClasses.mk z := hdist _ _ hsize
      have hconj : IsConj z z⁻¹ := ConjClasses.mk_eq_mk_iff_isConj.mp hmk.symm
      obtain ⟨c, hc⟩ := isConj_iff.mp hconj
      have hc2 : c ^ 2 * z = z * c ^ 2 := by
        have h1 : c * z = z⁻¹ * c := by
          have h := congrArg (fun w => w * c) hc
          simpa [mul_assoc] using h
        have h2 : c * z⁻¹ = z * c := by
          have e : c * z⁻¹ * c⁻¹ = z := by
            have ee : c * z⁻¹ * c⁻¹ = (c * z * c⁻¹)⁻¹ := by group
            rw [ee, hc, inv_inv]
          have h := congrArg (fun w => w * c) e
          simpa [mul_assoc] using h
        calc c ^ 2 * z = c * (c * z) := by rw [sq, mul_assoc]
          _ = c * (z⁻¹ * c) := by rw [h1]
          _ = (c * z⁻¹) * c := by rw [mul_assoc]
          _ = (z * c) * c := by rw [h2]
          _ = z * c ^ 2 := by rw [sq, mul_assoc]
      by_cases hev : Even (orderOf c)
      · obtain ⟨k, hk⟩ := hev
        obtain ⟨m, hm⟩ := orderOf_dvd_natCard c
        exact ⟨k * m, by rw [hm, hk]; ring⟩
      · exfalso
        have hcop : Nat.Coprime 2 (orderOf c) :=
          (Nat.prime_two.coprime_iff_not_dvd).mpr
            (fun hdvd => hev (even_iff_two_dvd.mpr hdvd))
        obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hcop
        have hcomm : c * z = z * c := by
          have h := (show Commute (c ^ 2) z from hc2).pow_left m
          rw [hm] at h
          exact h
        have hzz : z⁻¹ = z := by
          calc z⁻¹ = c * z * c⁻¹ := hc.symm
            _ = z := by rw [hcomm]; group
        exact hz hzz.symm
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨k, hk⟩ := heven
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' 2 ⟨k, by rw [hk]; ring⟩
    refine ⟨z, hz, ?_, ?_⟩
    · intro h1
      rw [h1] at hz
      simp at hz
    · have hp := pow_orderOf_eq_one z
      rw [hz] at hp
      exact hp
  obtain ⟨p, hp, hpodd, hpdvd⟩ := hodd
  obtain ⟨z, hzord, hz1, hz2⟩ := htwo
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' p hpdvd
  refine ⟨Subgroup.zpowers w, ?_, ?_⟩
  · intro htop
    have hzmem : z ∈ Subgroup.zpowers w := by
      rw [htop]
      exact Subgroup.mem_top z
    rw [Subgroup.mem_zpowers_iff] at hzmem
    obtain ⟨k, hk⟩ := hzmem
    have hwp : w ^ p = 1 := by
      have h := pow_orderOf_eq_one w
      rw [hw] at h
      exact h
    have hzp : z ^ p = 1 := by
      calc z ^ p = (w ^ k) ^ p := by rw [hk]
        _ = w ^ (k * (p : ℤ)) := by rw [← zpow_natCast, ← zpow_mul]
        _ = w ^ ((p : ℤ) * k) := by rw [mul_comm]
        _ = (w ^ (p : ℤ)) ^ k := by rw [zpow_mul]
        _ = 1 := by rw [zpow_natCast, hwp, one_zpow]
    obtain ⟨m, hm⟩ := hpodd
    have hzpeq : z ^ p = z := by
      rw [hm, pow_succ, pow_mul, hz2, one_pow, one_mul]
    rw [hzp] at hzpeq
    exact hz1 hzpeq.symm
  · rw [Nat.card_zpowers, hw]
    obtain ⟨m, hm⟩ := hpodd
    have h2 := hp.two_le
    omega
