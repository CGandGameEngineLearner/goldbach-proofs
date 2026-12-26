import Mathlib

theorem Conjectures.PaperProblems.MarkelDistinctDerivedCardOddPrimeIndex : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∃ (H : Subgroup G) (p : ℕ), H.Normal ∧ H ≠ ⊥ ∧ ¬ H ≤ Subgroup.center G ∧ p.Prime ∧ Odd p ∧ p ∣ Nat.card ↥H ∧ ∃ k : ℕ, H.index = 2 ^ k) := by
  intro G _ _ hdist ⟨z0, hz0⟩
  classical
  have hder : ∃ (p : ℕ) (z : G), p.Prime ∧ Odd p ∧ z ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ∧ orderOf z = p := by
    have hodd : ∃ (z : G) (p : ℕ), p.Prime ∧ Odd p ∧ orderOf z = p := by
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
      have hoddp : Odd p := by
        rcases hp.eq_two_or_odd with rfl | hoddp
        · exfalso
          obtain ⟨k, hk⟩ := hodd
          obtain ⟨m, hm⟩ := hpdvd
          omega
        · exact Nat.odd_iff.mpr hoddp
      have hpdvdG : p ∣ Nat.card G := by
        apply dvd_trans hpdvd
        obtain ⟨x, rfl⟩ := ConjClasses.exists_rep c
        have h : Nat.card (MulAction.orbit (ConjAct G) x) *
            Nat.card (MulAction.stabilizer (ConjAct G) x) = Nat.card (ConjAct G) := by
          rw [← Nat.card_prod]
          exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (ConjAct G) x)
        rw [ConjAct.orbit_eq_carrier_conjClasses] at h
        refine ⟨Nat.card (MulAction.stabilizer (ConjAct G) x), ?_⟩
        rw [h]
        exact Nat.card_congr ConjAct.toConjAct.toEquiv
      haveI : Fact p.Prime := ⟨hp⟩
      obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hpdvdG
      exact ⟨z, p, hp, hoddp, hz⟩
    have hinv : ∀ z : G, ∃ c : G, c * z * c⁻¹ = z⁻¹ ∧ c ^ 2 * z = z * c ^ 2 := by
      intro z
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
      refine ⟨c, hc, ?_⟩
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
    obtain ⟨w, p, hp, hpodd, hword⟩ := hodd
    obtain ⟨c, hc, -⟩ := hinv w
    have hxmem : c * w * c⁻¹ * w⁻¹ ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top c) (Subgroup.mem_top w)
    have hxeq : c * w * c⁻¹ * w⁻¹ = w⁻¹ * w⁻¹ := by rw [hc]
    have hwsq : w ^ 2 ≠ 1 := by
      intro h
      have hdvd : orderOf w ∣ 2 := orderOf_dvd_of_pow_eq_one h
      rw [hword] at hdvd
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      obtain ⟨k, hk⟩ := hpodd
      have h2 := hp.two_le
      omega
    have hx1 : c * w * c⁻¹ * w⁻¹ ≠ 1 := by
      intro h
      apply hwsq
      calc w ^ 2 = (w⁻¹ * w⁻¹)⁻¹ := by group
        _ = 1 := by rw [← hxeq, h, inv_one]
    have hxpow : (c * w * c⁻¹ * w⁻¹) ^ p = 1 := by
      rw [hxeq]
      calc (w⁻¹ * w⁻¹) ^ p = ((w ^ 2)⁻¹) ^ p := by congr 1; group
        _ = ((w ^ 2) ^ p)⁻¹ := by rw [inv_pow]
        _ = ((w ^ p) ^ 2)⁻¹ := by rw [← pow_mul, mul_comm 2 p, pow_mul]
        _ = 1 := by rw [← hword, pow_orderOf_eq_one]; norm_num
    have hdvd : orderOf (c * w * c⁻¹ * w⁻¹) ∣ p := orderOf_dvd_of_pow_eq_one hxpow
    have hord : orderOf (c * w * c⁻¹ * w⁻¹) = p := by
      rcases hp.eq_one_or_self_of_dvd _ hdvd with h | h
      · exfalso
        apply hx1
        have hpow := pow_orderOf_eq_one (c * w * c⁻¹ * w⁻¹)
        rw [h, pow_one] at hpow
        exact hpow
      · exact h
    exact ⟨p, c * w * c⁻¹ * w⁻¹, hp, hpodd, hxmem, hord⟩
  have hnotle : ¬ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ≤ Subgroup.center G := by
    intro hle
    have hcenter : ∀ z ∈ Subgroup.center G, z = 1 := by
      intro z hz
      rw [Subgroup.mem_center_iff] at hz
      have key : (ConjClasses.mk z).carrier = {z} := by
        ext h
        constructor
        · intro hh
          have hmk : ConjClasses.mk h = ConjClasses.mk z :=
            ConjClasses.mem_carrier_iff_mk_eq.mp hh
          have hconj : IsConj h z := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
          obtain ⟨c, hc⟩ := isConj_iff.mp hconj
          have h1 : c * h = z * c := by
            calc c * h = c * h * c⁻¹ * c := by simp [mul_assoc]
            _ = z * c := by rw [hc]
          have h2 : c * h = c * z := by rw [h1, ← hz c]
          exact Set.mem_singleton_iff.mpr (mul_left_cancel h2)
        · intro hh
          rw [Set.mem_singleton_iff] at hh
          subst hh
          exact ConjClasses.mem_carrier_mk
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
      have heq : ConjClasses.mk z = ConjClasses.mk (1 : G) := by
        apply hdist
        rw [key, key1]
        simp
      exact isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp heq)
    have hcommne : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ≠ ⊥ := by
      intro hbot
      have hcomm : ∀ a b : G, a * b = b * a := by
        intro a b
        have hmem := Subgroup.commutator_mem_commutator
          (Subgroup.mem_top a) (Subgroup.mem_top b)
        rw [hbot] at hmem
        have h1 : a * b * a⁻¹ * b⁻¹ = 1 := Subgroup.mem_bot.mp hmem
        calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
          _ = b * a := by rw [h1, one_mul]
      have hzcenter : ∀ g : G, g * z0 = z0 * g := fun g => hcomm g z0
      have key : (ConjClasses.mk z0).carrier = {z0} := by
        ext h
        constructor
        · intro hh
          have hmk : ConjClasses.mk h = ConjClasses.mk z0 :=
            ConjClasses.mem_carrier_iff_mk_eq.mp hh
          have hconj : IsConj h z0 := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
          obtain ⟨c, hc⟩ := isConj_iff.mp hconj
          have h1 : c * h = z0 * c := by
            calc c * h = c * h * c⁻¹ * c := by simp [mul_assoc]
            _ = z0 * c := by rw [hc]
          have h2 : c * h = c * z0 := by rw [h1, ← hzcenter c]
          exact Set.mem_singleton_iff.mpr (mul_left_cancel h2)
        · intro hh
          rw [Set.mem_singleton_iff] at hh
          subst hh
          exact ConjClasses.mem_carrier_mk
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
      have heq : ConjClasses.mk z0 = ConjClasses.mk (1 : G) := by
        apply hdist
        rw [key, key1]
        simp
      exact hz0 (isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp heq))
    apply hcommne
    refine le_antisymm ?_ bot_le
    intro x hx
    exact Subgroup.mem_bot.mpr (hcenter x (hle hx))
  have hindex : ∃ k : ℕ, (⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆).index = 2 ^ k := by
    have hsq : ∀ x : G, x ^ 2 ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ := by
      intro x
      have hinv : ∀ z : G, IsConj z z⁻¹ := by
        intro z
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
        exact ConjClasses.mk_eq_mk_iff_isConj.mp hmk.symm
      obtain ⟨c, hc⟩ := isConj_iff.mp (hinv x)
      have hmem : c * x * c⁻¹ * x⁻¹ ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top c) (Subgroup.mem_top x)
      have heq : c * x * c⁻¹ * x⁻¹ = (x ^ 2)⁻¹ := by rw [hc]; group
      have h2 := inv_mem hmem
      rwa [heq, inv_inv] at h2
    have hquot : ∀ q : G ⧸ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆, q ^ 2 = 1 := by
      intro q
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ q
      rw [← map_pow, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
      exact hsq x
    have hprime : ∀ p : ℕ, p.Prime → p ∣ Nat.card (G ⧸ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆) → p = 2 := by
      intro p hp hdvd
      haveI : Fact p.Prime := ⟨hp⟩
      obtain ⟨q, hq⟩ := exists_prime_orderOf_dvd_card' p hdvd
      have hdvd2 : p ∣ 2 := by
        rw [← hq]
        exact orderOf_dvd_of_pow_eq_one (hquot q)
      exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hdvd2
    set n := Nat.card (G ⧸ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆) with hn
    have hn0 : n ≠ 0 := Nat.card_pos.ne'
    have hsupp : n.factorization.support ⊆ {2} := by
      intro p hp
      rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
      have hp2 : p = 2 := hprime p hp.1 hp.2.1
      simp [hp2]
    refine ⟨n.factorization 2, ?_⟩
    rw [Subgroup.index_eq_card, ← hn]
    apply Nat.eq_of_factorization_eq hn0 (by positivity)
    intro p
    by_cases hp2 : p = 2
    · subst hp2
      simp [Nat.factorization_pow, Nat.prime_two.factorization]
    · have hnotmem : p ∉ n.factorization.support := by
        intro hmem
        have := hsupp hmem
        rw [Finset.mem_singleton] at this
        exact hp2 this
      have hnotmem' : n.factorization p = 0 := by
        exact Finsupp.notMem_support_iff.mp hnotmem
      simp [hnotmem', Nat.factorization_pow, Nat.prime_two.factorization,
        Finsupp.single_apply, hp2]

  obtain ⟨p, z, hp, hpodd, hzmem, hzord⟩ := hder
  obtain ⟨k, hk⟩ := hindex
  have hz1 : z ≠ 1 := by
    intro h
    rw [h] at hzord
    simp at hzord
    have h2 := hp.two_le
    omega
  have hzmem2 : z ∈ commutator G := by
    rw [commutator_def]
    exact hzmem
  have hpdvd : p ∣ Nat.card ↥(commutator G) := by
    have hdvd : orderOf (⟨z, hzmem2⟩ : ↥(commutator G)) ∣
        Fintype.card ↥(commutator G) :=
      orderOf_dvd_card
    have hord : orderOf (⟨z, hzmem2⟩ : ↥(commutator G)) = p := by
      rw [← hzord]
      exact (orderOf_injective (commutator G).subtype
        (fun a b hab => Subtype.ext hab) _).symm
    rwa [hord, ← Nat.card_eq_fintype_card] at hdvd
  refine ⟨commutator G, p, inferInstance, ?_, ?_, hp, hpodd, hpdvd, k, ?_⟩
  · intro hbot
    rw [hbot] at hzmem2
    exact hz1 (Subgroup.mem_bot.mp hzmem2)
  · rw [commutator_def]
    exact hnotle
  · rw [commutator_def]
    exact hk
