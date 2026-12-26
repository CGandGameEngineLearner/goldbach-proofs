import Mathlib

theorem Conjectures.PaperProblems.MarkelDistinctOrderPCountDvd : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∃ (p : ℕ) (w : G), p.Prime ∧ Odd p ∧ orderOf w = p ∧ w ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ∧ (p - 1) ∣ (Finset.univ.filter (fun x : G => orderOf x = p)).card ∧ p - 1 ≤ (Finset.univ.filter (fun x : G => orderOf x = p)).card) := by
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
  obtain ⟨p, w, hp, hpodd, hwmem, hword⟩ := hder
  set s := Finset.univ.filter (fun x : G => orderOf x = p) with hs
  have horder : ∀ x ∈ s, orderOf x = p := by
    intro x hx
    rw [hs, Finset.mem_filter] at hx
    exact hx.2
  have hfiber : ∀ H ∈ s.image (fun x => Subgroup.zpowers x),
      (s.filter (fun x => Subgroup.zpowers x = H)).card = p - 1 := by
    intro H hH
    rw [Finset.mem_image] at hH
    obtain ⟨x, hxs, rfl⟩ := hH
    have hxord : orderOf x = p := horder x hxs
    have hxpow : x ^ p = 1 := by
      rw [← hxord]
      exact pow_orderOf_eq_one x
    have hfilter : s.filter (fun y => Subgroup.zpowers y =
        Subgroup.zpowers x) =
        ((Subgroup.zpowers x : Subgroup G) : Set G).toFinset.erase 1 := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase, Set.mem_toFinset]
      constructor
      · rintro ⟨hys, hyz⟩
        have hyord : orderOf y = p := horder y hys
        have hy1 : y ≠ 1 := by
          intro h
          rw [h] at hyord
          simp at hyord
          have hp2 := hp.two_le
          omega
        have hymem : y ∈ Subgroup.zpowers x := by
          have h := Subgroup.mem_zpowers y
          rwa [hyz] at h
        exact ⟨hy1, hymem⟩
      · rintro ⟨hy1, hymem⟩
        have hrange := mem_zpowers_iff_mem_range_orderOf.mp hymem
        simp only [Finset.mem_image, Finset.mem_range] at hrange
        obtain ⟨k, hklt, hky⟩ := hrange
        rw [hxord] at hklt
        have hk0 : k ≠ 0 := by
          intro h
          apply hy1
          rw [← hky, h]
          simp
        have hkcop : Nat.Coprime k p := by
          rw [Nat.coprime_comm]
          refine hp.coprime_iff_not_dvd.mpr ?_
          intro hdvd
          have hle : p ≤ k := Nat.le_of_dvd (by omega) hdvd
          omega
        have hyord : orderOf y = p := by
          have hypow : y ^ p = 1 := by
            rw [← hky, ← pow_mul, mul_comm k p, pow_mul, hxpow, one_pow]
          have hdvd : orderOf y ∣ p := orderOf_dvd_of_pow_eq_one hypow
          rcases (Nat.dvd_prime hp).mp hdvd with h | h
          · exact absurd (orderOf_eq_one_iff.mp h) hy1
          · exact h
        have hzpow : Subgroup.zpowers y = Subgroup.zpowers x := by
          apply le_antisymm
          · rw [Subgroup.zpowers_le]
            exact hymem
          · rw [Subgroup.zpowers_le]
            obtain ⟨l, hl⟩ := exists_pow_eq_self_of_coprime
              (show Nat.Coprime k (orderOf x) by rw [hxord]; exact hkcop)
            have hmem2 : (x ^ k) ^ l ∈ Subgroup.zpowers y := by
              rw [hky]
              exact pow_mem (Subgroup.mem_zpowers y) l
            rwa [hl] at hmem2
        have hys : y ∈ s := by
          rw [hs, Finset.mem_filter]
          exact ⟨Finset.mem_univ y, hyord⟩
        exact ⟨hys, hzpow⟩
    rw [hfilter, Finset.card_erase_of_mem]
    · have hcard : ((Subgroup.zpowers x : Subgroup G) : Set G).toFinset.card = p := by
        have e : ↥((Subgroup.zpowers x : Subgroup G) : Set G) ≃
            ↥(Subgroup.zpowers x) :=
          { toFun := fun y => ⟨y.1, y.2⟩
            invFun := fun y => ⟨y.1, y.2⟩
            left_inv := fun y => rfl
            right_inv := fun y => rfl }
        rw [Set.toFinset_card, ← Nat.card_eq_fintype_card,
          Nat.card_congr e, Nat.card_zpowers, hxord]
      rw [hcard]
    · rw [Set.mem_toFinset]
      exact Subgroup.one_mem _
  have hsum : s.card = (s.image (fun x => Subgroup.zpowers x)).card * (p - 1) := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun x : G => Subgroup.zpowers x)
      (t := s.image (fun x => Subgroup.zpowers x))
      (fun x hx => Finset.mem_image_of_mem _ hx)
    rw [hfib]
    have hconst : (∑ H ∈ s.image (fun x => Subgroup.zpowers x),
        (s.filter (fun x => Subgroup.zpowers x = H)).card) =
        ∑ _H ∈ s.image (fun x => Subgroup.zpowers x), (p - 1) :=
      Finset.sum_congr rfl hfiber
    rw [hconst]
    simp [Finset.sum_const, mul_comm]
  have hdvd : (p - 1) ∣ s.card := by
    rw [hsum]
    exact ⟨_, mul_comm _ _⟩
  have hge : p - 1 ≤ s.card := by
    rw [hsum]
    have hwins : w ∈ s := by
      rw [hs, Finset.mem_filter]
      exact ⟨Finset.mem_univ w, hword⟩
    have hpos : 0 < (s.image (fun x => Subgroup.zpowers x)).card :=
      Finset.card_pos.mpr ⟨Subgroup.zpowers w,
        Finset.mem_image_of_mem _ hwins⟩
    calc p - 1 = 1 * (p - 1) := (one_mul _).symm
      _ ≤ (s.image (fun x => Subgroup.zpowers x)).card * (p - 1) :=
        Nat.mul_le_mul_right _ hpos
  exact ⟨p, w, hp, hpodd, hword, hwmem, hdvd, hge⟩
