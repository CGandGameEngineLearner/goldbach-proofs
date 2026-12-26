import Mathlib

theorem Conjectures.PaperProblems.MarkelDistinctInvolutionProductOrder : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∃ (p : ℕ) (w t : G), p.Prime ∧ Odd p ∧ orderOf w = p ∧ w ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ∧ orderOf t = 2 ∧ t ∉ Subgroup.center G ∧ (orderOf (t * w) = 2 * p ∨ orderOf (t * w) = 2)) := by
  intro G _ _ hdist ⟨z0, hz0⟩
  have hinvol : ∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∃ (p : ℕ) (w t : G), p.Prime ∧ Odd p ∧ orderOf w = p ∧ w ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ∧ orderOf t = 2 ∧ (t * w * t⁻¹ = w ∨ t * w * t⁻¹ = w⁻¹) ∧ t ∉ Subgroup.center G := by
    intro G _ _ hdist ⟨z0, hz0⟩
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
    have hcenter : ∀ y : G, y ∈ Subgroup.center G → y = 1 := by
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
    obtain ⟨p, w, hp, hpodd, hwmem, hword⟩ := hder
    obtain ⟨c, hc, -⟩ := hinv w
    have hwne : w ≠ w⁻¹ := by
      intro h
      have hsq : w ^ 2 = 1 := by
        calc w ^ 2 = w * w := pow_two w
          _ = w * w⁻¹ := congrArg (fun y => w * y) h
          _ = 1 := mul_inv_cancel w
      have hdvd : orderOf w ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
      rw [hword] at hdvd
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      obtain ⟨k, hk⟩ := hpodd
      have h2 := hp.two_le
      omega
    have hpow : ∀ m : ℕ, c ^ m * w * (c ^ m)⁻¹ =
        if Even m then w else w⁻¹ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep : c ^ (m + 1) * w * (c ^ (m + 1))⁻¹ =
            c * (c ^ m * w * (c ^ m)⁻¹) * c⁻¹ := by
          rw [pow_succ']
          group
        rw [hstep, ih]
        by_cases hm : Even m
        · have hnot : ¬ Even (m + 1) := by
            rw [Nat.even_add_one]
            exact fun h => h hm
          rw [if_pos hm, if_neg hnot]
          exact hc
        · have hev : Even (m + 1) := by
            rw [Nat.even_add_one]
            exact hm
          rw [if_neg hm, if_pos hev]
          calc c * w⁻¹ * c⁻¹ = (c * w * c⁻¹)⁻¹ := by group
            _ = w := by rw [hc, inv_inv]
    have heven : Even (orderOf c) := by
      by_contra hcon
      have h := hpow (orderOf c)
      rw [if_neg hcon, pow_orderOf_eq_one] at h
      simp at h
      exact hwne h
    obtain ⟨k, hk⟩ := heven
    have hcpos : 0 < orderOf c := orderOf_pos c
    have hkpos : 0 < k := by omega
    set t := c ^ k with ht
    have htsq : t ^ 2 = 1 := by
      rw [ht, ← pow_mul]
      have h2k : k * 2 = orderOf c := by omega
      rw [h2k]
      exact pow_orderOf_eq_one c
    have ht1 : t ≠ 1 := by
      intro h
      have hdvd : orderOf c ∣ k := orderOf_dvd_of_pow_eq_one h
      have hle : orderOf c ≤ k := Nat.le_of_dvd hkpos hdvd
      omega
    have htord : orderOf t = 2 := by
      have hdvd : orderOf t ∣ 2 := orderOf_dvd_of_pow_eq_one htsq
      rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h | h
      · exact absurd (orderOf_eq_one_iff.mp h) ht1
      · exact h
    have hact : t * w * t⁻¹ = w ∨ t * w * t⁻¹ = w⁻¹ := by
      have h := hpow k
      rw [← ht] at h
      by_cases hke : Even k
      · left
        rwa [if_pos hke] at h
      · right
        rwa [if_neg hke] at h
    exact ⟨p, w, t, hp, hpodd, hword, hwmem, htord, hact,
      fun hmem => ht1 (hcenter t hmem)⟩
  obtain ⟨p, w, t, hp, hpodd, hword, hwmem, htord, hact, htcenter⟩ :=
    hinvol G hdist ⟨z0, hz0⟩
  have hpgt : 2 < p := by
    obtain ⟨k, hk⟩ := hpodd
    have h2 := hp.two_le
    omega
  have ht2 : t ^ 2 = 1 := by
    rw [← htord]
    exact pow_orderOf_eq_one t
  refine ⟨p, w, t, hp, hpodd, hword, hwmem, htord, htcenter, ?_⟩
  rcases hact with hcent | hinv
  · left
    have hcomm : t * w = w * t := by
      calc t * w = (t * w * t⁻¹) * t := by group
        _ = w * t := by rw [hcent]
    have hcop : Nat.Coprime (orderOf t) (orderOf w) := by
      rw [htord, hword, Nat.coprime_comm]
      refine hp.coprime_iff_not_dvd.mpr ?_
      intro hdvd
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      omega
    have h := Commute.orderOf_mul_eq_mul_orderOf_of_coprime
      (show Commute t w from hcomm) hcop
    rw [htord, hword] at h
    exact h
  · right
    have hsq : (t * w) ^ 2 = 1 := by
      calc (t * w) ^ 2 = (t * w) * (t * w) := pow_two _
        _ = (t * w * t⁻¹) * (t ^ 2 * w) := by group
        _ = w⁻¹ * (1 * w) := by rw [hinv, ht2]
        _ = 1 := by simp
    have hne : t * w ≠ 1 := by
      intro h1
      have htinv : t⁻¹ = t :=
        inv_eq_of_mul_eq_one_left (by rw [← pow_two]; exact ht2)
      have hweq : w = t := by
        calc w = t⁻¹ * (t * w) := by group
          _ = t := by rw [h1, htinv, mul_one]
      rw [hweq, htord] at hword
      omega
    have hdvd : orderOf (t * w) ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hne
    · exact h
