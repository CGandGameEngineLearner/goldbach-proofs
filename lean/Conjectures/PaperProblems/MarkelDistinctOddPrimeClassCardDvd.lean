import Mathlib

-- Adapted from the accepted MarkelDistinctDerivedOddPrimeElement proof.
private theorem mpDerivedOdd : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∃ (p : ℕ) (z : G), p.Prime ∧ Odd p ∧ z ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ∧ orderOf z = p) := by
  intro G _ _ hdist ⟨z0, hz0⟩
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

-- Adapted from the accepted MarkelDistinctCoprimePowerConjugate proof.
private theorem mpPowerConj : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → ∀ (z : G) (k : ℕ), Nat.Coprime k (orderOf z) → IsConj z (z ^ k)) := by
  intro G _ _ hdist z k hk
  classical
  obtain ⟨l, hl⟩ := exists_pow_eq_self_of_coprime hk
  have hpow : ∀ (c x : G) (n : ℕ), c * x ^ n * c⁻¹ = (c * x * c⁻¹) ^ n := by
    intro c x n
    induction n with
    | zero => simp
    | succ n ih =>
      calc c * x ^ (n + 1) * c⁻¹ = (c * x ^ n * c⁻¹) * (c * x * c⁻¹) := by
            rw [pow_succ]; group
        _ = (c * x * c⁻¹) ^ (n + 1) := by rw [ih, pow_succ]
  have hmem : ∀ {x y : G}, x ∈ (ConjClasses.mk y).carrier ↔
      ∃ c : G, c * x * c⁻¹ = y := by
    intro x y
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
    exact isConj_iff
  -- power map from the class of z to the class of z ^ k is surjective
  have hsurj1 : Function.Surjective
      (fun x : (ConjClasses.mk z).carrier =>
        (⟨x.1 ^ k, by
          obtain ⟨c, hc⟩ := hmem.mp x.2
          exact hmem.mpr ⟨c, by rw [hpow, hc]⟩⟩ :
          (ConjClasses.mk (z ^ k)).carrier)) := by
    intro ⟨y, hy⟩
    obtain ⟨c, hc⟩ := hmem.mp hy
    refine ⟨⟨c⁻¹ * z * c, hmem.mpr ⟨c, by group⟩⟩, ?_⟩
    apply Subtype.ext
    show (c⁻¹ * z * c) ^ k = y
    have h := hpow c⁻¹ z k
    simp only [inv_inv] at h
    rw [← h, ← hc]
    group
  -- l-th power map back is surjective since (z ^ k) ^ l = z
  have hsurj2 : Function.Surjective
      (fun y : (ConjClasses.mk (z ^ k)).carrier =>
        (⟨y.1 ^ l, by
          obtain ⟨c, hc⟩ := hmem.mp y.2
          exact hmem.mpr ⟨c, by rw [hpow, hc, hl]⟩⟩ :
          (ConjClasses.mk z).carrier)) := by
    intro ⟨x, hx⟩
    obtain ⟨c, hc⟩ := hmem.mp hx
    refine ⟨⟨c⁻¹ * (z ^ k) * c, hmem.mpr ⟨c, by group⟩⟩, ?_⟩
    apply Subtype.ext
    show (c⁻¹ * (z ^ k) * c) ^ l = x
    have h := hpow c⁻¹ (z ^ k) l
    simp only [inv_inv] at h
    rw [← h, hl, ← hc]
    group
  have hsize : Nat.card (ConjClasses.mk z).carrier =
      Nat.card (ConjClasses.mk (z ^ k)).carrier :=
    le_antisymm (Nat.card_le_card_of_surjective _ hsurj2)
      (Nat.card_le_card_of_surjective _ hsurj1)
  exact ConjClasses.mk_eq_mk_iff_isConj.mp (hdist _ _ hsize)

private theorem powerOrbitDvd {G : Type} [Group G] [Fintype G] {p : ℕ}
    (hp : Nat.Prime p) (S : Finset G) (ho : ∀ x ∈ S, orderOf x = p)
    (hc : ∀ x ∈ S, ∀ i : ℕ, Nat.Coprime i p → x ^ i ∈ S) :
    p - 1 ∣ S.card := by
  classical
  have hfiber : S.card = ∑ H ∈ S.image (fun x => Subgroup.zpowers x),
      (S.filter (fun x => Subgroup.zpowers x = H)).card :=
    Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_image_of_mem _ hx)
  rw [hfiber]
  apply Finset.dvd_sum
  intro H hH
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hH
  have hor := ho x hx
  have hp2 := hp.two_le
  have heq : (Finset.Icc 1 (p - 1)).card =
      (S.filter (fun y => Subgroup.zpowers y = Subgroup.zpowers x)).card := by
    apply Finset.card_bij (fun i _ => x ^ i)
    · intro i hi
      rw [Finset.mem_Icc] at hi
      have hi' : Nat.Coprime i p := by
        rw [Nat.coprime_comm]
        apply hp.coprime_iff_not_dvd.mpr
        intro hd
        have := Nat.le_of_dvd (show 0 < i by omega) hd
        omega
      refine Finset.mem_filter.mpr ⟨hc x hx i hi', ?_⟩
      obtain ⟨j,hj⟩ := exists_pow_eq_self_of_coprime
        (show Nat.Coprime i (orderOf x) by rw [hor]; exact hi')
      refine le_antisymm (Subgroup.zpowers_le.mpr
        ((Subgroup.zpowers x).pow_mem (Subgroup.mem_zpowers x) i)) ?_
      apply Subgroup.zpowers_le.mpr
      simpa only [hj] using ((Subgroup.zpowers (x ^ i)).pow_mem (Subgroup.mem_zpowers _) j)
    · intro i hi j hj hij
      rw [Finset.mem_Icc] at hi hj
      have he := pow_eq_pow_iff_modEq.mp hij
      rw [hor] at he
      exact he.eq_of_lt_of_lt (by omega) (by omega)
    · intro y hy
      obtain ⟨hy,hyx⟩ := Finset.mem_filter.mp hy
      have hym : y ∈ Subgroup.zpowers x := by rw [← hyx]; exact Subgroup.mem_zpowers _
      obtain ⟨i,hi,hi'⟩ := Finset.mem_image.mp
        ((isOfFinOrder_of_finite x).mem_zpowers_iff_mem_range_orderOf.mp hym)
      rw [Finset.mem_range,hor] at hi
      have hn : i ≠ 0 := by
        intro h
        have hy' := ho y hy
        rw [← hi', h, pow_zero, orderOf_one] at hy'
        omega
      exact ⟨i, Finset.mem_Icc.mpr (by omega), hi'⟩
  rw [← heq]
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using (dvd_refl (p-1))

private theorem classOrder {G : Type} [Group G] (w x : G)
    (h : x ∈ (ConjClasses.mk w).carrier) : orderOf x = orderOf w := by
  obtain ⟨d,hd⟩ := isConj_iff.mp
    (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp h))
  apply SemiconjBy.orderOf_eq d
  change d * x = w * d
  rw [← hd]
  group

private theorem classIndex {G : Type} [Group G] [Fintype G] (z : G) :
    Nat.card (ConjClasses.mk z).carrier = (Subgroup.centralizer ({z} : Set G)).index := by
  exact (Nat.card_coe_set_eq (conjugatesOf z)).trans (Subgroup.index_centralizer_eq_ncard z).symm

theorem Conjectures.PaperProblems.MarkelDistinctOddPrimeClassCardDvd : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∃ (p : ℕ) (w : G), p.Prime ∧ Odd p ∧ orderOf w = p ∧ w ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ∧ (p - 1) ∣ Nat.card (ConjClasses.mk w).carrier ∧ (p - 1) ∣ (Subgroup.centralizer ({w} : Set G)).index ∧ p - 1 ≤ Nat.card (ConjClasses.mk w).carrier) := by
  classical
  intro G _ _ hdist hn
  obtain ⟨p,w,hp,ho,hw,hwP⟩ := mpDerivedOdd G hdist hn
  let S := (ConjClasses.mk w).carrier.toFinset
  have hs (x : G) : x ∈ S ↔ ConjClasses.mk x = ConjClasses.mk w := by
    simp only [S, Set.mem_toFinset, ConjClasses.mem_carrier_iff_mk_eq]
  have horder : ∀ x ∈ S, orderOf x = p := by
    intro x hx
    exact (classOrder w x (Set.mem_toFinset.mp hx)).trans hwP
  have hd : p - 1 ∣ S.card := by
    apply powerOrbitDvd hp S horder
    intro x hx i hi
    have hc := mpPowerConj G hdist x i (by rw [horder x hx]; exact hi)
    exact (hs _).mpr ((ConjClasses.mk_eq_mk_iff_isConj.mpr hc.symm).trans ((hs x).mp hx))
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨w, (hs w).mpr rfl⟩
  have hsCard : S.card = Nat.card (ConjClasses.mk w).carrier := by
    unfold S
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
  rw [hsCard] at hd hpos
  refine ⟨p,w,hp,ho,hwP,hw,hd,?_,Nat.le_of_dvd hpos hd⟩
  rw [← classIndex w]
  exact hd
