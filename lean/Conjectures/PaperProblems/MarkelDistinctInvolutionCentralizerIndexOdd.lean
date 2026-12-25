import Mathlib

theorem Conjectures.PaperProblems.MarkelDistinctInvolutionCentralizerIndexOdd : (∀ (G : Type) [Group G] [Fintype G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → (∃ z : G, z ≠ 1) → ∃ z : G, orderOf z = 2 ∧ Odd (Subgroup.centralizer ({z} : Set G)).index ∧ Even (Nat.card ↥(Subgroup.centralizer ({z} : Set G)))) := by
  intro G _ _ hdist ⟨z0, hz0⟩
  have hcent : ∀ z : G, Nat.card (ConjClasses.mk z).carrier =
      (Subgroup.centralizer ({z} : Set G)).index := by
    intro z
    have hprod : Nat.card (ConjClasses.mk z).carrier *
        Nat.card (MulAction.stabilizer (ConjAct G) z) = Nat.card G := by
      have h : Nat.card (MulAction.orbit (ConjAct G) z) *
          Nat.card (MulAction.stabilizer (ConjAct G) z) = Nat.card (ConjAct G) := by
        rw [← Nat.card_prod]
        exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (ConjAct G) z)
      rw [ConjAct.orbit_eq_carrier_conjClasses] at h
      rw [h]
      exact Nat.card_congr ConjAct.toConjAct.toEquiv
    have e : MulAction.stabilizer (ConjAct G) z ≃
        Subgroup.centralizer ({z} : Set G) :=
      { toFun := fun x => ⟨ConjAct.ofConjAct x.1, by
        rw [Subgroup.mem_centralizer_iff]
        intro h hh
        rw [Set.mem_singleton_iff] at hh
        subst h
        have hx : x.1 • z = z := x.2
        rw [ConjAct.smul_def] at hx
        have h2 := congrArg (fun w => w * ConjAct.ofConjAct x.1) hx
        simp only [mul_assoc, inv_mul_cancel, mul_one] at h2
        exact h2.symm⟩
        invFun := fun y => ⟨ConjAct.toConjAct y.1, by
        show ConjAct.toConjAct y.1 • z = z
        rw [ConjAct.toConjAct_smul]
        have hy : z * y.1 = y.1 * z :=
          (Subgroup.mem_centralizer_iff.mp y.2) z rfl
        rw [← hy]
        group⟩
        left_inv := fun x => by ext; rfl
        right_inv := fun y => by ext; rfl }
    have hcent : Nat.card (MulAction.stabilizer (ConjAct G) z) =
        Nat.card (Subgroup.centralizer ({z} : Set G)) := Nat.card_congr e
    have hindex : Nat.card (Subgroup.centralizer ({z} : Set G)) *
        (Subgroup.centralizer ({z} : Set G)).index = Nat.card G :=
      Subgroup.card_mul_index _
    haveI : Nonempty (Subgroup.centralizer ({z} : Set G)) :=
      ⟨⟨1, Subgroup.one_mem _⟩⟩
    apply mul_left_cancel₀ (Nat.card_pos.ne' :
      Nat.card (Subgroup.centralizer ({z} : Set G)) ≠ 0)
    calc Nat.card (Subgroup.centralizer ({z} : Set G)) *
          Nat.card (ConjClasses.mk z).carrier
        = Nat.card (ConjClasses.mk z).carrier *
          Nat.card (MulAction.stabilizer (ConjAct G) z) := by
          rw [hcent, mul_comm]
      _ = Nat.card G := hprod
      _ = Nat.card (Subgroup.centralizer ({z} : Set G)) *
          (Subgroup.centralizer ({z} : Set G)).index := hindex.symm
  have hevenG : Even (Nat.card G) := by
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
    exact heven
  have hinvol : ∃ z : G, orderOf z = 2 ∧
      Odd (Nat.card (ConjClasses.mk z).carrier) := by
    have heven : Even (Nat.card G) := by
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
      exact heven
    classical
    by_contra hcon
    push_neg at hcon
    set A : Finset G := Finset.univ.filter (fun x => orderOf x = 2) with hA
    have hAodd : Odd A.card := by
      have hBeven : Even (Finset.univ.filter (fun x : G => x ≠ x⁻¹)).card := by
        have hsum : (∑ _x ∈ Finset.univ.filter (fun x : G => x ≠ x⁻¹), (1 : ZMod 2)) = 0 := by
          apply Finset.sum_involution (fun x _ => x⁻¹)
          · intro x _
            decide
          · intro x hx _
            rw [Finset.mem_filter] at hx
            exact fun h => hx.2 h.symm
          · intro x _
            simp
          · intro x hx
            rw [Finset.mem_filter] at hx ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            intro h
            apply hx.2
            calc x = (x⁻¹)⁻¹ := (inv_inv x).symm
              _ = x⁻¹ := h.symm
        have hzmod : ((Finset.univ.filter (fun x : G => x ≠ x⁻¹)).card : ZMod 2) = 0 := by
          simpa using hsum
        exact ZMod.natCast_eq_zero_iff_even.mp hzmod
      have hsplit : (Finset.univ.filter (fun x : G => x = x⁻¹)).card +
          (Finset.univ.filter (fun x : G => ¬ x = x⁻¹)).card =
          (Finset.univ : Finset G).card :=
        Finset.card_filter_add_card_filter_not _
      have hFeq : Finset.univ.filter (fun x : G => x = x⁻¹) = insert 1 A := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hA]
        constructor
        · intro hx
          by_cases hx1 : x = 1
          · exact Or.inl hx1
          · right
            have hsq : x ^ 2 = 1 := by
              calc x ^ 2 = x * x := pow_two x
                _ = x * x⁻¹ := congrArg (fun y => x * y) hx
                _ = 1 := mul_inv_cancel x
            have hdvd : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
            have hle : orderOf x ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
            have hpos : 0 < orderOf x := (isOfFinOrder_of_finite x).orderOf_pos
            have hne1 : orderOf x ≠ 1 := by
              intro h
              exact hx1 (orderOf_eq_one_iff.mp h)
            omega
        · rintro (rfl | hx)
          · simp
          · have hsq : x * x = 1 := by
              have h := pow_orderOf_eq_one x
              rw [hx, pow_two] at h
              exact h
            exact eq_inv_of_mul_eq_one_left hsq
      have h1A : (1 : G) ∉ A := by
        rw [hA]
        simp
      rw [hFeq, Finset.card_insert_of_notMem h1A] at hsplit
      have hcardG : Fintype.card G = Nat.card G := (Nat.card_eq_fintype_card).symm
      have huniv : (Finset.univ : Finset G).card = Nat.card G := by
        rw [Finset.card_univ, hcardG]
      obtain ⟨k, hk⟩ := heven
      have hBeven2 : Even (Finset.univ.filter (fun x : G => ¬ x = x⁻¹)).card := hBeven
      obtain ⟨m, hm⟩ := hBeven2
      rw [huniv, hk] at hsplit
      exact ⟨k - m - 1, by omega⟩
    have hfiber : A.card = ∑ c ∈ A.image (fun x => ConjClasses.mk x),
        (A.filter (fun x => ConjClasses.mk x = c)).card :=
      Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_image_of_mem _ hx)
    have hevensum : Even A.card := by
      rw [hfiber]
      apply Finset.even_sum
      intro c hc
      rw [Finset.mem_image] at hc
      obtain ⟨a, ha, rfl⟩ := hc
      rw [hA, Finset.mem_filter] at ha
      have hfibereq : A.filter (fun x => ConjClasses.mk x = ConjClasses.mk a) =
          (ConjClasses.mk a).carrier.toFinset := by
        ext x
        simp only [Finset.mem_filter, Set.mem_toFinset]
        constructor
        · intro hx
          exact ConjClasses.mem_carrier_iff_mk_eq.mpr hx.2
        · intro hx
          refine ⟨?_, ConjClasses.mem_carrier_iff_mk_eq.mp hx⟩
          rw [hA, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hmk : ConjClasses.mk x = ConjClasses.mk a :=
            ConjClasses.mem_carrier_iff_mk_eq.mp hx
          have hconj : IsConj x a := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
          obtain ⟨g, hg⟩ := isConj_iff.mp hconj
          have hxeq : x = g⁻¹ * a * g := by
            calc x = g⁻¹ * (g * x * g⁻¹) * g := by group
              _ = g⁻¹ * a * g := by rw [hg]
          have ha2 : a ^ 2 = 1 := by
            have h := pow_orderOf_eq_one a
            rwa [ha.2] at h
          have ha1 : a ≠ 1 := by
            intro h
            rw [h] at ha
            simp at ha
          have hsq : x ^ 2 = 1 := by
            calc x ^ 2 = g⁻¹ * a ^ 2 * g := by rw [hxeq, pow_two, pow_two]; group
              _ = 1 := by rw [ha2]; group
          have hx1 : x ≠ 1 := by
            intro h
            apply ha1
            calc a = g * x * g⁻¹ := hg.symm
              _ = 1 := by rw [h]; group
          have hdvd : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
          have hle : orderOf x ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
          have hpos : 0 < orderOf x := (isOfFinOrder_of_finite x).orderOf_pos
          have hne1 : orderOf x ≠ 1 := fun h => hx1 (orderOf_eq_one_iff.mp h)
          omega
      rw [hfibereq]
      have hconv : (ConjClasses.mk a).carrier.toFinset.card =
          Nat.card (ConjClasses.mk a).carrier := by
        rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
      rw [hconv]
      exact hcon a ha.2
    obtain ⟨k, hk⟩ := hAodd
    obtain ⟨m, hm⟩ := hevensum
    omega
  obtain ⟨z, hzord, hzodd⟩ := hinvol
  have hindexodd : Odd (Subgroup.centralizer ({z} : Set G)).index := by
    rw [← hcent z]
    exact hzodd
  have hcardeven : Even (Nat.card ↥(Subgroup.centralizer ({z} : Set G))) := by
    by_contra hcon
    have hcardodd : Odd (Nat.card ↥(Subgroup.centralizer ({z} : Set G))) :=
      Nat.not_even_iff_odd.mp hcon
    have hprod := Subgroup.card_mul_index (Subgroup.centralizer ({z} : Set G))
    have hoddG : Odd (Nat.card G) := by
      rw [← hprod]
      exact hcardodd.mul hindexodd
    exact Nat.not_even_iff_odd.mpr hoddG hevenG
  exact ⟨z, hzord, hindexodd, hcardeven⟩
