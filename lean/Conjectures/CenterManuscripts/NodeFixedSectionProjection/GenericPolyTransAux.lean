import Mathlib
import Conjectures.CenterManuscripts.NodeFixedSectionProjection.GenericPolyLocal

noncomputable section

namespace Conjectures.CenterManuscripts.NodeAlg

open MvPolynomial IntermediateField Module Curve

/-- Bound `trdeg E (adjoin E s) ≤ #s` for any subset `s` of a field `L'` over a field `E`. -/
lemma trdeg_adjoin_le_mk {E L' : Type} [Field E] [Field L'] [Algebra E L'] (s : Set L') :
    Algebra.trdeg E (IntermediateField.adjoin E s) ≤ Cardinal.mk s := by
  let T := IntermediateField.adjoin E s
  let S0 := Algebra.adjoin E (Set.range fun x : s => (⟨x.val, IntermediateField.subset_adjoin E s x.property⟩ : T))
  haveI : Algebra.IsAlgebraic S0 T := by
    refine ⟨fun y => ?_⟩
    have hfrac : ∀ z ∈ IntermediateField.adjoin E s, ∃ p q : S0, q ≠ 0 ∧ (z : L') = (p : L') / (q : L') := by
      intro z hz
      refine IntermediateField.adjoin_induction _
        (fun x hx => ⟨⟨⟨x, IntermediateField.subset_adjoin E s hx⟩,
          Algebra.subset_adjoin ⟨⟨x, hx⟩, rfl⟩⟩, 1, one_ne_zero, by simp⟩)
        (fun c => ⟨algebraMap E S0 c, 1, one_ne_zero, by simp⟩)
        (fun x y _ _ ⟨p1, q1, hq1, hx⟩ ⟨p2, q2, hq2, hy⟩ =>
          ⟨p1 * q2 + p2 * q1, q1 * q2, mul_ne_zero hq1 hq2, by
            rw [hx, hy]; field_simp [show (q1 : L') ≠ 0 from fun h => hq1 (Subtype.ext (Subtype.ext h)),
              show (q2 : L') ≠ 0 from fun h => hq2 (Subtype.ext (Subtype.ext h))]; push_cast; ring⟩)
        (fun x _ ⟨p, q, hq, hx⟩ => by
          by_cases hp : p = 0
          · exact ⟨0, 1, one_ne_zero, by simp [hx, show (p : L') = 0 by simp [hp]]⟩
          · exact ⟨q, p, hp, by simp [hx, inv_div]⟩)
        (fun x y _ _ ⟨p1, q1, hq1, hx⟩ ⟨p2, q2, hq2, hy⟩ =>
          ⟨p1 * p2, q1 * q2, mul_ne_zero hq1 hq2, by rw [hx, hy]; push_cast; ring⟩) hz
    obtain ⟨p, q, hq, hy⟩ := hfrac y.val y.property
    have hlin : (q : T) * y = (p : T) := Subtype.ext (by
      change (q : L') * y.val = (p : L')
      rw [hy, mul_div_cancel₀ _ (fun h => hq (Subtype.ext (Subtype.ext h)))])
    exact ⟨Polynomial.C q * Polynomial.X - Polynomial.C p,
      fun h0 => hq (by simpa using congrArg (fun r : Polynomial S0 => r.coeff 1) h0),
      by simp [map_sub, map_mul, hlin]⟩
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk E
    (Set.range fun x : s => (⟨x.val, IntermediateField.subset_adjoin E s x.property⟩ : T))).trans
    Cardinal.mk_range_le

/-- If `s : Fin m → L'` generates a field of transcendence degree `≥ m` over `E`, then `s` is
algebraically independent over `E`. -/
lemma algIndep_of_trdeg_ge {E L' : Type} [Field E] [Field L'] [Algebra E L']
    {m : ℕ} (s : Fin m → L')
    (htr : (m : Cardinal) ≤ Algebra.trdeg E (IntermediateField.adjoin E (Set.range s))) :
    AlgebraicIndependent E s := by
  classical
  rw [algebraicIndependent_iff]
  intro p hp
  by_contra hne
  -- Pick a nonzero p of minimal totalDegree vanishing at s!
  let P_bad : ℕ → Prop := fun d => ∃ q : MvPolynomial (Fin m) E, q ≠ 0 ∧ q.totalDegree = d ∧ aeval s q = 0
  have hex : ∃ d, P_bad d := ⟨p.totalDegree, p, hne, rfl, hp⟩
  let d0 := Nat.find hex
  obtain ⟨q, hq_ne, hq_deg, hq_ev⟩ := Nat.find_spec hex
  have hmin : ∀ r : MvPolynomial (Fin m) E, r ≠ 0 → r.totalDegree < d0 → aeval s r ≠ 0 :=
    fun r hr hlt he => Nat.find_min hex hlt ⟨r, hr, rfl, he⟩
  -- q must involve some variable j : Fin m (else q is a nonzero constant).
  have hex_j : ∃ j : Fin m, 0 < q.degreeOf j := by
    by_contra hall; push Not at hall
    have hdeg0 : q.totalDegree = 0 := by
      rw [totalDegree]; refine Finset.sup_eq_zero.mpr fun t ht => ?_
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      refine Finset.sum_eq_zero fun j _ => ?_
      have htj_le : t j ≤ 0 := (le_degreeOf_of_mem_support j ht).trans (hall j)
      exact Nat.eq_zero_of_le_zero htj_le
    have hc : q = C (q.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hdeg0
    have hcnz : q.coeff 0 ≠ 0 := fun h0 => hq_ne (by rw [hc, h0, map_zero])
    rw [hc, aeval_C] at hq_ev; exact hcnz ((algebraMap E L').injective (by simpa using hq_ev))
  obtain ⟨j, hj⟩ := hex_j
  -- Write s j as algebraic over S := E(s i : i ≠ j)!
  let S := IntermediateField.adjoin E (s '' ({j}ᶜ : Set (Fin m)))
  have hcard_S : Cardinal.mk (s '' ({j}ᶜ : Set (Fin m))) ≤ ((m - 1 : ℕ) : Cardinal) := by
    have hsub : s '' ({j}ᶜ : Set (Fin m)) ⊆ ↑((Finset.univ.erase j).image s) := by
      rintro _ ⟨i, hi, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, rfl⟩)
    calc Cardinal.mk (s '' ({j}ᶜ : Set (Fin m)))
        ≤ Cardinal.mk (((Finset.univ.erase j).image s : Finset L') : Set L') := Cardinal.mk_le_mk_of_subset hsub
      _ = (((Finset.univ.erase j).image s).card : Cardinal) := Cardinal.mk_coe_finset
      _ ≤ ((Finset.univ.erase j).card : Cardinal) := by exact_mod_cast Finset.card_image_le
      _ = ((m - 1 : ℕ) : Cardinal) := by simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
  have htr_S : Algebra.trdeg E S ≤ ((m - 1 : ℕ) : Cardinal) :=
    (trdeg_adjoin_le_mk _).trans hcard_S
  -- Evaluate q at s_i (i ≠ j) inside S, keeping X j as Polynomial.X!
  let sS : Fin m → Polynomial S := fun i =>
    if hi : i = j then Polynomial.X
    else Polynomial.C ⟨s i, IntermediateField.subset_adjoin E _ ⟨i, hi, rfl⟩⟩
  let q_poly : Polynomial S := aeval sS q
  have hq_poly_ev : Polynomial.aeval (s j) q_poly = 0 := by
    have hcomp : ((Polynomial.aeval (s j) : Polynomial S →ₐ[S] L').restrictScalars E).comp (aeval sS) = aeval s := by
      apply MvPolynomial.algHom_ext; intro i; dsimp only [sS]
      by_cases hi : i = j
      · subst hi; simp
      · simp [hi]
    exact (DFunLike.congr_fun hcomp q).trans hq_ev
  have hq_poly_ne : q_poly ≠ 0 := by
    intro h0
    let k := q.degreeOf j
    have hk_pos : 0 < k := hj
    -- Coefficient of X^k in q_poly is aeval s of the X_j^k-coeff polynomial r ≠ 0 with totalDegree ≤ d0 - k < d0!
    let r : MvPolynomial (Fin m) E :=
      ∑ t ∈ q.support.filter (fun t => t j = k), monomial (t - Finsupp.single j k) (q.coeff t)
    have hr_ne : r ≠ 0 := by
      obtain ⟨t0, ht0_mem, ht0_eq⟩ : ∃ t0 ∈ q.support, t0 j = k := by
        have hd : q.degreeOf j = q.support.sup (fun t => t j) := MvPolynomial.degreeOf_eq_sup j q
        have hne_s : q.support.Nonempty := MvPolynomial.support_nonempty.mpr hq_ne
        obtain ⟨t0, ht0, hmax⟩ := Finset.exists_mem_eq_sup q.support hne_s (fun t => t j)
        exact ⟨t0, ht0, hmax.symm.trans hd.symm⟩
      intro hr0
      have hc := congrArg (fun _mv => _mv.coeff (t0 - Finsupp.single j k)) hr0
      dsimp only [r] at hc; rw [MvPolynomial.coeff_zero, coeff_sum] at hc
      rw [Finset.sum_eq_single t0
        (fun t ht hne => by
          have ht_j : t j = k := (Finset.mem_filter.mp ht).2
          rw [coeff_monomial, ite_eq_right]
          intro he; apply hne; ext i
          by_cases hij : i = j
          · rw [hij, ht_j, ht0_eq]
          · have := congrArg (fun f : Fin m →₀ ℕ => f i) he
            simpa [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hij] using this)
        (fun hn => (hn (Finset.mem_filter.mpr ⟨ht0_mem, ht0_eq⟩)).elim)] at hc
      rw [coeff_monomial, ite_eq_left rfl] at hc
      exact (mem_support_iff.mp ht0_mem) hc
    have hr_deg : r.totalDegree < d0 := by
      have hle : r.totalDegree ≤ d0 - k := by
        rw [totalDegree]; refine Finset.sup_le fun u hu => ?_
        have hsum_le : r = ∑ t ∈ q.support.filter (fun t => t j = k),
            monomial (t - Finsupp.single j k) (q.coeff t) := rfl
        have hmem_img : ∃ t ∈ q.support.filter (fun t => t j = k), u = t - Finsupp.single j k := by
          by_contra hn; push Not at hn
          apply mem_support_iff.mp hu; dsimp only [r]; rw [coeff_sum]
          exact Finset.sum_eq_zero fun t ht => by rw [coeff_monomial, ite_eq_right (Ne.symm (hn t ht))]
        obtain ⟨t, ht, rfl⟩ := hmem_img
        have ht_j : t j = k := (Finset.mem_filter.mp ht).2
        have ht_le : t.sum (fun _ e => e) ≤ d0 := by change t.sum (fun _ e => e) ≤ Nat.find hex; rw [← hq_deg]; exact le_totalDegree (Finset.mem_filter.mp ht).1
        have hsub_sum : (t - Finsupp.single j k).sum (fun _ e => e) + k = t.sum (fun _ e => e) := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
          rw [← Finset.add_sum_erase Finset.univ (fun i => (t - Finsupp.single j k) i) (Finset.mem_univ j),
            ← Finset.add_sum_erase Finset.univ (fun i => t i) (Finset.mem_univ j)]
          have : ∑ i ∈ Finset.univ.erase j, (t - Finsupp.single j k) i =
              ∑ i ∈ Finset.univ.erase j, t i :=
            Finset.sum_congr rfl fun i hi => by
              simp [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Finset.mem_erase.mp hi).1]
          rw [this, Finsupp.tsub_apply, Finsupp.single_eq_same, ht_j]; omega
        have h1 : t.sum (fun _ e => e) ≤ Nat.find hex := ht_le
        have h2 : k ≤ Nat.find hex := by omega
        change (t - Finsupp.single j k).sum (fun _ e => e) ≤ Nat.find hex - k
        omega
      have h1 : q.totalDegree = Nat.find hex := hq_deg
      have h2 : k ≤ Nat.find hex := by
        rw [← h1]
        obtain ⟨t0, ht0, hmax⟩ := Finset.exists_mem_eq_sup q.support (MvPolynomial.support_nonempty.mpr hq_ne) (fun t => t j)
        have : k = t0 j := by change q.degreeOf j = t0 j; rw [MvPolynomial.degreeOf_eq_sup, ← hmax]
        rw [this]
        exact (by rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j) : t0 j ≤ t0.sum (fun _ e => e)).trans (le_totalDegree ht0)
      change r.totalDegree < Nat.find hex
      omega
    have hcoeff_ev : ((q_poly.coeff k : S) : L') = aeval s r := by
      dsimp only [q_poly, r]
      conv_lhs => rw [MvPolynomial.as_sum q, map_sum, ← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply]
      rw [map_sum, show (∑ x ∈ q.support, ((aeval sS) ((monomial x) (q.coeff x))).coeff k : S).val = ∑ x ∈ q.support, (((aeval sS) ((monomial x) (q.coeff x))).coeff k : S).val from map_sum S.val _ _, Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [aeval_monomial, aeval_monomial]
      by_cases htj : t j = k
      · rw [ite_eq_left htj]
        let prodS : S := ∏ i ∈ (Finset.univ.erase j).attach,
          (⟨s i.val, IntermediateField.subset_adjoin E _ ⟨i.val, (Finset.mem_erase.mp i.property).1, rfl⟩⟩ : S) ^ t i.val
        have hprodC : ∏ i ∈ Finset.univ.erase j, sS i ^ t i = Polynomial.C prodS := by
          rw [← Finset.prod_attach (Finset.univ.erase j), map_prod]
          refine Finset.prod_congr rfl fun i _ => ?_
          simp only [sS, dif_neg (Finset.mem_erase.mp i.property).1, map_pow]
        have hcoeff_t : ((algebraMap E (Polynomial S) (q.coeff t) * t.prod fun i e => sS i ^ e).coeff k : S) =
            algebraMap E S (q.coeff t) * prodS := by
          rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            ← Finset.mul_prod_erase Finset.univ (fun i => sS i ^ t i) (Finset.mem_univ j), hprodC]
          have hsj : sS j ^ t j = Polynomial.X ^ k := by simp [sS, htj]
          have halg : algebraMap E (Polynomial S) (q.coeff t) = Polynomial.C (algebraMap E S (q.coeff t)) := by
            rw [IsScalarTower.algebraMap_apply E S (Polynomial S), Polynomial.algebraMap_eq]
          rw [hsj, halg, show Polynomial.C (algebraMap E S (q.coeff t)) * (Polynomial.X ^ k * Polynomial.C prodS) =
              Polynomial.C (algebraMap E S (q.coeff t) * prodS) * Polynomial.X ^ k by rw [Polynomial.C_mul]; ring,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
        rw [hcoeff_t]
        have hps : prodS.val = ∏ i ∈ Finset.univ.erase j, s i ^ t i := by
          change S.val prodS = _
          rw [map_prod, ← Finset.prod_attach (Finset.univ.erase j)]
          refine Finset.prod_congr rfl fun i _ => by simp
        change algebraMap E L' (q.coeff t) * prodS.val = algebraMap E L' (q.coeff t) * (t - Finsupp.single j k).prod fun i e => s i ^ e
        rw [hps, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          ← Finset.mul_prod_erase Finset.univ (fun i => s i ^ (t - Finsupp.single j k) i) (Finset.mem_univ j)]
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, htj, Nat.sub_self, pow_zero, one_mul]
        congr 1; refine Finset.prod_congr rfl fun i hi => by
          rw [Finsupp.single_eq_of_ne (Finset.mem_erase.mp hi).1, Nat.sub_zero]
      · rw [ite_eq_right htj]
        let prodS : S := ∏ i ∈ (Finset.univ.erase j).attach,
          (⟨s i.val, IntermediateField.subset_adjoin E _ ⟨i.val, (Finset.mem_erase.mp i.property).1, rfl⟩⟩ : S) ^ t i.val
        have hprodC : ∏ i ∈ Finset.univ.erase j, sS i ^ t i = Polynomial.C prodS := by
          rw [← Finset.prod_attach (Finset.univ.erase j), map_prod]
          refine Finset.prod_congr rfl fun i _ => ?_
          simp only [sS, dif_neg (Finset.mem_erase.mp i.property).1, map_pow]
        have hcoeff0 : ((algebraMap E (Polynomial S) (q.coeff t) * t.prod fun i e => sS i ^ e).coeff k) = 0 := by
          rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            ← Finset.mul_prod_erase Finset.univ (fun i => sS i ^ t i) (Finset.mem_univ j), hprodC]
          have hsj : sS j ^ t j = Polynomial.X ^ t j := by simp [sS]
          have halg : algebraMap E (Polynomial S) (q.coeff t) = Polynomial.C (algebraMap E S (q.coeff t)) := by
            rw [IsScalarTower.algebraMap_apply E S (Polynomial S), Polynomial.algebraMap_eq]
          rw [hsj, halg, show Polynomial.C (algebraMap E S (q.coeff t)) * (Polynomial.X ^ t j * Polynomial.C prodS) =
              Polynomial.C (algebraMap E S (q.coeff t) * prodS) * Polynomial.X ^ t j by rw [Polynomial.C_mul]; ring,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (Ne.symm htj), mul_zero]
        rw [hcoeff0]; simp
    have hc0 : (q_poly.coeff k : S) = 0 := by rw [h0]; simp
    rw [hc0, ZeroMemClass.coe_zero] at hcoeff_ev
    exact hmin r hr_ne hr_deg hcoeff_ev.symm
  have hsj_alg : IsAlgebraic S (s j) := ⟨q_poly, hq_poly_ne, hq_poly_ev⟩
  let Big := IntermediateField.adjoin E (Set.range s)
  have hS_le : S ≤ Big := IntermediateField.adjoin_le_iff.mpr fun x ⟨i, _, hi⟩ =>
    hi ▸ IntermediateField.subset_adjoin E _ ⟨i, rfl⟩
  letI : Algebra S Big := (IntermediateField.inclusion hS_le).toRingHom.toAlgebra
  haveI : IsScalarTower E S Big := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower S Big L' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsAlgebraic S Big := by
    let sjB : Big := ⟨s j, IntermediateField.subset_adjoin E _ ⟨j, rfl⟩⟩
    have hsjB_int : IsIntegral S sjB :=
      (isIntegral_algebraMap_iff (A := Big) (B := L') (R := S)).mp hsj_alg.isIntegral
    haveI : FiniteDimensional S (IntermediateField.adjoin S ({sjB} : Set Big)) :=
      IntermediateField.adjoin.finiteDimensional hsjB_int
    have heq_top : IntermediateField.adjoin S ({sjB} : Set Big) = ⊤ := by
      rw [eq_top_iff]; rintro ⟨x, hx⟩ _
      refine IntermediateField.adjoin_induction _
        (fun y hy_r => by
          obtain ⟨i, hy⟩ := hy_r
          by_cases hij : i = j
          · have heq_sj : (⟨y, IntermediateField.subset_adjoin E _ ⟨i, hy⟩⟩ : Big) = sjB :=
              Subtype.ext (hy.symm.trans (congrArg s hij))
            rw [heq_sj]; exact IntermediateField.mem_adjoin_simple_self S sjB
          · exact IntermediateField.algebraMap_mem (IntermediateField.adjoin S ({sjB} : Set Big)) (⟨y, IntermediateField.subset_adjoin E _ ⟨i, hij, hy⟩⟩ : S))
        (fun c => IntermediateField.algebraMap_mem _ (algebraMap E S c))
        (fun _ _ _ _ ha hb => IntermediateField.add_mem _ ha hb)
        (fun _ _ ha => IntermediateField.inv_mem _ ha)
        (fun _ _ _ _ ha hb => IntermediateField.mul_mem _ ha hb) hx
    haveI : FiniteDimensional S Big :=
      Module.Finite.equiv ((IntermediateField.equivOfEq heq_top).trans IntermediateField.topEquiv).toLinearEquiv
    exact Algebra.IsAlgebraic.of_finite S Big
  have hadd := trdeg_add_eq (R := E) (S := S) (A := Big)
  rw [trdeg_eq_zero (R := S) (A := Big), add_zero] at hadd
  have hle : ((m : ℕ) : Cardinal) ≤ ((m - 1 : ℕ) : Cardinal) := by
    calc (m : Cardinal) ≤ Algebra.trdeg E Big := htr
      _ = Algebra.trdeg E S := hadd.symm
      _ ≤ ((m - 1 : ℕ) : Cardinal) := htr_S
  have := Nat.cast_le.mp hle
  have : 1 ≤ m := Fin.pos j
  omega

/-- If `f ∈ MvPolynomial (Fin 2) E` is irreducible with `1 ≤ f.degreeOf 1` and `t : F` is
transcendental over `E`, then `f(t, Y)` is irreducible over `E⟮t⟯`. -/
lemma irred_eval_of_transcendental {E F : Type} [Field E] [Field F] [Algebra E F]
    {f : MvPolynomial (Fin 2) E} (hf : Irreducible f) (hdeg1 : 1 ≤ f.degreeOf 1)
    {t : F} (ht : Transcendental E t) :
    Irreducible ((mvToPolyX1 f).map
      (Polynomial.aeval (⟨t, IntermediateField.mem_adjoin_simple_self E t⟩ : E⟮t⟯)).toRingHom) := by
  -- Ring isomorphism MvPolynomial (Fin 2) E ≃+* Polynomial (Polynomial E) via mvToPolyX1!
  let e_inv : Polynomial (Polynomial E) →+* MvPolynomial (Fin 2) E :=
    Polynomial.eval₂RingHom (Polynomial.eval₂RingHom C (X 0)) (X 1)
  let e_fwd : MvPolynomial (Fin 2) E →+* Polynomial (Polynomial E) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C) ![Polynomial.C Polynomial.X, Polynomial.X]
  have he_fwd_eq : ∀ p : MvPolynomial (Fin 2) E, e_fwd p = mvToPolyX1 p := fun p => by
    conv_lhs => rw [MvPolynomial.as_sum p, map_sum]
    dsimp only [mvToPolyX1]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [e_fwd, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two, mul_assoc]
  have hli : e_inv.comp e_fwd = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [e_inv, e_fwd]
    · intro i; fin_cases i <;> simp [e_inv, e_fwd]
  have hri : e_fwd.comp e_inv = RingHom.id _ := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext <;> simp [e_inv, e_fwd]
    · simp [e_inv, e_fwd]
  let eMv : MvPolynomial (Fin 2) E ≃+* Polynomial (Polynomial E) :=
    { toFun := e_fwd, invFun := e_inv,
      left_inv := fun p => RingHom.congr_fun hli p,
      right_inv := fun p => RingHom.congr_fun hri p,
      map_mul' := e_fwd.map_mul, map_add' := e_fwd.map_add }
  have hirr_poly : Irreducible (mvToPolyX1 f) := by
    rw [← he_fwd_eq f]; exact (MulEquiv.irreducible_iff eMv.toMulEquiv).mpr hf
  have hdeg_pos : 0 < (mvToPolyX1 f).natDegree := by
    obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup f.support (MvPolynomial.support_nonempty.mpr hf.ne_zero) (fun t => t 1)
    have hm1_pos : 1 ≤ m 1 := by
      have hd : f.degreeOf 1 = f.support.sup (fun t => t 1) := MvPolynomial.degreeOf_eq_sup 1 f
      omega
    have hc_ne : (mvToPolyX1 f).coeff (m 1) ≠ 0 := by
      intro h0
      have hc0 := congrArg (fun p : Polynomial E => p.coeff (m 0)) h0
      have houter : (mvToPolyX1 f).coeff (m 1) =
          ∑ u ∈ f.support, (Polynomial.C (Polynomial.C (f.coeff u) * Polynomial.X ^ u 0) * Polynomial.X ^ u 1).coeff (m 1) := by
        dsimp only [mvToPolyX1]; rw [← Polynomial.lcoeff_apply, map_sum]; rfl
      rw [houter, Polynomial.coeff_zero, ← Polynomial.lcoeff_apply, map_sum] at hc0
      simp only [Polynomial.lcoeff_apply] at hc0
      rw [Finset.sum_eq_single m
        (fun u _ hne => by
          by_cases hu1 : u 1 = m 1
          · have hu0 : u 0 ≠ m 0 := fun h => hne (Finsupp.ext fun i => by fin_cases i <;> assumption)
            rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left hu1.symm, Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hu0)]
          · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hu1), Polynomial.coeff_zero])
        (fun hn => (hn hm).elim)] at hc0
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl] at hc0
      exact (mem_support_iff.mp hm) hc0
    exact lt_of_lt_of_le (by omega : 0 < m 1) (Polynomial.le_natDegree_of_ne_zero hc_ne)
  -- Map mvToPolyX1 f to FractionRing (Polynomial E)[X] using Gauss's lemma, then transport to E⟮t⟯!
  have hprim : (mvToPolyX1 f).IsPrimitive := hirr_poly.isPrimitive (by omega)
  have hirr_frac : Irreducible ((mvToPolyX1 f).map (algebraMap (Polynomial E) (FractionRing (Polynomial E)))) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hprim).mp hirr_poly
  let ιE : Polynomial E →ₐ[E] E⟮t⟯ :=
    Polynomial.aeval (⟨t, IntermediateField.mem_adjoin_simple_self E t⟩ : E⟮t⟯)
  have hval_ιE (r : Polynomial E) : (ιE r).val = Polynomial.aeval t r :=
    (Polynomial.aeval_algHom_apply E⟮t⟯.val (⟨t, IntermediateField.mem_adjoin_simple_self E t⟩ : E⟮t⟯) r).symm
  have hinj : Function.Injective ιE.toRingHom := fun a b hab =>
    transcendental_iff_injective.mp ht (by
      have h1 : (ιE a).val = (ιE b).val := congrArg Subtype.val hab
      rwa [hval_ιE, hval_ιE] at h1)
  letI : Algebra (Polynomial E) E⟮t⟯ := ιE.toRingHom.toAlgebra
  haveI : FaithfulSMul (Polynomial E) E⟮t⟯ := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  haveI : IsFractionRing (Polynomial E) E⟮t⟯ :=
    IsFractionRing.of_field (Polynomial E) E⟮t⟯ fun z => by
      obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_simple_iff E z.val).mp z.property
      exact ⟨p, q, Subtype.ext (by change z.val = (ιE p).val / (ιE q).val; rw [hval_ιE, hval_ιE]; exact hpq)⟩
  let eF_alg : FractionRing (Polynomial E) ≃ₐ[Polynomial E] E⟮t⟯ :=
    IsLocalization.algEquiv (nonZeroDivisors (Polynomial E)) (FractionRing (Polynomial E)) E⟮t⟯
  let eF : FractionRing (Polynomial E) ≃+* E⟮t⟯ := eF_alg.toRingEquiv
  have hmap_eq : ((mvToPolyX1 f).map (algebraMap (Polynomial E) (FractionRing (Polynomial E)))).map eF.toRingHom =
      (mvToPolyX1 f).map ιE.toRingHom := by
    rw [Polynomial.map_map]; congr 1; apply RingHom.ext; intro p
    exact eF_alg.commutes p
  have hirr_Et : Irreducible ((mvToPolyX1 f).map ιE.toRingHom) := by
    rw [← hmap_eq]; exact hirr_frac.map (Polynomial.mapEquiv eF)
  exact hirr_Et

/-- Given `φ : E₁ ≃+* E₂` and roots `x₁, x₂ ∈ L'` of irreducible polynomials `p₁ ∈ E₁[X]` and
`p₁.map φ ∈ E₂[X]`, extend `φ` to `E₁⟮x₁⟯ ≃+* E₂⟮x₂⟯` sending `x₁ ↦ x₂`. -/
lemma extend_equiv_simple {E₁ E₂ L' : Type} [Field E₁] [Field E₂] [Field L']
    [Algebra E₁ L'] [Algebra E₂ L']
    (φ : E₁ ≃+* E₂)
    {p₁ : Polynomial E₁} (hp₁ : Irreducible p₁)
    {x₁ x₂ : L'}
    (hx1 : Polynomial.eval₂ (algebraMap E₁ L') x₁ p₁ = 0)
    (hx2 : Polynomial.eval₂ (algebraMap E₂ L') x₂ (p₁.map φ.toRingHom) = 0) :
    ∃ ψ : E₁⟮x₁⟯ ≃+* E₂⟮x₂⟯,
      (∀ c : E₁, ψ (algebraMap E₁ E₁⟮x₁⟯ c) = algebraMap E₂ E₂⟮x₂⟯ (φ c)) ∧
      ψ ⟨x₁, IntermediateField.mem_adjoin_simple_self E₁ x₁⟩ =
        ⟨x₂, IntermediateField.mem_adjoin_simple_self E₂ x₂⟩ := by
  haveI : Fact (Irreducible p₁) := ⟨hp₁⟩
  have hp₂ : Irreducible (p₁.map φ.toRingHom) := hp₁.map (Polynomial.mapEquiv φ)
  haveI : Fact (Irreducible (p₁.map φ.toRingHom)) := ⟨hp₂⟩
  let e1 : AdjoinRoot p₁ →ₐ[E₁] E₁⟮x₁⟯ :=
    AdjoinRoot.liftAlgHom p₁ (Algebra.ofId E₁ E₁⟮x₁⟯)
      ⟨x₁, IntermediateField.mem_adjoin_simple_self E₁ x₁⟩ (Subtype.ext (by
        change E₁⟮x₁⟯.val (Polynomial.eval₂ (algebraMap E₁ E₁⟮x₁⟯) ⟨x₁, IntermediateField.mem_adjoin_simple_self E₁ x₁⟩ p₁) = 0
        rw [← Polynomial.aeval_def]
        rw [← Polynomial.aeval_algHom_apply E₁⟮x₁⟯.val (⟨x₁, IntermediateField.mem_adjoin_simple_self E₁ x₁⟩ : E₁⟮x₁⟯) p₁]
        change Polynomial.aeval x₁ p₁ = 0; rwa [Polynomial.aeval_def]))
  have he1_surj : Function.Surjective e1 := fun y => by
    by_cases hy0 : y = 0
    · exact ⟨0, by rw [map_zero, hy0]⟩
    · obtain ⟨a, b, hab⟩ := (IntermediateField.mem_adjoin_simple_iff E₁ y.val).mp y.property
      have hb_ne : Polynomial.aeval x₁ b ≠ 0 := fun h0 => hy0 (Subtype.ext (by rw [hab, h0, div_zero]; rfl))
      let b' : AdjoinRoot p₁ := AdjoinRoot.mk p₁ b
      let a' : AdjoinRoot p₁ := AdjoinRoot.mk p₁ a
      have hev_eq (r : Polynomial E₁) : (e1 (AdjoinRoot.mk p₁ r)).val = Polynomial.aeval x₁ r := by
        have h1 : e1 (AdjoinRoot.mk p₁ r) = Polynomial.aeval (⟨x₁, IntermediateField.mem_adjoin_simple_self E₁ x₁⟩ : E₁⟮x₁⟯) r := by
          dsimp only [e1]; rw [AdjoinRoot.liftAlgHom_mk]; simp [Polynomial.aeval_def]
        rw [h1]; exact (Polynomial.aeval_algHom_apply E₁⟮x₁⟯.val _ r).symm
      refine ⟨a' / b', Subtype.ext ?_⟩
      rw [map_div₀]
      change (e1 a').val / (e1 b').val = y.val
      rw [hev_eq a, hev_eq b, hab]
  let eq1 : AdjoinRoot p₁ ≃+* E₁⟮x₁⟯ := (RingEquiv.ofBijective e1.toRingHom ⟨e1.toRingHom.injective, he1_surj⟩)
  let e2 : AdjoinRoot (p₁.map φ.toRingHom) →ₐ[E₂] E₂⟮x₂⟯ :=
    AdjoinRoot.liftAlgHom (p₁.map φ.toRingHom) (Algebra.ofId E₂ E₂⟮x₂⟯)
      ⟨x₂, IntermediateField.mem_adjoin_simple_self E₂ x₂⟩ (Subtype.ext (by
        change E₂⟮x₂⟯.val (Polynomial.eval₂ (algebraMap E₂ E₂⟮x₂⟯) ⟨x₂, IntermediateField.mem_adjoin_simple_self E₂ x₂⟩ (p₁.map φ.toRingHom)) = 0
        rw [← Polynomial.aeval_def]
        rw [← Polynomial.aeval_algHom_apply E₂⟮x₂⟯.val (⟨x₂, IntermediateField.mem_adjoin_simple_self E₂ x₂⟩ : E₂⟮x₂⟯) (p₁.map φ.toRingHom)]
        change Polynomial.aeval x₂ (p₁.map φ.toRingHom) = 0; rwa [Polynomial.aeval_def]))
  have he2_surj : Function.Surjective e2 := fun y => by
    by_cases hy0 : y = 0
    · exact ⟨0, by rw [map_zero, hy0]⟩
    · obtain ⟨a, b, hab⟩ := (IntermediateField.mem_adjoin_simple_iff E₂ y.val).mp y.property
      have hb_ne : Polynomial.aeval x₂ b ≠ 0 := fun h0 => hy0 (Subtype.ext (by rw [hab, h0, div_zero]; rfl))
      let b' := AdjoinRoot.mk (p₁.map φ.toRingHom) b
      let a' := AdjoinRoot.mk (p₁.map φ.toRingHom) a
      have hev_eq (r : Polynomial E₂) : (e2 (AdjoinRoot.mk (p₁.map φ.toRingHom) r)).val = Polynomial.aeval x₂ r := by
        have h1 : e2 (AdjoinRoot.mk (p₁.map φ.toRingHom) r) = Polynomial.aeval (⟨x₂, IntermediateField.mem_adjoin_simple_self E₂ x₂⟩ : E₂⟮x₂⟯) r := by
          dsimp only [e2]; rw [AdjoinRoot.liftAlgHom_mk]; simp [Polynomial.aeval_def]
        rw [h1]; exact (Polynomial.aeval_algHom_apply E₂⟮x₂⟯.val _ r).symm
      refine ⟨a' / b', Subtype.ext ?_⟩
      rw [map_div₀]
      change (e2 a').val / (e2 b').val = y.val
      rw [hev_eq a, hev_eq b, hab]
  let eq2 : AdjoinRoot (p₁.map φ.toRingHom) ≃+* E₂⟮x₂⟯ :=
    RingEquiv.ofBijective e2.toRingHom ⟨e2.toRingHom.injective, he2_surj⟩
  let emid_f : AdjoinRoot p₁ →+* AdjoinRoot (p₁.map φ.toRingHom) :=
    AdjoinRoot.lift ((AdjoinRoot.of _).comp φ.toRingHom) (AdjoinRoot.root _) (by
      rw [← Polynomial.eval₂_map]; exact AdjoinRoot.eval₂_root _)
  let emid_g : AdjoinRoot (p₁.map φ.toRingHom) →+* AdjoinRoot p₁ :=
    AdjoinRoot.lift ((AdjoinRoot.of _).comp φ.symm.toRingHom) (AdjoinRoot.root _) (by
      rw [← Polynomial.eval₂_map, Polynomial.map_map,
        show φ.symm.toRingHom.comp φ.toRingHom = RingHom.id E₁ by ext c; simp, Polynomial.map_id]
      exact AdjoinRoot.eval₂_root _)
  have hem_fg : emid_f.comp emid_g = RingHom.id _ := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext; intro c
      rw [RingHom.comp_apply, RingHom.comp_apply, AdjoinRoot.lift_of, RingHom.comp_apply,
        AdjoinRoot.lift_of, RingHom.comp_apply, RingHom.comp_apply, RingHom.id_apply]
      exact congrArg (AdjoinRoot.of _) (φ.apply_symm_apply c)
    · rw [RingHom.comp_apply, AdjoinRoot.lift_root, AdjoinRoot.lift_root, RingHom.id_apply]
  have hem_gf : emid_g.comp emid_f = RingHom.id _ := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext; intro c
      rw [RingHom.comp_apply, RingHom.comp_apply, AdjoinRoot.lift_of, RingHom.comp_apply,
        AdjoinRoot.lift_of, RingHom.comp_apply, RingHom.comp_apply, RingHom.id_apply]
      exact congrArg (AdjoinRoot.of _) (φ.symm_apply_apply c)
    · rw [RingHom.comp_apply, AdjoinRoot.lift_root, AdjoinRoot.lift_root, RingHom.id_apply]
  let emid : AdjoinRoot p₁ ≃+* AdjoinRoot (p₁.map φ.toRingHom) :=
    { toFun := emid_f, invFun := emid_g,
      left_inv := fun x => RingHom.congr_fun hem_gf x,
      right_inv := fun x => RingHom.congr_fun hem_fg x,
      map_mul' := emid_f.map_mul, map_add' := emid_f.map_add }
  let ψ : E₁⟮x₁⟯ ≃+* E₂⟮x₂⟯ := eq1.symm.trans (emid.trans eq2)
  refine ⟨ψ, fun c => ?_, ?_⟩
  · have h1 : eq1.symm (algebraMap E₁ E₁⟮x₁⟯ c) = AdjoinRoot.of p₁ c :=
      eq1.injective (by rw [RingEquiv.apply_symm_apply]; exact (e1.commutes c).symm)
    change e2 (emid_f (eq1.symm (algebraMap E₁ E₁⟮x₁⟯ c))) = algebraMap E₂ E₂⟮x₂⟯ (φ c)
    rw [h1]; simp only [emid_f, AdjoinRoot.lift_of, RingHom.comp_apply]; exact e2.commutes (φ c)
  · have h1 : eq1.symm ⟨x₁, IntermediateField.mem_adjoin_simple_self E₁ x₁⟩ = AdjoinRoot.root p₁ :=
      eq1.injective (by
        rw [RingEquiv.apply_symm_apply]
        change (⟨x₁, IntermediateField.mem_adjoin_simple_self E₁ x₁⟩ : E₁⟮x₁⟯) = e1 (AdjoinRoot.root p₁)
        exact (AdjoinRoot.liftAlgHom_root _ _ _ _).symm)
    change e2 (emid_f (eq1.symm ⟨x₁, IntermediateField.mem_adjoin_simple_self E₁ x₁⟩)) = _
    rw [h1]; simp only [emid_f, AdjoinRoot.lift_root]; exact AdjoinRoot.liftAlgHom_root _ _ _ _

/-- Given `φ : S₁ ≃+* S₂` and `rem : Fin m → L'` algebraically independent over both `S₁` and `S₂`,
extend `φ` to `S₁(rem) ≃+* S₂(rem)` fixing every `rem r`. -/
lemma extend_equiv_algIndep {S₁ S₂ L' : Type} [Field S₁] [Field S₂] [Field L']
    [Algebra S₁ L'] [Algebra S₂ L']
    (φ : S₁ ≃+* S₂) {m : ℕ} (rem : Fin m → L')
    (h1 : AlgebraicIndependent S₁ rem) (h2 : AlgebraicIndependent S₂ rem) :
    ∃ ψ : IntermediateField.adjoin S₁ (Set.range rem) ≃+* IntermediateField.adjoin S₂ (Set.range rem),
      (∀ c : S₁, ψ (algebraMap S₁ _ c) = algebraMap S₂ _ (φ c)) ∧
      (∀ r : Fin m, ψ ⟨rem r, IntermediateField.subset_adjoin S₁ _ ⟨r, rfl⟩⟩ =
        ⟨rem r, IntermediateField.subset_adjoin S₂ _ ⟨r, rfl⟩⟩) := by
  let A₁ := IntermediateField.adjoin S₁ (Set.range rem)
  let A₂ := IntermediateField.adjoin S₂ (Set.range rem)
  let ι₁ : MvPolynomial (Fin m) S₁ →ₐ[S₁] A₁ :=
    aeval (fun r => (⟨rem r, IntermediateField.subset_adjoin S₁ _ ⟨r, rfl⟩⟩ : A₁))
  let ι₂ : MvPolynomial (Fin m) S₂ →ₐ[S₂] A₂ :=
    aeval (fun r => (⟨rem r, IntermediateField.subset_adjoin S₂ _ ⟨r, rfl⟩⟩ : A₂))
  have hinj₁ : Function.Injective ι₁.toRingHom := fun a b hab =>
    sub_eq_zero.mp (algebraicIndependent_iff.mp h1 (a - b) (by
      have := congrArg Subtype.val hab; rw [map_sub, sub_eq_zero]
      have hcomp : A₁.val.comp ι₁ = aeval rem := by apply MvPolynomial.algHom_ext; intro r; simp [ι₁]
      exact (DFunLike.congr_fun hcomp a).symm.trans (this.trans (DFunLike.congr_fun hcomp b))))
  have hinj₂ : Function.Injective ι₂.toRingHom := fun a b hab =>
    sub_eq_zero.mp (algebraicIndependent_iff.mp h2 (a - b) (by
      have := congrArg Subtype.val hab; rw [map_sub, sub_eq_zero]
      have hcomp : A₂.val.comp ι₂ = aeval rem := by apply MvPolynomial.algHom_ext; intro r; simp [ι₂]
      exact (DFunLike.congr_fun hcomp a).symm.trans (this.trans (DFunLike.congr_fun hcomp b))))
  letI : Algebra (MvPolynomial (Fin m) S₁) A₁ := ι₁.toRingHom.toAlgebra
  letI : Algebra (MvPolynomial (Fin m) S₂) A₂ := ι₂.toRingHom.toAlgebra
  haveI : FaithfulSMul (MvPolynomial (Fin m) S₁) A₁ := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj₁
  haveI : FaithfulSMul (MvPolynomial (Fin m) S₂) A₂ := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj₂
  have hfrac (S : Type) [Field S] [Algebra S L'] (ι : MvPolynomial (Fin m) S →ₐ[S] IntermediateField.adjoin S (Set.range rem))
      (hι : ∀ r, (ι (X r)).val = rem r) (hinj : Function.Injective ι.toRingHom) :
      ∀ z : IntermediateField.adjoin S (Set.range rem),
        ∃ p q : MvPolynomial (Fin m) S, q ≠ 0 ∧ z.val = (ι p).val / (ι q).val := by
    have hmain : ∀ z ∈ IntermediateField.adjoin S (Set.range rem),
        ∃ p q : MvPolynomial (Fin m) S, q ≠ 0 ∧ z = (ι p).val / (ι q).val := fun z hz =>
      IntermediateField.adjoin_induction _
        (fun x ⟨r, hr⟩ => ⟨X r, 1, one_ne_zero, by simp [hι, hr]⟩)
        (fun c => ⟨C c, 1, one_ne_zero, by simp⟩)
        (fun x y _ _ ⟨p1, q1, hq1, hx⟩ ⟨p2, q2, hq2, hy⟩ =>
          ⟨p1 * q2 + p2 * q1, q1 * q2, mul_ne_zero hq1 hq2, by
            have hq1' : (ι q1).val ≠ 0 := fun h0 => hq1 (hinj (by change ι q1 = ι 0; rw [map_zero]; exact Subtype.ext h0))
            have hq2' : (ι q2).val ≠ 0 := fun h0 => hq2 (hinj (by change ι q2 = ι 0; rw [map_zero]; exact Subtype.ext h0))
            rw [hx, hy]; field_simp [hq1', hq2']; simp only [map_add, map_mul, IntermediateField.coe_add, IntermediateField.coe_mul]; ring⟩)
        (fun x _ ⟨p, q, hq, hx⟩ => by
          by_cases hp : p = 0
          · exact ⟨0, 1, one_ne_zero, by rw [hx, hp]; simp⟩
          · exact ⟨q, p, hp, by rw [hx]; simp [inv_div]⟩)
        (fun x y _ _ ⟨p1, q1, hq1, hx⟩ ⟨p2, q2, hq2, hy⟩ =>
          ⟨p1 * p2, q1 * q2, mul_ne_zero hq1 hq2, by
            rw [hx, hy]; simp only [map_mul, IntermediateField.coe_mul]; ring⟩) hz
    exact fun ⟨z, hz⟩ => hmain z hz
  haveI : IsFractionRing (MvPolynomial (Fin m) S₁) A₁ :=
    IsFractionRing.of_field (MvPolynomial (Fin m) S₁) A₁ fun z => by
      obtain ⟨p, q, hq, hz⟩ := hfrac S₁ ι₁ (fun r => by simp [ι₁]) hinj₁ z
      exact ⟨p, q, Subtype.ext hz⟩
  haveI : IsFractionRing (MvPolynomial (Fin m) S₂) A₂ :=
    IsFractionRing.of_field (MvPolynomial (Fin m) S₂) A₂ fun z => by
      obtain ⟨p, q, hq, hz⟩ := hfrac S₂ ι₂ (fun r => by simp [ι₂]) hinj₂ z
      exact ⟨p, q, Subtype.ext hz⟩
  let eM : MvPolynomial (Fin m) S₁ ≃+* MvPolynomial (Fin m) S₂ := MvPolynomial.mapEquiv (Fin m) φ
  let eF : A₁ ≃+* A₂ := IsLocalization.ringEquivOfRingEquiv A₁ A₂ eM (MulEquivClass.map_nonZeroDivisors eM)
  refine ⟨eF, fun c => ?_, fun r => ?_⟩
  · have h := IsLocalization.ringEquivOfRingEquiv_eq (S := A₁) (Q := A₂) (j := eM)
      (MulEquivClass.map_nonZeroDivisors eM) (C c)
    change eF (ι₁ (C c)) = ι₂ (eM (C c)) at h
    have h1 : ι₁ (C c) = algebraMap S₁ A₁ c := by simp [ι₁]
    have h2 : ι₂ (eM (C c)) = algebraMap S₂ A₂ (φ c) := by simp [eM, ι₂]
    rwa [h1, h2] at h
  · have h := IsLocalization.ringEquivOfRingEquiv_eq (S := A₁) (Q := A₂) (j := eM)
      (MulEquivClass.map_nonZeroDivisors eM) (X r)
    change eF (ι₁ (X r)) = ι₂ (eM (X r)) at h
    have h1 : ι₁ (X r) = ⟨rem r, IntermediateField.subset_adjoin S₁ _ ⟨r, rfl⟩⟩ := by simp [ι₁]
    have h2 : ι₂ (eM (X r)) = ⟨rem r, IntermediateField.subset_adjoin S₂ _ ⟨r, rfl⟩⟩ := by simp [eM, ι₂]
    rwa [h1, h2] at h


end Conjectures.CenterManuscripts.NodeAlg
