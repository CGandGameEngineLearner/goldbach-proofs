import Mathlib
import Conjectures.CenterManuscripts.NodeFixedSectionProjection.RationalDivisor

noncomputable section

namespace Conjectures.CenterManuscripts.NodeAlg

open MvPolynomial IntermediateField Module Curve WithZero

/-- A smooth short Weierstrass curve over an algebraically closed char-0 field has a unique
place at infinity, with `ord u = -2`, `ord v = -3`, and `ord (u / v) = 1`. -/
lemma short_weierstrass_unique_place_inf {L F : Type} [Field L] [IsAlgClosed L] [CharZero L]
    [Field F] [Algebra L F] [IsFunctionField L F] (A B : L)
    (hdisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (u v : F)
    (huv : v ^ 2 = u ^ 3 + algebraMap L F A * u + algebraMap L F B)
    (htr_u : Transcendental L u)
    (hf_irr : Irreducible (X 1 ^ 2 - (X 0 ^ 3 + C A * X 0 + C B) : MvPolynomial (Fin 2) L))
    (htop : L⟮u, v⟯ = ⊤) :
    ∃ O : Place L F,
      (∀ P : Place L F, 1 < P.1 u ↔ P = O) ∧
      O.ord u = -2 ∧ O.ord v = -3 ∧ O.ord (u / v) = 1 := by
  classical
  let f : MvPolynomial (Fin 2) L := X 1 ^ 2 - (X 0 ^ 3 + C A * X 0 + C B)
  have hf_deg : f.degreeOf 1 = 2 := by
    have h1 : (X 1 ^ 2 : MvPolynomial (Fin 2) L).degreeOf 1 = 2 := by
      rw [X_pow_eq_monomial, degreeOf_monomial_eq _ _ one_ne_zero, Finsupp.single_eq_same]
    have h2 : (X 0 ^ 3 + C A * X 0 + C B : MvPolynomial (Fin 2) L).degreeOf 1 = 0 := by
      refine Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le ?_ ?_))
      · exact (degreeOf_add_le _ _ _).trans (max_le
          (degreeOf_X_pow_of_ne 3 (by decide)).le
          ((degreeOf_C_mul_le _ _ _).trans (degreeOf_X_of_ne (by decide)).le))
      · simp [degreeOf_C]
    have hle : f.degreeOf 1 ≤ 2 := (degreeOf_sub_le _ _ _).trans (max_le h1.le (by omega))
    let m : Fin 2 →₀ ℕ := Finsupp.single 1 2
    have hc : f.coeff m = 1 := by
      simp [f, m, X_pow_eq_monomial, coeff_monomial, coeff_C_mul, coeff_X,
        show Finsupp.single (0 : Fin 2) 3 ≠ Finsupp.single (1 : Fin 2) 2 from
          fun he => by simpa using congrArg (fun g => g 0) he,
        show Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 2 from
          fun he => by simpa using congrArg (fun g => g 0) he,
        show (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (1 : Fin 2) 2 from
          fun he => by simpa using congrArg (fun g => g 1) he]
    have hge : 2 ≤ f.degreeOf 1 := by
      simpa [m] using le_degreeOf_of_mem_support 1
        (MvPolynomial.mem_support_iff (p := f) (m := m) |>.mpr (by rw [hc]; exact one_ne_zero))
    omega
  have hm_f : IsPlaneModel f u v :=
    ⟨⟨hf_irr, htr_u, by simp [f, map_sub, map_add, map_mul, map_pow, aeval_X]; linear_combination huv⟩, htop⟩
  have hfin2 : Module.finrank L⟮u⟯ F = 2 := hm_f.finrank_eq_degreeOf.trans hf_deg
  have hv_ne : v ≠ 0 := by
    intro h0; rw [h0, zero_pow (by decide : 2 ≠ 0)] at huv
    exact htr_u ⟨Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B,
      fun hq => by
        have := congrArg (fun p : Polynomial L => p.coeff 3) hq
        simp [Polynomial.coeff_X_pow] at this,
      by simpa [map_add, map_mul, map_pow] using huv.symm⟩
  have hord_at : ∀ P : Place L F, 1 < P.1 u → P.ord u = -2 ∧ P.ord v = -3 := by
    intro P hreg_u
    have hu_neg : P.ord u < 0 := by
      by_contra h0; exact hreg_u.not_ge (P.valuation_le_one_iff.mpr (not_lt.mp h0))
    have hu_ne : u ≠ 0 := fun h0 => by simp [h0] at hu_neg
    have hlt1 : P.1 (algebraMap L F A * u) < P.1 (u ^ 3) := by
      rw [map_mul, map_pow]
      by_cases hA : A = 0
      · simp [hA]; exact pow_pos (zero_lt_iff.mpr ((map_ne_zero P.1).mpr hu_ne)) 3
      · rw [P.2.2 A hA, one_mul]
        simpa [pow_one] using pow_lt_pow_right₀ hreg_u (by decide : 1 < 3)
    have hlt2 : P.1 (algebraMap L F B) < P.1 (u ^ 3) :=
      (P.algebraMap_mem_ring B).trans_lt ((one_lt_pow₀ hreg_u (by decide : 3 ≠ 0)).trans_eq (map_pow _ _ _).symm)
    have hval_eq : P.1 (v ^ 2) = P.1 (u ^ 3) := by
      rw [huv, P.1.map_add_eq_of_lt_left (by rwa [P.1.map_add_eq_of_lt_left hlt1]),
        P.1.map_add_eq_of_lt_left hlt1]
    have hord_rel : 2 * P.ord v = 3 * P.ord u := by
      have h1 := congrArg WithZero.log hval_eq
      rw [map_pow, map_pow, ← WithZero.exp_log ((map_ne_zero P.1).mpr hv_ne),
        ← WithZero.exp_log ((map_ne_zero P.1).mpr hu_ne),
        ← exp_nsmul, ← exp_nsmul, log_exp, log_exp] at h1
      have h1' : 2 * (P.1 v).log = 3 * (P.1 u).log := by simpa [nsmul_eq_mul] using h1
      have hvo : P.ord v = -(P.1 v).log := rfl
      have huo : P.ord u = -(P.1 u).log := rfl
      omega
    have hdeg_le : -P.ord u ≤ 2 := by
      have hmem : P ∈ (poles L u).support := by simp [poles_apply, hu_neg]
      have hle : (poles L u) P ≤ (poles L u).deg := by
        change (poles L u) P ≤ ∑ Q ∈ (poles L u).support, (poles L u) Q * (Q.deg : ℤ)
        refine le_trans ?_ (Finset.single_le_sum (f := fun Q : Place L F => (poles L u) Q * (Q.deg : ℤ))
          (fun Q _ => mul_nonneg (by simp [poles_apply]) (Int.natCast_nonneg _)) hmem)
        simp [P.deg_eq_one]
      rw [Curve.deg_poles_eq_finrank, hfin2] at hle
      simp [poles_apply] at hle; omega
    exact ⟨by omega, by omega⟩
  obtain ⟨O, hO_lt⟩ := exists_one_lt_valuation_of_transcendental htr_u
  have ⟨hOu, hOv⟩ := hord_at O hO_lt
  refine ⟨O, fun P => ⟨fun hP => ?_, fun h => h ▸ hO_lt⟩, hOu, hOv, ?_⟩
  · by_contra hne
    have ⟨hPu, _⟩ := hord_at P hP
    have hOm : O ∈ (poles L u).support := by simp [poles_apply, hOu]
    have hPm : P ∈ (poles L u).support := by simp [poles_apply, hPu]
    have hsub : ({O, P} : Finset (Place L F)) ⊆ (poles L u).support := by
      intro Q hQ; rcases Finset.mem_insert.mp hQ with rfl | hQ'
      · exact hOm
      · exact (Finset.mem_singleton.mp hQ') ▸ hPm
    have hsum : (2 : ℤ) + 2 ≤ (poles L u).deg := by
      change (2 : ℤ) + 2 ≤ ∑ Q ∈ (poles L u).support, (poles L u) Q * (Q.deg : ℤ)
      calc (2 : ℤ) + 2 = ∑ Q ∈ ({O, P} : Finset (Place L F)), (poles L u) Q * (Q.deg : ℤ) := by
            rw [Finset.sum_pair (Ne.symm hne)]; simp [poles_apply, hOu, hPu, Place.deg_eq_one]
        _ ≤ ∑ Q ∈ (poles L u).support, (poles L u) Q * (Q.deg : ℤ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun Q _ _ =>
              mul_nonneg (by simp [poles_apply]) (Int.natCast_nonneg _)
    rw [Curve.deg_poles_eq_finrank, hfin2] at hsum; norm_num at hsum
  · have hu_ne : u ≠ 0 := fun h0 => by simp [h0] at hOu
    change O.1.ord (u / v) = 1
    rw [O.1.ord_div hu_ne hv_ne]
    change O.ord u - O.ord v = 1; omega

open Classical in
/-- Divisor and Riemann-Roch transfer step for `base_change_LD`. -/
private lemma base_change_divisor_step {L' E_K E_L : Type} [Field L'] [Algebra K L']
    [IsAlgClosed L'] [Field E_K] [Algebra K E_K] [IsFunctionField K E_K]
    [Field E_L] [Algebra L' E_L] [Algebra E_K E_L] [IsFunctionField L' E_L]
    (hExtL : IsConstantExtension K E_K L' E_L) (hgenL : genus L' E_L = 1)
    {n : ℕ} (hn3 : 3 ≤ n) {x₀K x₁K : E_K} {S_B : Finset (Place K E_K)} {g : Fin n → E_K}
    (hD_deg :
      let H_inf : Divisor K E_K :=
        ∑ᶠ P : Place K E_K, Finsupp.single P (max (0 : ℤ) (max (-P.ord x₀K) (-P.ord x₁K)))
      (H_inf + ∑ P ∈ S_B, Finsupp.single P 1).deg = (n : ℤ))
    (hD_span :
      let H_inf : Divisor K E_K :=
        ∑ᶠ P : Place K E_K, Finsupp.single P (max (0 : ℤ) (max (-P.ord x₀K) (-P.ord x₁K)))
      Submodule.span K (Set.range g) = (H_inf + ∑ P ∈ S_B, Finsupp.single P 1).sections)
    (hg_li : LinearIndependent K g)
    (liftPlace : Place K E_K → Place L' E_L)
    (hlp_comap : ∀ Q : Place K E_K, (liftPlace Q).ring.comap (algebraMap E_K E_L) = Q.ring)
    (hlp_ord : ∀ Q : Place K E_K, ∀ z : E_K, (liftPlace Q).ord (algebraMap E_K E_L z) = Q.ord z)
    (hlp_inj : Function.Injective liftPlace)
    (hcover : ∀ P : Place L' E_L,
      P.ring.comap (algebraMap E_K E_L) = ⊤ ∨ ∃ Q : Place K E_K, P = liftPlace Q) :
    let j := algebraMap E_K E_L
    let H_infK : Divisor K E_K :=
      ∑ᶠ P : Place K E_K, Finsupp.single P (max (0 : ℤ) (max (-P.ord x₀K) (-P.ord x₁K)))
    let D_K : Divisor K E_K := H_infK + ∑ P ∈ S_B, Finsupp.single P 1
    let H_infL : Divisor L' E_L :=
      ∑ᶠ P : Place L' E_L, Finsupp.single P (max (0 : ℤ) (max (-P.ord (j x₀K)) (-P.ord (j x₁K))))
    let D_L : Divisor L' E_L := H_infL + ∑ P ∈ S_B.image liftPlace, Finsupp.single P 1
    (∀ Q : Place K E_K, D_L (liftPlace Q) = D_K Q) ∧
    (∀ P : Place L' E_L, P ∈ D_L.support ↔ ∃ Q ∈ D_K.support, P = liftPlace Q) ∧
    D_L.deg = (n : ℤ) ∧
    LinearIndependent L' (fun i => j (g i)) ∧
    Submodule.span L' (Set.range fun i => j (g i)) = D_L.sections := by
  classical
  intro j H_infK D_K H_infL D_L
  let S_infK : Finset (Place K E_K) := (poles K x₀K).support ∪ (poles K x₁K).support
  let S_infL : Finset (Place L' E_L) := (poles L' (j x₀K)).support ∪ (poles L' (j x₁K)).support
  have hH_applyK (Q : Place K E_K) : H_infK Q = max (0 : ℤ) (max (-Q.ord x₀K) (-Q.ord x₁K)) := by
    dsimp only [H_infK]
    rw [finsum_eq_sum_of_support_subset _ (s := S_infK) (by
      intro R hR; rw [Function.mem_support] at hR; by_contra hn; apply hR
      have a0 : 0 ≤ R.ord x₀K := by
        by_contra hl; apply hn; refine Finset.mem_union_left _ ?_
        rw [Finsupp.mem_support_iff, poles_apply]; omega
      have a1 : 0 ≤ R.ord x₁K := by
        by_contra hl; apply hn; refine Finset.mem_union_right _ ?_
        rw [Finsupp.mem_support_iff, poles_apply]; omega
      simp [a0, a1])]
    rw [show (∑ x ∈ S_infK, Finsupp.single x (max (0 : ℤ) (max (-x.ord x₀K) (-x.ord x₁K)))) Q =
      ∑ x ∈ S_infK, (Finsupp.single x (max (0 : ℤ) (max (-x.ord x₀K) (-x.ord x₁K)))) Q from
      map_sum (Finsupp.applyAddHom Q) _ _]
    by_cases hQ : Q ∈ S_infK
    · rw [Finset.sum_eq_single Q (fun R _ hRQ => Finsupp.single_eq_of_ne hRQ.symm)
        (fun hn => (hn hQ).elim), Finsupp.single_eq_same]
    · rw [Finset.sum_eq_zero (fun R hR =>
        Finsupp.single_eq_of_ne (show Q ≠ R from fun he => hQ (he ▸ hR)))]
      have a0 : 0 ≤ Q.ord x₀K := by
        by_contra hl; apply hQ; refine Finset.mem_union_left _ ?_
        rw [Finsupp.mem_support_iff, poles_apply]; omega
      have a1 : 0 ≤ Q.ord x₁K := by
        by_contra hl; apply hQ; refine Finset.mem_union_right _ ?_
        rw [Finsupp.mem_support_iff, poles_apply]; omega
      symm; simp [a0, a1]
  have hH_applyL (P : Place L' E_L) : H_infL P = max (0 : ℤ) (max (-P.ord (j x₀K)) (-P.ord (j x₁K))) := by
    dsimp only [H_infL]
    rw [finsum_eq_sum_of_support_subset _ (s := S_infL) (by
      intro R hR; rw [Function.mem_support] at hR; by_contra hn; apply hR
      have a0 : 0 ≤ R.ord (j x₀K) := by
        by_contra hl; apply hn; refine Finset.mem_union_left _ ?_
        rw [Finsupp.mem_support_iff, poles_apply]; omega
      have a1 : 0 ≤ R.ord (j x₁K) := by
        by_contra hl; apply hn; refine Finset.mem_union_right _ ?_
        rw [Finsupp.mem_support_iff, poles_apply]; omega
      simp [a0, a1])]
    rw [show (∑ x ∈ S_infL, Finsupp.single x (max (0 : ℤ) (max (-x.ord (j x₀K)) (-x.ord (j x₁K))))) P =
      ∑ x ∈ S_infL, (Finsupp.single x (max (0 : ℤ) (max (-x.ord (j x₀K)) (-x.ord (j x₁K))))) P from
      map_sum (Finsupp.applyAddHom P) _ _]
    by_cases hP : P ∈ S_infL
    · rw [Finset.sum_eq_single P (fun R _ hRP => Finsupp.single_eq_of_ne hRP.symm)
        (fun hn => (hn hP).elim), Finsupp.single_eq_same]
    · rw [Finset.sum_eq_zero (fun R hR =>
        Finsupp.single_eq_of_ne (show P ≠ R from fun he => hP (he ▸ hR)))]
      have a0 : 0 ≤ P.ord (j x₀K) := by
        by_contra hl; apply hP; refine Finset.mem_union_left _ ?_
        rw [Finsupp.mem_support_iff, poles_apply]; omega
      have a1 : 0 ≤ P.ord (j x₁K) := by
        by_contra hl; apply hP; refine Finset.mem_union_right _ ?_
        rw [Finsupp.mem_support_iff, poles_apply]; omega
      symm; simp [a0, a1]
  have hord_top : ∀ (P : Place L' E_L), P.ring.comap j = ⊤ → ∀ z : E_K, 0 ≤ P.ord (j z) := by
    intro P htop' z
    apply P.valuation_le_one_iff.mp
    have : z ∈ P.ring.comap j := by rw [htop']; trivial
    exact this
  have hDL_apply_lp (Q : Place K E_K) : D_L (liftPlace Q) = D_K Q := by
    simp only [D_L, D_K, Finsupp.coe_add, Pi.add_apply, hH_applyL, hH_applyK,
      show ∀ z : E_K, (liftPlace Q).ord (j z) = Q.ord z from hlp_ord Q]
    congr 1
    rw [show (∑ P ∈ S_B.image liftPlace, Finsupp.single P (1 : ℤ)) (liftPlace Q) =
      ∑ P ∈ S_B.image liftPlace, (Finsupp.single P (1 : ℤ)) (liftPlace Q) from
      map_sum (Finsupp.applyAddHom (liftPlace Q)) _ _,
      show (∑ P ∈ S_B, Finsupp.single P (1 : ℤ)) Q =
      ∑ P ∈ S_B, (Finsupp.single P (1 : ℤ)) Q from map_sum (Finsupp.applyAddHom Q) _ _]
    by_cases hQ : Q ∈ S_B
    · rw [Finset.sum_eq_single (liftPlace Q) (fun P _ hne => Finsupp.single_eq_of_ne hne.symm)
        (fun hn => (hn (Finset.mem_image_of_mem _ hQ)).elim),
        Finset.sum_eq_single Q (fun P _ hne => Finsupp.single_eq_of_ne hne.symm) (fun hn => (hn hQ).elim),
        Finsupp.single_eq_same, Finsupp.single_eq_same]
    · rw [Finset.sum_eq_zero fun P hP => by
          obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hP
          exact Finsupp.single_eq_of_ne (show liftPlace Q ≠ liftPlace R from fun he => hQ (hlp_inj he ▸ hR)),
        Finset.sum_eq_zero fun P hP =>
          Finsupp.single_eq_of_ne (show Q ≠ P from fun he => hQ (he ▸ hP))]
  have hDL_supp : ∀ P : Place L' E_L, P ∈ D_L.support ↔ ∃ Q ∈ D_K.support, P = liftPlace Q := by
    intro P
    rcases hcover P with htop' | ⟨Q, rfl⟩
    · have h0 : D_L P = 0 := by
        simp only [D_L, Finsupp.coe_add, Pi.add_apply, hH_applyL]
        have a0 := hord_top P htop' x₀K
        have a1 := hord_top P htop' x₁K
        have hnotB : P ∉ S_B.image liftPlace := by
          intro hmem; obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hmem
          exact Q.ring_ne_top (by rw [← hlp_comap Q, htop'])
        rw [show (∑ R ∈ S_B.image liftPlace, Finsupp.single R (1 : ℤ)) P =
          ∑ R ∈ S_B.image liftPlace, (Finsupp.single R (1 : ℤ)) P from
          map_sum (Finsupp.applyAddHom P) _ _,
          Finset.sum_eq_zero fun R hR =>
            Finsupp.single_eq_of_ne (show P ≠ R from fun he => hnotB (he ▸ hR))]
        simp [a0, a1]
      constructor
      · intro hm; exact (Finsupp.mem_support_iff.mp hm h0).elim
      · rintro ⟨Q, _, rfl⟩; exact (Q.ring_ne_top (by rw [← hlp_comap Q, htop'])).elim
    · simp only [Finsupp.mem_support_iff, hDL_apply_lp]
      exact ⟨fun hne => ⟨Q, hne, rfl⟩, fun ⟨Q', hQ', heq⟩ => hlp_inj heq ▸ hQ'⟩
  have hDL_deg : D_L.deg = (n : ℤ) := by
    change ∑ P ∈ D_L.support, D_L P * (P.deg : ℤ) = (n : ℤ)
    rw [show D_L.support = D_K.support.image liftPlace by
      ext P; simp only [Finset.mem_image, hDL_supp]; tauto,
      Finset.sum_image (fun _ _ _ _ h => hlp_inj h)]
    have hK : D_K.deg = ∑ Q ∈ D_K.support, D_K Q * (Q.deg : ℤ) := rfl
    rw [← hD_deg, hK]
    refine Finset.sum_congr rfl fun Q _ => by rw [hDL_apply_lp, Place.deg_eq_one, Place.deg_eq_one]
  have hDL_ell : D_L.ell = n := by
    have h := Divisor.ell_eq_deg_add_one_sub_genus_of_le_deg (D := D_L) (by rw [hDL_deg, hgenL]; omega)
    rw [hDL_deg, hgenL] at h; omega
  have hgL_mem : ∀ i : Fin n, j (g i) ∈ D_L.sections := by
    intro i P
    have hgi : g i ∈ D_K.sections := hD_span ▸ Submodule.subset_span ⟨i, rfl⟩
    rcases hcover P with htop' | ⟨Q, rfl⟩
    · have hDP : 0 ≤ D_L P := by
        simp only [D_L, Finsupp.coe_add, Pi.add_apply, hH_applyL]
        have h1 : 0 ≤ max (0 : ℤ) (max (-P.ord (j x₀K)) (-P.ord (j x₁K))) := by omega
        have h2 : 0 ≤ (∑ R ∈ S_B.image liftPlace, Finsupp.single R (1 : ℤ)) P := by
          rw [show (∑ R ∈ S_B.image liftPlace, Finsupp.single R (1 : ℤ)) P =
            ∑ R ∈ S_B.image liftPlace, (Finsupp.single R (1 : ℤ)) P from
            map_sum (Finsupp.applyAddHom P) _ _]
          exact Finset.sum_nonneg fun R _ => by by_cases hRP : R = P <;> simp [hRP]
        omega
      exact (show P.1 (j (g i)) ≤ 1 from by
        change g i ∈ P.ring.comap j; rw [htop']; trivial).trans
        (by rw [← exp_zero, exp_le_exp]; exact hDP)
    · rw [hDL_apply_lp]
      by_cases h0 : g i = 0
      · simp [h0]
      · have hQ := hgi Q
        rw [← WithZero.exp_log ((map_ne_zero Q.1).mpr h0), exp_le_exp] at hQ
        rw [← WithZero.exp_log ((map_ne_zero (liftPlace Q).1).mpr ((map_ne_zero_iff _ j.injective).mpr h0)),
          exp_le_exp]
        have ho1 : (liftPlace Q).ord (j (g i)) = -((liftPlace Q).1 (j (g i))).log := rfl
        have ho2 : Q.ord (g i) = -(Q.1 (g i)).log := rfl
        have heq : (liftPlace Q).ord (j (g i)) = Q.ord (g i) := hlp_ord Q (g i)
        rw [ho1, ho2] at heq; omega
  have hgL_li : LinearIndependent L' (fun i : Fin n => j (g i)) :=
    hExtL.linearIndependent hg_li
  have hgL_span : Submodule.span L' (Set.range fun i : Fin n => j (g i)) = D_L.sections := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hgL_mem i
    · rw [finrank_span_eq_card hgL_li, Fintype.card_fin]; exact hDL_ell.symm
  exact ⟨hDL_apply_lp, hDL_supp, hDL_deg, hgL_li, hgL_span⟩

open Classical in
/-- Constant base change of a genus-1 curve from `K` to any algebraically closed field `L'`
extending `K`: every place `Q` of `E_K` extends uniquely to a place `liftPlace Q` of `E_L`
with ramification index `1`, `genus L' E_L = 1`, and the `K`-basis `g` of `D_K.sections`
remains an `L'`-basis of `D_L.sections`. -/
lemma base_change_LD {L' E_K E_L : Type} [Field L'] [Algebra K L'] [IsAlgClosed L']
    [Field E_K] [Algebra K E_K] [IsFunctionField K E_K]
    [Field E_L] [Algebra L' E_L] [Algebra E_K E_L] [IsFunctionField L' E_L]
    (hExtL : IsConstantExtension K E_K L' E_L) (hgenK : genus K E_K = 1)
    {n : ℕ} (hn3 : 3 ≤ n)
    {x₀K x₁K : E_K} {S_B : Finset (Place K E_K)} {g : Fin n → E_K}
    (hD_deg :
      let H_inf : Divisor K E_K :=
        ∑ᶠ P : Place K E_K, Finsupp.single P (max (0 : ℤ) (max (-P.ord x₀K) (-P.ord x₁K)))
      (H_inf + ∑ P ∈ S_B, Finsupp.single P 1).deg = (n : ℤ))
    (hD_span :
      let H_inf : Divisor K E_K :=
        ∑ᶠ P : Place K E_K, Finsupp.single P (max (0 : ℤ) (max (-P.ord x₀K) (-P.ord x₁K)))
      Submodule.span K (Set.range g) = (H_inf + ∑ P ∈ S_B, Finsupp.single P 1).sections)
    (hg_li : LinearIndependent K g)
    (hSB_fin : ∀ Q ∈ S_B, Q.1 x₀K ≤ 1 ∧ Q.1 x₁K ≤ 1) :
    let j := algebraMap E_K E_L
    let H_infK : Divisor K E_K :=
      ∑ᶠ P : Place K E_K, Finsupp.single P (max (0 : ℤ) (max (-P.ord x₀K) (-P.ord x₁K)))
    let D_K : Divisor K E_K := H_infK + ∑ P ∈ S_B, Finsupp.single P 1
    let H_infL : Divisor L' E_L :=
      ∑ᶠ P : Place L' E_L, Finsupp.single P (max (0 : ℤ) (max (-P.ord (j x₀K)) (-P.ord (j x₁K))))
    ∃ liftPlace : Place K E_K → Place L' E_L,
      genus L' E_L = 1 ∧
      Function.Injective liftPlace ∧
      (∀ Q : Place K E_K, ∀ z : E_K, (liftPlace Q).ord (j z) = Q.ord z) ∧
      (∀ Q : Place K E_K, ∀ z : E_K, Q.1 z ≤ 1 →
        (liftPlace Q).1 (j z) ≤ 1 ∧ (liftPlace Q).value (j z) = algebraMap K L' (Q.value z)) ∧
      (∀ Q : Place K E_K, (liftPlace Q).ring.comap j = Q.ring) ∧
      (∀ P : Place L' E_L, P.ring.comap j = ⊤ ∨ ∃ Q : Place K E_K, P = liftPlace Q) ∧
      (let D_L : Divisor L' E_L := H_infL + ∑ P ∈ S_B.image liftPlace, Finsupp.single P 1
       (∀ Q : Place K E_K, D_L (liftPlace Q) = D_K Q) ∧
       (∀ P : Place L' E_L, P ∈ D_L.support ↔ ∃ Q ∈ D_K.support, P = liftPlace Q) ∧
       D_L.deg = (n : ℤ) ∧
       LinearIndependent L' (fun i => j (g i)) ∧
       Submodule.span L' (Set.range fun i => j (g i)) = D_L.sections) := by
  classical
  haveI : CharZero L' := Algebra.charZero_of_charZero K L'
  intro j H_infK D_K H_infL
  -- Realize E_K via a short Weierstrass equation v^2 = u^3 + A*u + B over K.
  obtain ⟨A, B, hdisc, ⟨eE⟩⟩ := exists_elliptic_of_genus_one hgenK
  let Es : WeierstrassCurve K := ⟨0, 0, 0, A, B⟩
  have hΔ : Es.Δ ≠ 0 := by
    have : Es.Δ = -16 * (4 * A ^ 3 + 27 * B ^ 2) := by
      simp [Es, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
    rw [this]; exact mul_ne_zero (by norm_num) hdisc
  haveI : Es.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  let uK : E_K := eE.symm (algebraMap Es.toAffine.CoordinateRing _
    (algebraMap (Polynomial K) _ Polynomial.X))
  let vK : E_K := eE.symm (algebraMap Es.toAffine.CoordinateRing _
    (AdjoinRoot.root Es.toAffine.polynomial))
  have huvK : vK ^ 2 = uK ^ 3 + algebraMap K E_K A * uK + algebraMap K E_K B := by
    apply eE.injective
    have hr := AdjoinRoot.mk_self (f := Es.toAffine.polynomial)
    change AdjoinRoot.mk Es.toAffine.polynomial
      (Polynomial.X ^ 2 + Polynomial.C (Polynomial.C (0 : K) * Polynomial.X + Polynomial.C 0) *
        Polynomial.X - Polynomial.C (Polynomial.X ^ 3 + Polynomial.C 0 * Polynomial.X ^ 2 +
        Polynomial.C A * Polynomial.X + Polynomial.C B)) = 0 at hr
    rw [map_sub, map_add, map_pow, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C] at hr
    have hr' := congrArg (algebraMap Es.toAffine.CoordinateRing Es.toAffine.FunctionField) hr
    simp only [map_sub, map_add, map_mul, map_pow, map_zero, zero_mul, add_zero] at hr'
    simpa [uK, vK, map_add, map_mul, map_pow, eE.commutes,
      show ∀ c : K, algebraMap Es.toAffine.CoordinateRing Es.toAffine.FunctionField
        (AdjoinRoot.of Es.toAffine.polynomial (Polynomial.C c)) = algebraMap K _ c from
          fun c => by rfl] using sub_eq_zero.mp hr'
  have htr_uK : Transcendental K uK := by
    intro ⟨p, hp0, hp⟩
    apply hp0
    have hp' := congrArg eE hp
    rw [map_zero] at hp'
    have h1 : ∀ r : Polynomial K, eE (Polynomial.aeval uK r) =
        algebraMap Es.toAffine.CoordinateRing Es.toAffine.FunctionField
          (algebraMap (Polynomial K) _ r) := by
      intro r; induction r using Polynomial.induction_on' with
      | add a b ha hb => simp [map_add, ha, hb]
      | monomial k c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        simp [map_mul, map_pow, uK, eE.commutes]; rfl
    exact FaithfulSMul.algebraMap_injective (Polynomial K) Es.toAffine.CoordinateRing
      (IsFractionRing.injective Es.toAffine.CoordinateRing Es.toAffine.FunctionField
        ((h1 p).symm.trans hp' |>.trans (by simp)))
  have htopK : K⟮uK, vK⟯ = ⊤ := by
    have htopE : K⟮eE uK, eE vK⟯ = ⊤ := by
      apply top_unique; intro z _
      obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := Es.toAffine.CoordinateRing) z
      have hpoly : ∀ r : Polynomial K,
          algebraMap Es.toAffine.CoordinateRing Es.toAffine.FunctionField
            (algebraMap (Polynomial K) _ r) ∈ K⟮eE uK, eE vK⟯ := by
        intro r; induction r using Polynomial.induction_on' with
        | add r s hr hs => simp only [map_add]; exact (K⟮eE uK, eE vK⟯).add_mem hr hs
        | monomial k c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp only [map_mul, map_pow]
          exact (K⟮eE uK, eE vK⟯).mul_mem (IntermediateField.algebraMap_mem _ _)
            (pow_mem (by
              have : algebraMap Es.toAffine.CoordinateRing _
                (algebraMap (Polynomial K) _ Polynomial.X) = eE uK := by simp [uK]
              rw [this]; exact subset_adjoin K _ (Or.inl rfl)) k)
      have hmem : ∀ c : Es.toAffine.CoordinateRing,
          algebraMap Es.toAffine.CoordinateRing Es.toAffine.FunctionField c ∈ K⟮eE uK, eE vK⟯ := by
        intro c; refine AdjoinRoot.induction_on (f := Es.toAffine.polynomial) c fun q => ?_
        induction q using Polynomial.induction_on' with
        | add r s hr hs => simp only [map_add] at hr hs ⊢; exact (K⟮eE uK, eE vK⟯).add_mem hr hs
        | monomial k r =>
          have hk : algebraMap Es.toAffine.CoordinateRing Es.toAffine.FunctionField
              (AdjoinRoot.mk Es.toAffine.polynomial (Polynomial.monomial k r)) =
              algebraMap Es.toAffine.CoordinateRing Es.toAffine.FunctionField
                (algebraMap (Polynomial K) _ r) * (eE vK) ^ k := by
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
              AdjoinRoot.mk_C, AdjoinRoot.mk_X, map_mul, map_pow]
            have hv_eq : algebraMap Es.toAffine.CoordinateRing Es.toAffine.FunctionField
                (AdjoinRoot.root Es.toAffine.polynomial) = eE vK := (eE.apply_symm_apply _).symm
            rw [hv_eq]
            rfl
          rw [hk]
          exact (K⟮eE uK, eE vK⟯).mul_mem (hpoly r)
            (pow_mem (subset_adjoin K _ (Or.inr rfl)) k)
      exact (K⟮eE uK, eE vK⟯).div_mem (hmem a) (hmem b)
    apply top_unique; intro z _
    have hz : eE z ∈ K⟮eE uK, eE vK⟯ := by rw [htopE]; trivial
    have hsub : K⟮eE uK, eE vK⟯ ≤ IntermediateField.map eE.toAlgHom K⟮uK, vK⟯ := by
      rw [adjoin_le_iff]; rintro w (rfl | rfl)
      · exact ⟨uK, subset_adjoin K _ (Or.inl rfl), rfl⟩
      · exact ⟨vK, subset_adjoin K _ (Or.inr rfl), rfl⟩
    obtain ⟨w, hw, hwe⟩ := hsub hz
    exact eE.injective hwe ▸ hw
  let AL : L' := algebraMap K L' A
  let BL : L' := algebraMap K L' B
  let uL : E_L := j uK
  let vL : E_L := j vK
  have hdiscL : 4 * AL ^ 3 + 27 * BL ^ 2 ≠ 0 := by
    have : 4 * AL ^ 3 + 27 * BL ^ 2 = algebraMap K L' (4 * A ^ 3 + 27 * B ^ 2) := by
      simp [AL, BL, map_add, map_mul, map_pow, map_ofNat]
    rw [this]; exact (map_ne_zero_iff _ (algebraMap K L').injective).mpr hdisc
  have huvL : vL ^ 2 = uL ^ 3 + algebraMap L' E_L AL * uL + algebraMap L' E_L BL := by
    have := congrArg j huvK
    simpa [uL, vL, AL, BL, map_add, map_mul, map_pow, ← hExtL.commutes] using this
  have htr_uL : Transcendental L' uL := hExtL.transcendental htr_uK
  have htopL : L'⟮uL, vL⟯ = ⊤ := by
    simpa [Set.image_pair, uL, vL] using hExtL.adjoin_image_eq_top htopK
  let EsL : WeierstrassCurve L' := ⟨0, 0, 0, AL, BL⟩
  have hf_irrK : Irreducible (X 1 ^ 2 - (X 0 ^ 3 + C A * X 0 + C B) : MvPolynomial (Fin 2) K) := by
    have hf_eq : Polynomial.Bivariate.equivMvPolynomial K Es.toAffine.polynomial =
        (X 1 ^ 2 - (X 0 ^ 3 + C A * X 0 + C B) : MvPolynomial (Fin 2) K) := by
      simp [Es, WeierstrassCurve.Affine.polynomial, map_sub, map_add, map_mul, map_pow]
    rw [← hf_eq]
    exact (WeierstrassCurve.Affine.irreducible_polynomial (W := Es.toAffine)).map
      (Polynomial.Bivariate.equivMvPolynomial K)
  have hf_irrL : Irreducible (X 1 ^ 2 - (X 0 ^ 3 + C AL * X 0 + C BL) : MvPolynomial (Fin 2) L') := by
    have hf_eq : Polynomial.Bivariate.equivMvPolynomial L' EsL.toAffine.polynomial =
        (X 1 ^ 2 - (X 0 ^ 3 + C AL * X 0 + C BL) : MvPolynomial (Fin 2) L') := by
      simp [EsL, WeierstrassCurve.Affine.polynomial, map_sub, map_add, map_mul, map_pow]
    rw [← hf_eq]
    exact (WeierstrassCurve.Affine.irreducible_polynomial (W := EsL.toAffine)).map
      (Polynomial.Bivariate.equivMvPolynomial L')
  -- 1. genus L' E_L = 1 via nowhere-vanishing regular differential.
  obtain ⟨ωL, hωL_ne, hωL_ord⟩ :=
    short_weierstrass_regular_form AL BL hdiscL uL vL huvL htr_uL hf_irrL htopL
  have hgenL : genus L' E_L = 1 := by
    have hdiv0 : divForm ωL = 0 := by
      dsimp [divForm]; rw [finsum_eq_zero_of_forall_eq_zero]
      intro P; simp [hωL_ord P]
    rw [← ell_divForm_eq_genus hωL_ne, hdiv0, Divisor.ell_zero]
  -- 2. Construct liftPlace : Place K E_K → Place L' E_L using smooth affine points + unique ∞.
  let fK : MvPolynomial (Fin 2) K := X 1 ^ 2 - (X 0 ^ 3 + C A * X 0 + C B)
  let fL : MvPolynomial (Fin 2) L' := X 1 ^ 2 - (X 0 ^ 3 + C AL * X 0 + C BL)
  have hmK_e : IsPlaneModel fK uK vK :=
    ⟨⟨hf_irrK, htr_uK, by simp [fK, map_sub, map_add, map_mul, map_pow, aeval_X]; linear_combination huvK⟩, htopK⟩
  have hmL_e : IsPlaneModel fL uL vL :=
    ⟨⟨hf_irrL, htr_uL, by simp [fL, map_sub, map_add, map_mul, map_pow, aeval_X]; linear_combination huvL⟩, htopL⟩
  have hfK_deg0 : fK.degreeOf 0 ≠ 0 := by
    let m : Fin 2 →₀ ℕ := Finsupp.single 0 3
    have hc : fK.coeff m = -1 := by
      simp [fK, m, X_pow_eq_monomial, coeff_monomial, coeff_C_mul, coeff_X,
        show Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single (0 : Fin 2) 3 from
          fun he => by simpa using congrArg (fun g => g 1) he,
        show Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (0 : Fin 2) 3 from
          fun he => by simpa using congrArg (fun g => g 0) he,
        show (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (0 : Fin 2) 3 from
          fun he => by simpa using congrArg (fun g => g 0) he]
    have h3 : 3 ≤ fK.degreeOf 0 := by
      simpa [m] using le_degreeOf_of_mem_support 0
        (MvPolynomial.mem_support_iff (p := fK) (m := m) |>.mpr (by rw [hc]; exact neg_ne_zero.mpr one_ne_zero))
    omega
  have hfL_deg0 : fL.degreeOf 0 ≠ 0 := by
    let m : Fin 2 →₀ ℕ := Finsupp.single 0 3
    have hc : fL.coeff m = -1 := by
      simp [fL, m, X_pow_eq_monomial, coeff_monomial, coeff_C_mul, coeff_X,
        show Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single (0 : Fin 2) 3 from
          fun he => by simpa using congrArg (fun g => g 1) he,
        show Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (0 : Fin 2) 3 from
          fun he => by simpa using congrArg (fun g => g 0) he,
        show (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (0 : Fin 2) 3 from
          fun he => by simpa using congrArg (fun g => g 0) he]
    have h3 : 3 ≤ fL.degreeOf 0 := by
      simpa [m] using le_degreeOf_of_mem_support 0
        (MvPolynomial.mem_support_iff (p := fL) (m := m) |>.mpr (by rw [hc]; exact neg_ne_zero.mpr one_ne_zero))
    omega
  obtain ⟨OK, hOK_uniq, hOK_u, hOK_v, hOK_unif⟩ :=
    short_weierstrass_unique_place_inf A B hdisc uK vK huvK htr_uK hf_irrK htopK
  obtain ⟨OL, hOL_uniq, hOL_u, hOL_v, hOL_unif⟩ :=
    short_weierstrass_unique_place_inf AL BL hdiscL uL vL huvL htr_uL hf_irrL htopL
  have hlift_ex : ∀ Q : Place K E_K, ∃ P : Place L' E_L,
      P.ring.comap j = Q.ring ∧ (∀ z : E_K, P.ord (j z) = Q.ord z) ∧
      (∀ z : E_K, Q.1 z ≤ 1 → P.1 (j z) ≤ 1 ∧ P.value (j z) = algebraMap K L' (Q.value z)) ∧
      (∀ P' : Place L' E_L, P'.ring.comap j = Q.ring → P' = P) := by
    intro Q
    have hord_from_unif : ∀ (P : Place L' E_L) (t : E_K),
        Q.ord t = 1 → P.ord (j t) = 1 → P.ring.comap j = Q.ring →
        ∀ z : E_K, P.ord (j z) = Q.ord z := by
      intro P t hQt hPt hcomap z
      by_cases hz : z = 0
      · simp [hz]
      · have hunit : ∀ w : E_K, w ≠ 0 → Q.ord w = 0 → P.ord (j w) = 0 := by
          intro w hw_ne hw
          have hw1 : w ∈ Q.ring := Q.valuation_le_one_iff.mpr (by omega)
          have hw2 : w⁻¹ ∈ Q.ring := Q.valuation_le_one_iff.mpr (by
            change 0 ≤ Q.1.ord w⁻¹; rw [Q.1.ord_inv]; change 0 ≤ -Q.ord w; omega)
          have hj1 : j w ∈ P.ring := by rw [← hcomap] at hw1; exact hw1
          have hj2 : (j w)⁻¹ ∈ P.ring := by rw [← hcomap] at hw2; simpa [map_inv₀] using hw2
          have h1 := P.valuation_le_one_iff.mp hj1
          have h2 : 0 ≤ P.1.ord (j w)⁻¹ := P.valuation_le_one_iff.mp hj2
          rw [P.1.ord_inv] at h2; change 0 ≤ -P.ord (j w) at h2; omega
        have ht_ne : t ≠ 0 := fun h0 => by simp [h0] at hQt
        let w : E_K := z * t ^ (-Q.ord z)
        have hw0 : Q.ord w = 0 := by
          change Q.1.ord (z * t ^ (-Q.ord z)) = 0
          rw [Q.1.ord_mul hz (zpow_ne_zero _ ht_ne), Q.1.ord_zpow]
          change Q.ord z + -Q.ord z * Q.ord t = 0
          rw [hQt]; ring
        have hzeq : z = w * t ^ Q.ord z := by
          dsimp only [w]; rw [mul_assoc, ← zpow_add₀ ht_ne, neg_add_cancel, zpow_zero, mul_one]
        have hw_ne : w ≠ 0 := mul_ne_zero hz (zpow_ne_zero _ ht_ne)
        conv_lhs => rw [hzeq, map_mul, map_zpow₀]
        change P.1.ord (j w * (j t) ^ Q.ord z) = Q.ord z
        rw [P.1.ord_mul ((map_ne_zero_iff _ j.injective).mpr hw_ne)
            (zpow_ne_zero _ ((map_ne_zero_iff _ j.injective).mpr ht_ne)),
          P.1.ord_zpow, show P.1.ord (j w) = 0 from hunit w hw_ne hw0,
          show P.1.ord (j t) = 1 from hPt]; ring
    have hval_from_comap : ∀ (P : Place L' E_L), P.ring.comap j = Q.ring →
        ∀ z : E_K, Q.1 z ≤ 1 → P.1 (j z) ≤ 1 ∧ P.value (j z) = algebraMap K L' (Q.value z) := by
      intro P hcomap z hz
      have hreg : P.1 (j z) ≤ 1 := by
        have : z ∈ Q.ring := hz
        rw [← hcomap] at this; exact this
      refine ⟨hreg, ?_⟩
      have hltQ : Q.1 (z - algebraMap K E_K (Q.value z)) < 1 := by
        have hsub : Q ∈ fibre K (z - algebraMap K E_K (Q.value z)) 0 := by
          have := Q.aeval_mem_fibre (fun _ : Fin 1 => Q.mem_fibre_value Q.deg_eq_one hz)
            (X 0 - C (Q.value z) : MvPolynomial (Fin 1) K)
          simpa [map_sub, aeval_X, aeval_C] using this
        exact (Q.valuation_lt_one_iff_of_mem_fibre hsub).mpr rfl
      have hmemP : P ∈ fibre L' (j z) (algebraMap K L' (Q.value z)) := by
        change P.1 (j z - algebraMap L' E_L (algebraMap K L' (Q.value z))) < 1
        rw [← hExtL.commutes, ← map_sub]
        by_cases hsub0 : z - algebraMap K E_K (Q.value z) = 0
        · simp [hsub0]
        · have hnot_inv : (z - algebraMap K E_K (Q.value z))⁻¹ ∉ Q.ring := by
            intro hinv
            have h1 : Q.1 ((z - algebraMap K E_K (Q.value z))⁻¹ * (z - algebraMap K E_K (Q.value z))) = 1 := by
              rw [inv_mul_cancel₀ hsub0, map_one]
            rw [map_mul] at h1
            have hlt1 : Q.1 (z - algebraMap K E_K (Q.value z))⁻¹ *
                Q.1 (z - algebraMap K E_K (Q.value z)) < 1 := by
              calc _ ≤ 1 * Q.1 (z - algebraMap K E_K (Q.value z)) := mul_le_mul' hinv le_rfl
                _ < 1 := by simpa using hltQ
            exact hlt1.ne h1
          rw [← hcomap] at hnot_inv
          by_contra hge; push Not at hge
          apply hnot_inv
          change P.1 (j (z - algebraMap K E_K (Q.value z))⁻¹) ≤ 1
          rw [map_inv₀, map_inv₀]
          exact inv_le_one_of_one_le₀ hge
      exact fibre.value_eq hmemP
    by_cases hreg : Q.1 uK ≤ 1
    · have hreg_v : Q.1 vK ≤ 1 := by
        by_contra hlt; push Not at hlt
        have hrhs : Q.1 (uK ^ 3 + algebraMap K E_K A * uK + algebraMap K E_K B) ≤ 1 :=
          (Q.1.map_add _ _).trans (max_le ((Q.1.map_add _ _).trans (max_le
            (by rw [map_pow]; exact pow_le_one' hreg 3)
            (by rw [map_mul]; exact (mul_le_mul' (Q.algebraMap_mem_ring A) hreg).trans_eq (mul_one 1))))
            (Q.algebraMap_mem_ring B))
        rw [← huvK, map_pow] at hrhs
        exact (one_lt_pow₀ hlt (by decide : 2 ≠ 0)).not_ge hrhs
      let a := Q.value uK; let b := Q.value vK
      have hQ_u := Q.mem_fibre_value Q.deg_eq_one hreg
      have hQ_v := Q.mem_fibre_value Q.deg_eq_one hreg_v
      have hab : b ^ 2 = a ^ 3 + A * a + B := by
        have hv0 := fibre.value_eq (Q.aeval_mem_fibre (z := ![uK, vK]) (p := ![a, b])
          (Fin.forall_fin_two.mpr ⟨hQ_u, hQ_v⟩) fK)
        rw [hmK_e.aeval_eq_zero, map_zero] at hv0
        simp only [fK, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C,
          Matrix.cons_val_zero, Matrix.cons_val_one] at hv0
        exact sub_eq_zero.mp hv0.symm
      have huK_z : eval ![a, b] fK = 0 := by simp [fK, map_sub, map_add, map_mul, map_pow]; linear_combination hab
      have huL_z : eval ![algebraMap K L' a, algebraMap K L' b] fL = 0 := by
        simp [fL, AL, BL, map_sub, map_add, map_mul, map_pow]
        have := congrArg (algebraMap K L') hab
        simp only [map_add, map_mul, map_pow] at this; linear_combination this
      have hsm_ab : (b ≠ 0 ∧ eval ![a, b] (pderiv 1 fK) ≠ 0 ∧
          eval ![algebraMap K L' a, algebraMap K L' b] (pderiv 1 fL) ≠ 0) ∨
          (b = 0 ∧ eval ![a, b] (pderiv 0 fK) ≠ 0 ∧
          eval ![algebraMap K L' a, algebraMap K L' b] (pderiv 0 fL) ≠ 0) := by
        have pd0K : eval ![a, b] (pderiv 0 fK) = -(3 * a ^ 2 + A) := by
          have hd : pderiv 0 fK = -(C 3 * X 0 ^ 2 + C A) := by
            simp [fK, pderiv_X, map_sub, map_add, Derivation.leibniz_pow, map_ofNat]
          rw [hd]; simp [map_neg, map_add, map_mul, map_pow]
        have pd1K : eval ![a, b] (pderiv 1 fK) = 2 * b := by
          have hd : pderiv 1 fK = C 2 * X 1 := by
            simp [fK, pderiv_X, map_sub, map_add, Derivation.leibniz_pow, map_ofNat]
          rw [hd]; simp [map_mul]
        have pd0L : eval ![algebraMap K L' a, algebraMap K L' b] (pderiv 0 fL) =
            -(3 * (algebraMap K L' a) ^ 2 + AL) := by
          have hd : pderiv 0 fL = -(C 3 * X 0 ^ 2 + C AL) := by
            simp [fL, pderiv_X, map_sub, map_add, Derivation.leibniz_pow, map_ofNat]
          rw [hd]; simp [map_neg, map_add, map_mul, map_pow]
        have pd1L : eval ![algebraMap K L' a, algebraMap K L' b] (pderiv 1 fL) =
            2 * algebraMap K L' b := by
          have hd : pderiv 1 fL = C 2 * X 1 := by
            simp [fL, pderiv_X, map_sub, map_add, Derivation.leibniz_pow, map_ofNat]
          rw [hd]; simp [map_mul]
        by_cases hb : b ≠ 0
        · left; refine ⟨hb, by rw [pd1K]; exact mul_ne_zero (by norm_num) hb,
            by rw [pd1L]; exact mul_ne_zero (by norm_num) ((map_ne_zero_iff _ (algebraMap K L').injective).mpr hb)⟩
        · push Not at hb; right
          have h3a : 3 * a ^ 2 + A ≠ 0 := by
            intro h0; apply hdisc
            have ha3 : a ^ 3 + A * a + B = 0 := by rw [hb] at hab; simpa using hab.symm
            have hAeq : A = -3 * a ^ 2 := by linear_combination h0
            rw [hAeq] at ha3 ⊢; have hBeq : B = 2 * a ^ 3 := by linear_combination ha3
            rw [hBeq]; ring
          refine ⟨hb, by rw [pd0K]; exact neg_ne_zero.mpr h3a, ?_⟩
          rw [pd0L, neg_ne_zero]
          have : 3 * (algebraMap K L' a) ^ 2 + AL = algebraMap K L' (3 * a ^ 2 + A) := by
            simp [AL, map_add, map_mul, map_pow, map_ofNat]
          rw [this]; exact (map_ne_zero_iff _ (algebraMap K L').injective).mpr h3a
      have hsmK : ∃ i : Fin 2, eval ![a, b] (pderiv i fK) ≠ 0 :=
        hsm_ab.elim (fun h => ⟨1, h.2.1⟩) (fun h => ⟨0, h.2.1⟩)
      have hsmL : ∃ i : Fin 2, eval ![algebraMap K L' a, algebraMap K L' b] (pderiv i fL) ≠ 0 :=
        hsm_ab.elim (fun h => ⟨1, h.2.2⟩) (fun h => ⟨0, h.2.2⟩)
      obtain ⟨Q', _, hQ'_uniq, hQ'_unif⟩ := smooth_point_unique_place hmK_e hfK_deg0 ![a, b] huK_z hsmK
      have hQQ' : Q = Q' := hQ'_uniq Q ⟨hQ_u, hQ_v⟩
      obtain ⟨P, hP_pair, hP_uniq, hP_unif⟩ :=
        smooth_point_unique_place hmL_e hfL_deg0 ![algebraMap K L' a, algebraMap K L' b] huL_z hsmL
      have hcomap : P.ring.comap j = Q.ring := by
        have hproper : P.ring.comap j ≠ ⊤ := by
          intro htop'
          have hmem : uK - algebraMap K E_K a ∈ P.ring.comap j := by rw [htop']; trivial
          have hmem' : (uK - algebraMap K E_K a)⁻¹ ∈ P.ring.comap j := by rw [htop']; trivial
          have h1 : P.1 (uL - algebraMap L' E_L (algebraMap K L' a)) < 1 := hP_pair.1
          have hne0 : uL - algebraMap L' E_L (algebraMap K L' a) ≠ 0 :=
            sub_algebraMap_ne_zero_of_transcendental htr_uL _
          have hinv : P.1 (uL - algebraMap L' E_L (algebraMap K L' a))⁻¹ ≤ 1 := by
            change P.1 (j (uK - algebraMap K E_K a)⁻¹) ≤ 1 at hmem'
            simpa [map_inv₀, map_sub, ← hExtL.commutes, uL] using hmem'
          have : (1 : ℤᵐ⁰) < 1 := by
            calc (1 : ℤᵐ⁰) = P.1 ((uL - algebraMap L' E_L (algebraMap K L' a))⁻¹ *
                  (uL - algebraMap L' E_L (algebraMap K L' a))) := by rw [inv_mul_cancel₀ hne0, map_one]
              _ = _ * _ := map_mul _ _ _
              _ ≤ 1 * _ := mul_le_mul' hinv le_rfl
              _ < 1 := by simpa using h1
          exact lt_irrefl _ this
        have hcov : (P.ring.comap j).IsOver K := fun c => by
          change P.1 (j (algebraMap K E_K c)) ≤ 1
          rw [hExtL.commutes]; exact P.algebraMap_mem_ring _
        obtain ⟨Q0, hQ0⟩ := (eq_top_or_exists_ring_eq _ hcov).resolve_left hproper
        have hQ0_u : Q0 ∈ fibre K uK a := by
          change Q0.1 (uK - algebraMap K E_K a) < 1
          have h1 : P.1 (j (uK - algebraMap K E_K a)) < 1 := by
            have := hP_pair.1; change P.1 (uL - algebraMap L' E_L (algebraMap K L' a)) < 1 at this
            simpa [map_sub, ← hExtL.commutes, uL] using this
          by_contra hge; push Not at hge
          have hinv : (uK - algebraMap K E_K a)⁻¹ ∈ Q0.ring := by
            change Q0.1 (uK - algebraMap K E_K a)⁻¹ ≤ 1
            rw [map_inv₀]; exact inv_le_one_of_one_le₀ hge
          rw [hQ0] at hinv
          have hne0 := sub_algebraMap_ne_zero_of_transcendental htr_uL (algebraMap K L' a)
          have h1' : (1 : ℤᵐ⁰) < 1 := by
            calc (1 : ℤᵐ⁰) = P.1 (j (uK - algebraMap K E_K a)⁻¹ * j (uK - algebraMap K E_K a)) := by
                  rw [← map_mul, inv_mul_cancel₀ (sub_algebraMap_ne_zero_of_transcendental htr_uK a),
                    map_one, map_one]
              _ = _ * _ := map_mul _ _ _
              _ ≤ 1 * _ := mul_le_mul' hinv le_rfl
              _ < 1 := by simpa using h1
          exact lt_irrefl _ h1'
        have hQ0_v : Q0 ∈ fibre K vK b := by
          change Q0.1 (vK - algebraMap K E_K b) < 1
          have h1 : P.1 (j (vK - algebraMap K E_K b)) < 1 := by
            have := hP_pair.2; change P.1 (vL - algebraMap L' E_L (algebraMap K L' b)) < 1 at this
            simpa [map_sub, ← hExtL.commutes, vL] using this
          by_contra hge; push Not at hge
          have hinv : (vK - algebraMap K E_K b)⁻¹ ∈ Q0.ring := by
            change Q0.1 (vK - algebraMap K E_K b)⁻¹ ≤ 1
            rw [map_inv₀]; exact inv_le_one_of_one_le₀ hge
          rw [hQ0] at hinv
          have hne0 : vK - algebraMap K E_K b ≠ 0 := by
            intro h0; exact htr_uK ⟨Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B - Polynomial.C (b ^ 2),
              fun hq => by
                have h3 := congrArg (fun p : Polynomial K => p.coeff 3) hq
                simp [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
                  Polynomial.coeff_C_mul, Polynomial.coeff_X, ← map_pow, Polynomial.coeff_C] at h3,
              by
                have hv_eq : vK = algebraMap K E_K b := sub_eq_zero.mp h0
                rw [hv_eq] at huvK
                simp [map_sub, map_add, map_mul, map_pow]; linear_combination -huvK⟩
          have h1' : (1 : ℤᵐ⁰) < 1 := by
            calc (1 : ℤᵐ⁰) = P.1 (j (vK - algebraMap K E_K b)⁻¹ * j (vK - algebraMap K E_K b)) := by
                  rw [← map_mul, inv_mul_cancel₀ hne0, map_one, map_one]
              _ = _ * _ := map_mul _ _ _
              _ ≤ 1 * _ := mul_le_mul' hinv le_rfl
              _ < 1 := by simpa using h1
          exact lt_irrefl _ h1'
        have : Q0 = Q := (hQ'_uniq Q0 ⟨hQ0_u, hQ0_v⟩).trans hQQ'.symm
        rw [this] at hQ0; exact hQ0.symm
      have hord_eq : ∀ z : E_K, P.ord (j z) = Q.ord z := by
        rcases hsm_ab with ⟨_, h1K, h1L⟩ | ⟨_, h0K, h0L⟩
        · have hQt1 : Q.ord (uK - algebraMap K E_K a) = 1 := by
            rw [hQQ']
            have hq := hQ'_unif 1 h1K
            change Q'.ord (uK - algebraMap K E_K a) = 1 at hq
            exact hq
          have hPt1 : P.ord (j (uK - algebraMap K E_K a)) = 1 := by
            have hp := hP_unif 1 h1L
            change P.ord (uL - algebraMap L' E_L (algebraMap K L' a)) = 1 at hp
            rw [map_sub, hExtL.commutes]
            exact hp
          exact hord_from_unif P (uK - algebraMap K E_K a) hQt1 hPt1 hcomap
        · have hQt1 : Q.ord (vK - algebraMap K E_K b) = 1 := by
            rw [hQQ']
            have hq := hQ'_unif 0 h0K
            change Q'.ord (vK - algebraMap K E_K b) = 1 at hq
            exact hq
          have hPt1 : P.ord (j (vK - algebraMap K E_K b)) = 1 := by
            have hp := hP_unif 0 h0L
            change P.ord (vL - algebraMap L' E_L (algebraMap K L' b)) = 1 at hp
            rw [map_sub, hExtL.commutes]
            exact hp
          exact hord_from_unif P (vK - algebraMap K E_K b) hQt1 hPt1 hcomap
      refine ⟨P, hcomap, hord_eq, hval_from_comap P hcomap, fun P' hP' => ?_⟩
      have hv_u := (hval_from_comap P' hP' uK hreg)
      have hv_v := (hval_from_comap P' hP' vK hreg_v)
      have hP'_u : P' ∈ fibre L' uL (algebraMap K L' a) := by
        rw [P'.mem_fibre_iff]; exact ⟨hv_u.1, hv_u.2⟩
      have hP'_v : P' ∈ fibre L' vL (algebraMap K L' b) := by
        rw [P'.mem_fibre_iff]; exact ⟨hv_v.1, hv_v.2⟩
      exact hP_uniq P' ⟨hP'_u, hP'_v⟩
    · push Not at hreg
      have hQ_eq : Q = OK := (hOK_uniq Q).mp hreg
      subst Q
      have hcomap : OL.ring.comap j = OK.ring := by
        have hproper : OL.ring.comap j ≠ ⊤ := fun htop' => by
          have : uK ∈ OL.ring.comap j := by rw [htop']; trivial
          exact (hOL_uniq OL |>.mpr rfl).not_ge this
        have hcov : (OL.ring.comap j).IsOver K := fun c => by
          change OL.1 (j (algebraMap K E_K c)) ≤ 1
          rw [hExtL.commutes]; exact OL.algebraMap_mem_ring _
        obtain ⟨Q0, hQ0⟩ := (eq_top_or_exists_ring_eq _ hcov).resolve_left hproper
        have hQ0_gt : 1 < Q0.1 uK := by
          by_contra hle; push Not at hle
          have : uK ∈ Q0.ring := hle; rw [hQ0] at this
          exact (hOL_uniq OL |>.mpr rfl).not_ge this
        rw [(hOK_uniq Q0).mp hQ0_gt] at hQ0; exact hQ0.symm
      have hord_eq := hord_from_unif OL (uK / vK) hOK_unif (by simpa [map_div₀, uL, vL] using hOL_unif) hcomap
      refine ⟨OL, hcomap, hord_eq, hval_from_comap OL hcomap, fun P' hP' => ?_⟩
      apply (hOL_uniq P').mp
      by_contra hle; push Not at hle
      have : uK ∈ P'.ring.comap j := hle
      rw [hP'] at this
      exact hreg.not_ge this
  choose liftPlace hlp_comap hlp_ord hlp_val hlp_uniq using hlift_ex
  have hlp_inj : Function.Injective liftPlace := fun Q₁ Q₂ heq => by
    apply Place.eq_of_ring_le
    have h1 := hlp_comap Q₁
    rw [heq, hlp_comap Q₂] at h1
    exact h1.ge
  have hcover : ∀ P : Place L' E_L, P.ring.comap j = ⊤ ∨ ∃ Q : Place K E_K, P = liftPlace Q := by
    intro P
    have hcov : (P.ring.comap j).IsOver K := fun c => by
      change P.1 (j (algebraMap K E_K c)) ≤ 1
      rw [hExtL.commutes]; exact P.algebraMap_mem_ring _
    rcases eq_top_or_exists_ring_eq _ hcov with htop' | ⟨Q, hQ⟩
    · exact Or.inl htop'
    · exact Or.inr ⟨Q, hlp_uniq Q P hQ.symm⟩
  -- 3. Verify H_infL, D_L, D_L.deg = n, and L'-basis property of j ∘ g!
  exact ⟨liftPlace, hgenL, hlp_inj, hlp_ord, hlp_val, hlp_comap, hcover,
    base_change_divisor_step hExtL hgenL hn3 hD_deg hD_span hg_li
      liftPlace hlp_comap hlp_ord hlp_inj hcover⟩

end Conjectures.CenterManuscripts.NodeAlg