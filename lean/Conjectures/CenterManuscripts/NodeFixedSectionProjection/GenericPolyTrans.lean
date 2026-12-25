import Mathlib
import Conjectures.CenterManuscripts.NodeFixedSectionProjection.GenericPolyTransAux

noncomputable section

namespace Conjectures.CenterManuscripts.NodeAlg

open MvPolynomial IntermediateField Module Curve

private lemma value_mem_K_of_nontrivial {k E_K L' E_L : Type}
    [Field k] [IsAlgClosed k] [Field E_K] [Algebra k E_K] [IsFunctionField k E_K]
    [Field L'] [IsAlgClosed L'] [Field E_L] [Algebra k L'] [Algebra L' E_L] [Algebra E_K E_L]
    [IsFunctionField L' E_L]
    (hExtL : IsConstantExtension k E_K L' E_L (algebraMap E_K E_L))
    (R : Place L' E_L) {x : E_K} (hx : R.1 (algebraMap E_K E_L x) ≤ 1)
    {z : E_K} (hz : z ≠ 0) (hz_ne1 : R.1 (algebraMap E_K E_L z) ≠ 1) :
    ∃ c : k, R.value (algebraMap E_K E_L x) = algebraMap k L' c := by
  let jL : E_K →+* E_L := algebraMap E_K E_L
  let V : ValuationSubring E_K :=
    { carrier := {w | R.1 (jL w) ≤ 1}
      neg_mem' := fun {w} hw => by change R.1 (jL (-w)) ≤ 1; simpa using hw
      mul_mem' := fun {a b} ha hb => by
        change R.1 (jL (a * b)) ≤ 1; rw [map_mul, map_mul]; exact mul_le_one₀ ha (WithZero.zero_le _) hb
      one_mem' := by change R.1 (jL 1) ≤ 1; simp
      zero_mem' := by change R.1 (jL 0) ≤ 1; simp, add_mem' := fun {a b} ha hb => by
        change R.1 (jL (a + b)) ≤ 1; rw [map_add]; exact (R.1.map_add _ _).trans (max_le ha hb)
      mem_or_inv_mem' := fun w => by
        by_cases h : R.1 (jL w) ≤ 1
        · exact Or.inl h
        · right; push Not at h; change R.1 (jL w⁻¹) ≤ 1; rw [map_inv₀, map_inv₀]
          exact (inv_lt_one_of_one_lt₀ h).le }
  have hK_le : ∀ c : k, algebraMap k E_K c ∈ V := fun c => by
    change R.1 (jL (algebraMap k E_K c)) ≤ 1
    rw [hExtL.commutes c]; exact R.algebraMap_mem_ring _
  have hV_ne : V ≠ ⊤ := fun ht => by
    rcases lt_or_gt_of_ne hz_ne1 with hlt | hgt
    · have hi : z⁻¹ ∈ V := by rw [ht]; exact ValuationSubring.mem_top z⁻¹
      change R.1 (jL z⁻¹) ≤ 1 at hi; rw [map_inv₀, map_inv₀] at hi
      have hpos : 0 < R.1 (jL z) := pos_iff_ne_zero.mpr fun h0 =>
        hz (jL.injective ((R.1.zero_iff.mp h0).trans jL.map_zero.symm))
      exact not_le_of_gt (one_lt_inv_iff₀.mpr ⟨hpos, hlt⟩) hi
    · have hm : z ∈ V := by rw [ht]; exact ValuationSubring.mem_top z
      change R.1 (jL z) ≤ 1 at hm; exact not_le_of_gt hgt hm
  obtain ⟨p, hp_eq⟩ := (Curve.eq_top_or_exists_ring_eq (k := k) (K := E_K) V hK_le).resolve_left hV_ne
  refine ⟨p.value x, ?_⟩
  have hxp : x ∈ p.ring := by rw [hp_eq]; exact hx
  have hlt_p : p.1 (x - algebraMap k E_K (p.value x)) < 1 := mem_fibre.mp (p.mem_fibre_value p.deg_eq_one hxp)
  have hlt_R : R.1 (jL (x - algebraMap k E_K (p.value x))) < 1 := by
    by_contra hge; push Not at hge
    by_cases h0 : x - algebraMap k E_K (p.value x) = 0
    · simp [h0] at hge
    · have hinv_V : (x - algebraMap k E_K (p.value x))⁻¹ ∈ V := by
        change R.1 (jL _⁻¹) ≤ 1; rw [map_inv₀, map_inv₀]; exact inv_le_one_of_one_le₀ hge
      have hinv_p : p.1 (x - algebraMap k E_K (p.value x))⁻¹ ≤ 1 := by
        change (x - algebraMap k E_K (p.value x))⁻¹ ∈ p.ring; rw [hp_eq]; exact hinv_V
      have hinv_pos : 0 < p.1 (x - algebraMap k E_K (p.value x))⁻¹ := by
        rw [map_inv₀]; exact inv_pos.mpr (pos_iff_ne_zero.mpr (p.1.ne_zero_iff.mpr h0))
      have hlt1 : p.1 (x - algebraMap k E_K (p.value x)) * p.1 (x - algebraMap k E_K (p.value x))⁻¹ < 1 := by
        calc _ < 1 * p.1 (x - algebraMap k E_K (p.value x))⁻¹ := mul_lt_mul_of_pos_right hlt_p hinv_pos
          _ = p.1 (x - algebraMap k E_K (p.value x))⁻¹ := one_mul _
          _ ≤ 1 := hinv_p
      rw [← map_mul, mul_inv_cancel₀ h0, map_one] at hlt1; exact lt_irrefl 1 hlt1
  have hlt_R' : R.1 (jL x - algebraMap L' E_L (algebraMap k L' (p.value x))) < 1 := by
    rw [map_sub, hExtL.commutes (p.value x)] at hlt_R; exact hlt_R
  have hsub : R.1 (algebraMap L' E_L (R.value (jL x) - algebraMap k L' (p.value x))) < 1 := by
    rw [map_sub, show algebraMap L' E_L (R.value (jL x)) - algebraMap L' E_L (algebraMap k L' (p.value x)) =
      (jL x - algebraMap L' E_L (algebraMap k L' (p.value x))) - (jL x - algebraMap L' E_L (R.value (jL x))) by ring]
    exact (R.1.map_sub _ _).trans_lt (max_lt hlt_R' (mem_fibre.mp (R.mem_fibre_value R.deg_eq_one hx)))
  by_contra hne'
  have := R.2.2 _ (sub_ne_zero.mpr hne'); rw [this] at hsub; exact lt_irrefl _ hsub

private lemma trdeg_le_one_of_pair_alg {k L' : Type} [Field k] [Field L'] [Algebra k L']
    (A B E : IntermediateField k L') (hE : Algebra.trdeg k E ≤ 1)
    (hAE : ∀ y ∈ A, IsAlgebraic E y) (hBE : ∀ y ∈ B, IsAlgebraic E y) :
    Algebra.trdeg k (IntermediateField.adjoin k ((A : Set L') ∪ (B : Set L'))) ≤ 1 := by
  let S0 : IntermediateField k L' := IntermediateField.adjoin k ((A : Set L') ∪ (B : Set L'))
  let E' : IntermediateField k L' := E ⊔ S0
  letI : Algebra E E' := (IntermediateField.inclusion (le_sup_left : E ≤ E')).toRingHom.toAlgebra
  haveI : IsScalarTower k E E' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower E E' L' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hE'_le : E' ≤ (IntermediateField.adjoin E ((A : Set L') ∪ (B : Set L'))).restrictScalars k :=
    sup_le
      (fun w hw => IntermediateField.algebraMap_mem (IntermediateField.adjoin E ((A : Set L') ∪ (B : Set L'))) (⟨w, hw⟩ : E))
      (IntermediateField.adjoin_le_iff.mpr fun w hw => IntermediateField.subset_adjoin E _ hw)
  haveI : Algebra.IsAlgebraic E E' := ⟨fun ⟨y, hy⟩ => by
    have hmem : y ∈ IntermediateField.adjoin E ((A : Set L') ∪ (B : Set L')) := hE'_le hy
    have hy_alg : IsAlgebraic E y :=
      IntermediateField.adjoin_induction _
        (fun w hw => hw.elim (hAE w) (hBE w))
        (fun c => isAlgebraic_algebraMap c)
        (fun _ _ _ _ ha hb => ha.add hb)
        (fun _ _ ha => ha.inv)
        (fun _ _ _ _ ha hb => ha.mul hb) hmem
    exact ((isIntegral_algebraMap_iff (A := E') (B := L') (R := E)).mp
      (show IsIntegral E (algebraMap E' L' ⟨y, hy⟩) from hy_alg.isIntegral)).isAlgebraic⟩
  have hadd := trdeg_add_eq (R := k) (S := E) (A := E')
  rw [trdeg_eq_zero (R := E) (A := E'), add_zero] at hadd
  calc Algebra.trdeg k S0
      ≤ Algebra.trdeg k E' := trdeg_le_of_injective (IntermediateField.inclusion le_sup_right) (IntermediateField.inclusion_injective _)
    _ = Algebra.trdeg k E := hadd.symm
    _ ≤ 1 := hE

private lemma lift_equiv_subfield {F_K L' : Type} [Field F_K] [Field L'] [IsAlgClosed L']
    [Algebra F_K L'] [IsAlgClosure F_K L']
    (M₁ M₂ : Subfield L')
    (h1 : ∀ c : F_K, algebraMap F_K L' c ∈ M₁)
    (h2 : ∀ c : F_K, algebraMap F_K L' c ∈ M₂)
    (e : M₁ ≃+* M₂) :
    ∃ τ : L' ≃+* L', ∀ x : M₁, τ x.val = (e x).val := by
  letI : Algebra F_K M₁ := (RingHom.codRestrict (algebraMap F_K L') M₁.toSubring h1).toAlgebra
  haveI : IsScalarTower F_K M₁ L' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra F_K M₂ := (RingHom.codRestrict (algebraMap F_K L') M₂.toSubring h2).toAlgebra
  haveI : IsScalarTower F_K M₂ L' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure M₁ L' := ⟨inferInstance, ⟨fun x => ((Algebra.IsAlgebraic.isAlgebraic (R := F_K) x).isIntegral.tower_top (A := M₁)).isAlgebraic⟩⟩
  haveI : IsAlgClosure M₂ L' := ⟨inferInstance, ⟨fun x => ((Algebra.IsAlgebraic.isAlgebraic (R := F_K) x).isIntegral.tower_top (A := M₂)).isAlgebraic⟩⟩
  let e_ring : M₁ ≃+* M₂ :=
    { toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv,
      map_mul' := e.map_mul, map_add' := e.map_add }
  exact ⟨IsAlgClosure.equivOfEquiv L' L' e_ring, fun x => IsAlgClosure.equivOfEquiv_algebraMap L' L' e_ring x⟩

private lemma apply_div_neg_sum_sub_equiv {L' : Type} [Field L'] (M₁ M₂ : Subfield L')
    (e : M₁ ≃+* M₂) {ι : Type} (s : Finset ι)
    (c d₁ d₂ : ι → M₁) (den₁ den₂ lhs : M₁)
    (c' d₁' d₂' : ι → L') (den₁' den₂' : L')
    (hc : ∀ j ∈ s, (e (c j)).val = c' j)
    (hd₁ : ∀ j ∈ s, (e (d₁ j)).val = d₁' j)
    (hd₂ : ∀ j ∈ s, (e (d₂ j)).val = d₂' j)
    (hden₁ : (e den₁).val = den₁') (hden₂ : (e den₂).val = den₂')
    (h : lhs.val = -(∑ j ∈ s, (c j).val * ((d₁ j).val - (d₂ j).val)) / (den₁.val - den₂.val)) :
    (e lhs).val = -(∑ j ∈ s, c' j * (d₁' j - d₂' j)) / (den₁' - den₂') := by
  have h1 : lhs = -(∑ j ∈ s, c j * (d₁ j - d₂ j)) / (den₁ - den₂) := by
    apply Subtype.ext
    change lhs.val = M₁.subtype (-(∑ j ∈ s, c j * (d₁ j - d₂ j)) / (den₁ - den₂))
    rw [h, map_div₀, map_neg, map_sum, map_sub]
    simp only [map_mul, map_sub]; rfl
  have h2 : M₂.subtype (e lhs) = M₂.subtype (e (-(∑ j ∈ s, c j * (d₁ j - d₂ j)) / (den₁ - den₂))) :=
    congrArg (fun x : M₂ => M₂.subtype x) (congrArg e h1)
  rw [map_div₀, map_neg, map_sum, map_sub, map_div₀, map_neg, map_sum, map_sub] at h2
  simp only [map_mul, map_sub] at h2
  have hsub (z : M₂) : M₂.subtype z = z.val := rfl
  simp_rw [hsub] at h2
  rw [h2, hden₁, hden₂, Finset.sum_congr rfl fun j hj => by rw [hc j hj, hd₁ j hj, hd₂ j hj]]

set_option maxHeartbeats 4000000 in
/-- Given an `n`-element family of sections `gL i = jL (g i)` with `g 0 = 1` and `g 1`
transcendental over `K` inside a plane curve function field `E_K / K` (`IsPlaneModel (polyK l) x₀ x₁`),
and generic coefficients `a, b : Fin n → L'` algebraically independent over `K` inside
`L' = AlgebraicClosure F_K`, any two double points `w₁, w₂` of the projected curve
`s₁ = ∑ a_i gL_i, s₂ = ∑ b_i gL_i` are conjugate under `Aut(L' / F_K)`. -/
lemma aut_transitive_on_nodes {l : Input} {n : ℕ} (hn2 : 2 ≤ n)
    {E_K : Type} [Field E_K] [Algebra K E_K] [IsFunctionField K E_K]
    {x₀ x₁ : E_K} (hmK : IsPlaneModel (polyK l) x₀ x₁)
    {F_K : Type} [Field F_K] [Algebra K F_K]
    {L' : Type} [Field L'] [IsAlgClosed L'] [CharZero L']
    [Algebra K L'] [Algebra F_K L'] [IsScalarTower K F_K L'] [IsAlgClosure F_K L']
    {E_L : Type} [Field E_L] [Algebra L' E_L] [Algebra E_K E_L] [IsFunctionField L' E_L]
    (hExtL : IsConstantExtension K E_K L' E_L)
    {g : Fin n → E_K} (hg0 : g ⟨0, by omega⟩ = 1) (hg1_tr : Transcendental K (g ⟨1, by omega⟩))
    (hsep_pts : ∀ P₁ P₂ : Place L' E_L, P₁ ≠ P₂ →
      (∀ i : Fin n, P₁.1 (algebraMap E_K E_L (g i)) ≤ 1) →
      (∀ i : Fin n, P₂.1 (algebraMap E_K E_L (g i)) ≤ 1) →
      ∃ i : Fin n, P₁.value (algebraMap E_K E_L (g i)) ≠ P₂.value (algebraMap E_K E_L (g i)))
    (a b : Fin n → L') (hab_ind : AlgebraicIndependent K (Sum.elim a b))
    (hFK_eq : ∀ τ : L' ≃+* L',
      (∀ c : K, τ (algebraMap K L' c) = algebraMap K L' c) →
      (∀ i : Fin n, τ (a i) = a i ∧ τ (b i) = b i) →
      ∀ c : F_K, τ (algebraMap F_K L' c) = algebraMap F_K L' c)
    (hFK_sub : ∀ (M : IntermediateField K L'), (∀ i : Fin n, a i ∈ M ∧ b i ∈ M) →
      ∀ c : F_K, algebraMap F_K L' c ∈ M)
    (P₁ Q₁ P₂ Q₂ : Place L' E_L)
    (hP1_ne : P₁ ≠ Q₁) (hP2_ne : P₂ ≠ Q₂)
    (hP1_g : ∀ i : Fin n, P₁.1 (algebraMap E_K E_L (g i)) ≤ 1)
    (hQ1_g : ∀ i : Fin n, Q₁.1 (algebraMap E_K E_L (g i)) ≤ 1)
    (hP2_g : ∀ i : Fin n, P₂.1 (algebraMap E_K E_L (g i)) ≤ 1)
    (hQ2_g : ∀ i : Fin n, Q₂.1 (algebraMap E_K E_L (g i)) ≤ 1)
    (h1_eq :
      let s₁ : E_L := ∑ i : Fin n, algebraMap L' E_L (a i) * algebraMap E_K E_L (g i)
      let s₂ : E_L := ∑ i : Fin n, algebraMap L' E_L (b i) * algebraMap E_K E_L (g i)
      P₁.value s₁ = Q₁.value s₁ ∧ P₁.value s₂ = Q₁.value s₂)
    (h2_eq :
      let s₁ : E_L := ∑ i : Fin n, algebraMap L' E_L (a i) * algebraMap E_K E_L (g i)
      let s₂ : E_L := ∑ i : Fin n, algebraMap L' E_L (b i) * algebraMap E_K E_L (g i)
      P₂.value s₁ = Q₂.value s₁ ∧ P₂.value s₂ = Q₂.value s₂) :
    let s₁ : E_L := ∑ i : Fin n, algebraMap L' E_L (a i) * algebraMap E_K E_L (g i)
    let s₂ : E_L := ∑ i : Fin n, algebraMap L' E_L (b i) * algebraMap E_K E_L (g i)
    ∃ τ : L' ≃+* L', (∀ c : F_K, τ (algebraMap F_K L' c) = algebraMap F_K L' c) ∧
      τ (P₁.value s₁) = P₂.value s₁ ∧ τ (P₁.value s₂) = P₂.value s₂ := by
  classical
  let jL : E_K →+* E_L := algebraMap E_K E_L
  have htr_EK : Algebra.trdeg K E_K ≤ 1 := by
    haveI : FiniteDimensional K⟮x₀⟯ E_K := hmK.finiteDimensional
    haveI : Algebra.IsAlgebraic K⟮x₀⟯ E_K := Algebra.IsAlgebraic.of_finite K⟮x₀⟯ E_K
    have hadd := trdeg_add_eq (R := K) (S := K⟮x₀⟯) (A := E_K)
    rw [trdeg_eq_zero (R := K⟮x₀⟯) (A := E_K), add_zero] at hadd
    rw [← hadd]
    exact (trdeg_adjoin_le_mk ({x₀} : Set E_K)).trans (by simp)
  have htr_range_le1 (α : E_K →ₐ[K] L') : Algebra.trdeg K α.fieldRange ≤ 1 :=
    (trdeg_le_of_surjective α.rangeRestrict α.rangeRestrict_surjective).trans htr_EK
  have hpolyK_deg1 : 1 ≤ (polyK l).degreeOf 1 := by
    haveI : FiniteDimensional K⟮x₀⟯ E_K := hmK.finiteDimensional
    have hfin := hmK.finrank_eq_degreeOf
    have := Module.finrank_pos (R := K⟮x₀⟯) (M := E_K); omega
  have hdeg_map_inj (E Ω : Type) [Field E] [Field Ω] [Algebra E Ω] (r : MvPolynomial (Fin 2) E) :
      (MvPolynomial.map (algebraMap E Ω) r).totalDegree = r.totalDegree := by
    simp only [MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective r (algebraMap E Ω).injective]
  have hdeg0_unit (Ω : Type) [Field Ω] (r : MvPolynomial (Fin 2) Ω) (hu : IsUnit r) : r.totalDegree = 0 := by
    have hnd_zero (evP : MvPolynomial (Fin 2) Ω →+* Polynomial (Polynomial Ω)) (i j : Fin 2)
        (hpair : ∀ t m : Fin 2 →₀ ℕ, ((evP (monomial t (r.coeff t))).coeff (m i)).coeff (m j) =
          if t i = m i ∧ t j = m j then r.coeff t else 0)
        (heq_ij : ∀ t m : Fin 2 →₀ ℕ, t i = m i → t j = m j → t = m) :
        r.degreeOf i = 0 := by
      have hnd0 : (evP r).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit (hu.map evP)
      rw [MvPolynomial.degreeOf_eq_sup]
      refine Finset.sup_eq_zero.mpr fun m hm => ?_
      by_contra hpos; push Not at hpos
      have hj : m i ≤ (evP r).natDegree := Polynomial.le_natDegree_of_ne_zero fun hc0 => by
        have hce : ((evP r).coeff (m i)).coeff (m j) = r.coeff m := by
          have hs : (evP r).coeff (m i) = ∑ t ∈ r.support, (evP (monomial t (r.coeff t))).coeff (m i) := by
            conv_lhs => rw [MvPolynomial.as_sum r, map_sum]
            rw [← Polynomial.lcoeff_apply, map_sum]; rfl
          rw [hs, ← Polynomial.lcoeff_apply, map_sum]; simp only [Polynomial.lcoeff_apply]
          rw [Finset.sum_eq_single m (fun t _ hne' => by
            rw [hpair]; split_ifs with h
            · exact (hne' (heq_ij t m h.1 h.2)).elim
            · rfl) (fun hn => (hn hm).elim), hpair, ite_eq_left ⟨rfl, rfl⟩]
        rw [hc0, Polynomial.coeff_zero] at hce
        exact (mem_support_iff.mp hm) hce.symm
      omega
    have hd0 : r.degreeOf 0 = 0 := hnd_zero
      (MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C) ![Polynomial.X, Polynomial.C Polynomial.X]) 0 1
      (fun t m => by
        simp only [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ← map_pow, ← map_mul,
          RingHom.comp_apply,
          show Polynomial.C (Polynomial.C (r.coeff t)) * (Polynomial.X ^ t 0 * Polynomial.C (Polynomial.X ^ t 1)) =
            Polynomial.C (Polynomial.C (r.coeff t) * Polynomial.X ^ t 1) * Polynomial.X ^ t 0 by rw [Polynomial.C_mul]; ring,
          Polynomial.coeff_C_mul_X_pow]
        by_cases h0 : t 0 = m 0
        · rw [ite_eq_left h0.symm, Polynomial.coeff_C_mul_X_pow]
          by_cases h1 : t 1 = m 1
          · rw [ite_eq_left h1.symm, ite_eq_left ⟨h0, h1⟩]
          · rw [ite_eq_right (Ne.symm h1), ite_eq_right (fun h => h1 h.2)]
        · rw [ite_eq_right (Ne.symm h0), Polynomial.coeff_zero, ite_eq_right (fun h => h0 h.1)])
      (fun t m h0 h1 => Finsupp.ext fun k => by fin_cases k <;> assumption)
    have hd1 : r.degreeOf 1 = 0 := hnd_zero
      (MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C) ![Polynomial.C Polynomial.X, Polynomial.X]) 1 0
      (fun t m => by
        simp only [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ← map_pow, ← map_mul,
          RingHom.comp_apply,
          show Polynomial.C (Polynomial.C (r.coeff t)) * (Polynomial.C (Polynomial.X ^ t 0) * Polynomial.X ^ t 1) =
            Polynomial.C (Polynomial.C (r.coeff t) * Polynomial.X ^ t 0) * Polynomial.X ^ t 1 by rw [Polynomial.C_mul]; ring,
          Polynomial.coeff_C_mul_X_pow]
        by_cases h1 : t 1 = m 1
        · rw [ite_eq_left h1.symm, Polynomial.coeff_C_mul_X_pow]
          by_cases h0 : t 0 = m 0
          · rw [ite_eq_left h0.symm, ite_eq_left ⟨h1, h0⟩]
          · rw [ite_eq_right (Ne.symm h0), ite_eq_right (fun h => h0 h.2)]
        · rw [ite_eq_right (Ne.symm h1), Polynomial.coeff_zero, ite_eq_right (fun h => h1 h.1)])
      (fun t m h1 h0 => Finsupp.ext fun k => by fin_cases k <;> assumption)
    rw [MvPolynomial.totalDegree]; refine Finset.sup_eq_zero.mpr fun m hm => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    have h0 := (le_degreeOf_of_mem_support 0 hm).trans hd0.le
    have h1 := (le_degreeOf_of_mem_support 1 hm).trans hd1.le
    omega
  have hpolyK_irred_over : ∀ (E : Type) [Field E] [Algebra K E],
      Irreducible (MvPolynomial.map (algebraMap K E) (polyK l)) := by
    intro E _ _
    let Ω := AlgebraicClosure E
    obtain ⟨E_Ω, instF, instAΩ, instAE, instFF, hExtΩ⟩ := Curve.exists_isConstantExtension K E_K Ω
    letI := instF; letI := instAΩ; letI := instAE; letI := instFF
    have hmΩ := isPlaneModel_of_isConstantExtension hExtΩ hmK
    have hirrΩ : Irreducible (MvPolynomial.map (algebraMap K Ω) (polyK l)) := hmΩ.irreducible
    refine ⟨fun hu => hirrΩ.not_isUnit (by
      have h1 := hu.map (MvPolynomial.map (algebraMap E Ω))
      rw [MvPolynomial.map_map, show (algebraMap E Ω).comp (algebraMap K E) = algebraMap K Ω by ext c; exact (IsScalarTower.algebraMap_apply K E Ω c).symm] at h1
      exact h1),
      fun p q hpq => ?_⟩
    have hmap : MvPolynomial.map (algebraMap K Ω) (polyK l) =
        MvPolynomial.map (algebraMap E Ω) p * MvPolynomial.map (algebraMap E Ω) q := by
      have := congrArg (MvPolynomial.map (algebraMap E Ω)) hpq
      rw [MvPolynomial.map_map, map_mul] at this
      have hc : (algebraMap E Ω).comp (algebraMap K E) = algebraMap K Ω := by
        ext c; exact (IsScalarTower.algebraMap_apply K E Ω c).symm
      simpa [hc] using this
    rcases hirrΩ.isUnit_or_isUnit hmap with h1 | h2
    · left
      have hd0 : (MvPolynomial.map (algebraMap E Ω) p).totalDegree = 0 := hdeg0_unit Ω _ h1
      have hdeg_p : p.totalDegree = 0 := by rw [← hdeg_map_inj E Ω p]; exact hd0
      have hcp := totalDegree_eq_zero_iff_eq_C.mp hdeg_p
      have hne : p.coeff 0 ≠ 0 := fun h0 => hirrΩ.ne_zero (by rw [hmap, hcp, h0, map_zero, map_zero, zero_mul])
      rw [hcp]; exact (isUnit_iff_ne_zero.mpr hne).map C
    · right
      have hd0 : (MvPolynomial.map (algebraMap E Ω) q).totalDegree = 0 := hdeg0_unit Ω _ h2
      have hdeg_q : q.totalDegree = 0 := by rw [← hdeg_map_inj E Ω q]; exact hd0
      have hcq := totalDegree_eq_zero_iff_eq_C.mp hdeg_q
      have hne : q.coeff 0 ≠ 0 := fun h0 => hirrΩ.ne_zero (by rw [hmap, hcq, h0, map_zero, map_zero, mul_zero])
      rw [hcq]; exact (isUnit_iff_ne_zero.mpr hne).map C
  have htr_EK_alg (γ : E_K →ₐ[K] L') (E : IntermediateField K L') (hγ : γ x₀ ∈ E) :
      ∀ y ∈ γ.fieldRange, IsAlgebraic E y := by
    haveI : FiniteDimensional K⟮x₀⟯ E_K := hmK.finiteDimensional
    have hγx1_alg : IsAlgebraic E (γ x₁) := by
      have hint : IsIntegral K⟮x₀⟯ x₁ := Algebra.IsIntegral.isIntegral (R := K⟮x₀⟯) x₁
      let φx : K⟮x₀⟯ →+* E :=
        { toFun := fun z => ⟨γ z.val, by
            obtain ⟨p, q, hq⟩ := (IntermediateField.mem_adjoin_simple_iff K z.val).mp z.property
            rw [hq, map_div₀]
            have hpoly_mem (r : Polynomial K) : γ (Polynomial.aeval x₀ r) ∈ E := by
              induction r using Polynomial.induction_on' with
              | add a b ha hb => simp only [map_add]; exact E.add_mem ha hb
              | monomial k c =>
                rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
                  map_mul, map_pow, γ.commutes]
                exact E.mul_mem (IntermediateField.algebraMap_mem E c) (pow_mem hγ k)
            exact div_mem (hpoly_mem p) (hpoly_mem q)⟩
          map_one' := Subtype.ext (map_one γ), map_zero' := Subtype.ext (map_zero γ),
          map_mul' := fun x y => Subtype.ext (map_mul γ x.val y.val),
          map_add' := fun x y => Subtype.ext (map_add γ x.val y.val) }
      obtain ⟨P, hP_mon, hP_ev⟩ := hint
      refine ⟨P.map φx, (hP_mon.map φx).ne_zero, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap E L').comp φx = γ.toRingHom.comp (algebraMap K⟮x₀⟯ E_K) := rfl
      rw [hcomp]; exact (Polynomial.hom_eval₂ P (algebraMap K⟮x₀⟯ E_K) γ.toRingHom x₁).symm.trans (by rw [show Polynomial.eval₂ (algebraMap K⟮x₀⟯ E_K) x₁ P = 0 from hP_ev, map_zero])
    haveI : FiniteDimensional E (IntermediateField.adjoin E ({γ x₁} : Set L')) :=
      IntermediateField.adjoin.finiteDimensional hγx1_alg.isIntegral
    intro y hy
    have hmem : y ∈ IntermediateField.adjoin E ({γ x₁} : Set L') := by
      obtain ⟨z, rfl⟩ := hy
      have hz : z ∈ IntermediateField.adjoin K ({x₀, x₁} : Set E_K) := by rw [hmK.adjoin_eq_top]; trivial
      refine IntermediateField.adjoin_induction _
        (fun w hw => by
          rcases hw with hw | hw
          · rw [hw]; exact IntermediateField.algebraMap_mem (IntermediateField.adjoin E ({γ x₁} : Set L')) (⟨γ x₀, hγ⟩ : E)
          · rw [Set.mem_singleton_iff.mp hw]; exact IntermediateField.mem_adjoin_simple_self E (γ x₁))
        (fun c => by change γ (algebraMap K E_K c) ∈ _; rw [γ.commutes]; exact IntermediateField.algebraMap_mem _ (algebraMap K E c))
        (fun _ _ _ _ ha hb => by rw [map_add]; exact IntermediateField.add_mem _ ha hb)
        (fun _ _ ha => by rw [map_inv₀]; exact IntermediateField.inv_mem _ ha)
        (fun _ _ _ _ ha hb => by rw [map_mul]; exact IntermediateField.mul_mem _ ha hb) hz
    have hfin_y : IsIntegral E (⟨y, hmem⟩ : IntermediateField.adjoin E ({γ x₁} : Set L')) :=
      Algebra.IsIntegral.isIntegral (⟨y, hmem⟩ : IntermediateField.adjoin E ({γ x₁} : Set L'))
    exact (hfin_y.map (IntermediateField.adjoin E ({γ x₁} : Set L')).val).isAlgebraic
  -- Build (α, β) with α(x₀), β(x₀) algebraically independent over K and α(g 1) ≠ β(g 1)!
  have hbuild_embs : ∀ (P Q : Place L' E_L), P ≠ Q →
      (∀ i : Fin n, P.1 (jL (g i)) ≤ 1) →
      (∀ i : Fin n, Q.1 (jL (g i)) ≤ 1) →
      (P.value (∑ i : Fin n, algebraMap L' E_L (a i) * jL (g i)) =
       Q.value (∑ i : Fin n, algebraMap L' E_L (a i) * jL (g i))) →
      (P.value (∑ i : Fin n, algebraMap L' E_L (b i) * jL (g i)) =
       Q.value (∑ i : Fin n, algebraMap L' E_L (b i) * jL (g i))) →
      ∃ (α β : E_K →ₐ[K] L'),
        (∀ i : Fin n, α (g i) = P.value (jL (g i)) ∧ β (g i) = Q.value (jL (g i))) ∧
        Transcendental K (α x₀) ∧
        Transcendental K⟮α x₀⟯ (β x₀) ∧
        α (g ⟨1, by omega⟩) ≠ β (g ⟨1, by omega⟩) := by
    intro P Q hne hPg hQg hEq1 hEq2
    let u : Fin n → L' := fun i => P.value (jL (g i))
    let v : Fin n → L' := fun i => Q.value (jL (g i))
    have hsum_a : ∑ i : Fin n, a i * (u i - v i) = 0 := by
      have h1 : P.value (∑ i : Fin n, algebraMap L' E_L (a i) * jL (g i)) = ∑ i : Fin n, a i * u i := by
        rw [map_sum P.value]
        exact Finset.sum_congr rfl fun i _ => by
          rw [pval_mul P (P.algebraMap_mem_ring _) (hPg i), P.value_algebraMap]
      have h2 : Q.value (∑ i : Fin n, algebraMap L' E_L (a i) * jL (g i)) = ∑ i : Fin n, a i * v i := by
        rw [map_sum Q.value]
        exact Finset.sum_congr rfl fun i _ => by
          rw [pval_mul Q (Q.algebraMap_mem_ring _) (hQg i), Q.value_algebraMap]
      rw [h1, h2] at hEq1
      simpa [mul_sub, Finset.sum_sub_distrib] using sub_eq_zero.mpr hEq1
    have hsum_b : ∑ i : Fin n, b i * (u i - v i) = 0 := by
      have h1 : P.value (∑ i : Fin n, algebraMap L' E_L (b i) * jL (g i)) = ∑ i : Fin n, b i * u i := by
        rw [map_sum P.value]
        exact Finset.sum_congr rfl fun i _ => by
          rw [pval_mul P (P.algebraMap_mem_ring _) (hPg i), P.value_algebraMap]
      have h2 : Q.value (∑ i : Fin n, algebraMap L' E_L (b i) * jL (g i)) = ∑ i : Fin n, b i * v i := by
        rw [map_sum Q.value]
        exact Finset.sum_congr rfl fun i _ => by
          rw [pval_mul Q (Q.algebraMap_mem_ring _) (hQg i), Q.value_algebraMap]
      rw [h1, h2] at hEq2
      simpa [mul_sub, Finset.sum_sub_distrib] using sub_eq_zero.mpr hEq2
    obtain ⟨ik, hik⟩ := hsep_pts P Q hne hPg hQg
    have hd_ne : u ik - v ik ≠ 0 := sub_ne_zero.mpr hik
    let S_uv : Set L' := Set.range u ∪ Set.range v
    let M : IntermediateField K L' := IntermediateField.adjoin K S_uv
    let rem_set : Set L' := {x : L' | ∃ i : Fin n, i ≠ ik ∧ (x = a i ∨ x = b i)}
    have hmem_ik (w : Fin n → L') (hw : ∑ i : Fin n, w i * (u i - v i) = 0)
        (hsub : ∀ i ≠ ik, w i ∈ rem_set) :
        w ik ∈ IntermediateField.adjoin M rem_set := by
      have hsp : w ik * (u ik - v ik) + ∑ i ∈ Finset.univ.erase ik, w i * (u i - v i) = 0 := by
        rwa [Finset.add_sum_erase Finset.univ (fun i => w i * (u i - v i)) (Finset.mem_univ ik)]
      have heq : w ik = -(∑ i ∈ Finset.univ.erase ik, w i * (u i - v i)) / (u ik - v ik) := by
        field_simp [hd_ne]; linear_combination hsp
      rw [heq]
      refine div_mem (neg_mem (sum_mem fun i hi => mul_mem
        (IntermediateField.subset_adjoin M _ (hsub i (Finset.mem_erase.mp hi).1))
        (sub_mem (IntermediateField.algebraMap_mem (IntermediateField.adjoin M rem_set) (⟨u i, IntermediateField.subset_adjoin K S_uv (Or.inl ⟨i, rfl⟩)⟩ : M))
                 (IntermediateField.algebraMap_mem (IntermediateField.adjoin M rem_set) (⟨v i, IntermediateField.subset_adjoin K S_uv (Or.inr ⟨i, rfl⟩)⟩ : M)))))
        (sub_mem (IntermediateField.algebraMap_mem (IntermediateField.adjoin M rem_set) (⟨u ik, IntermediateField.subset_adjoin K S_uv (Or.inl ⟨ik, rfl⟩)⟩ : M))
                 (IntermediateField.algebraMap_mem (IntermediateField.adjoin M rem_set) (⟨v ik, IntermediateField.subset_adjoin K S_uv (Or.inr ⟨ik, rfl⟩)⟩ : M)))
    have hM_trdeg_ge2 : (2 : Cardinal) ≤ Algebra.trdeg K M := by
      let T_M := IntermediateField.adjoin M rem_set
      let Big := T_M.restrictScalars K
      have hmem_all : ∀ s : Fin n ⊕ Fin n, Sum.elim a b s ∈ Big := by
        rintro (i | i)
        · by_cases h : i = ik
          · subst h; exact hmem_ik a hsum_a fun j hj => ⟨j, hj, Or.inl rfl⟩
          · exact IntermediateField.subset_adjoin M _ ⟨i, h, Or.inl rfl⟩
        · by_cases h : i = ik
          · subst h; exact hmem_ik b hsum_b fun j hj => ⟨j, hj, Or.inr rfl⟩
          · exact IntermediateField.subset_adjoin M _ ⟨i, h, Or.inr rfl⟩
      have hBig_ge : (2 * n : Cardinal) ≤ Algebra.trdeg K Big := by
        have hind : AlgebraicIndependent K (fun s : Fin n ⊕ Fin n => (⟨Sum.elim a b s, hmem_all s⟩ : Big)) := by
          rw [algebraicIndependent_iff]; intro p hp
          exact algebraicIndependent_iff.mp hab_ind p (by
            have h1 := congrArg Subtype.val hp
            change Big.val (aeval (fun s => (⟨Sum.elim a b s, hmem_all s⟩ : Big)) p) = 0 at h1
            have hc : Big.val.comp (aeval (fun s => (⟨Sum.elim a b s, hmem_all s⟩ : Big))) = aeval (Sum.elim a b) := by
              apply MvPolynomial.algHom_ext; intro s; simp [aeval_X]
            exact (DFunLike.congr_fun hc p).symm.trans h1)
        simpa [Cardinal.mk_sum, Cardinal.mk_fin, two_mul] using hind.cardinalMk_le_trdeg
      have hrem_le : Algebra.trdeg M T_M ≤ ((2 * n - 2 : ℕ) : Cardinal) := by
        refine (trdeg_adjoin_le_mk _).trans ?_
        let rem_fin : Finset L' := (Finset.univ.erase ik).image a ∪ (Finset.univ.erase ik).image b
        have hsub : rem_set ⊆ (rem_fin : Set L') := by
          rintro x ⟨i, hi, rfl | rfl⟩
          · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, rfl⟩))
          · exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, rfl⟩))
        calc Cardinal.mk rem_set ≤ Cardinal.mk (rem_fin : Set L') := Cardinal.mk_le_mk_of_subset hsub
          _ = (rem_fin.card : Cardinal) := Cardinal.mk_coe_finset
          _ ≤ ((Finset.univ.erase ik).card + (Finset.univ.erase ik).card : Cardinal) := by
            exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
          _ = ((2 * n - 2 : ℕ) : Cardinal) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ ik), Finset.card_fin]; norm_cast; omega
      have hadd := trdeg_add_eq (R := K) (S := M) (A := T_M)
      by_contra hlt; push Not at hlt
      have hle1 : Algebra.trdeg K M ≤ 1 := by
        have hlt' : Algebra.trdeg K M < ((1 : ℕ) : Cardinal) + 1 := by
          norm_num at hlt ⊢; exact hlt
        simpa using Cardinal.lt_natCast_add_one_iff.mp hlt'
      have htot : Algebra.trdeg K Big ≤ ((2 * n - 1 : ℕ) : Cardinal) := by
        calc Algebra.trdeg K Big = Algebra.trdeg K T_M := rfl
          _ = Algebra.trdeg K M + Algebra.trdeg M T_M := hadd.symm
          _ ≤ 1 + ((2 * n - 2 : ℕ) : Cardinal) := add_le_add hle1 hrem_le
          _ = ((2 * n - 1 : ℕ) : Cardinal) := by norm_cast; omega
      have hBig_ge' : ((2 * n : ℕ) : Cardinal) ≤ Algebra.trdeg K Big := by push_cast; exact hBig_ge
      have := Nat.cast_le.mp (hBig_ge'.trans htot); omega
    have htriv_of_place : ∀ (R1 R2 : Place L' E_L),
        (∀ i : Fin n, R1.1 (jL (g i)) ≤ 1) → (∀ i : Fin n, R2.1 (jL (g i)) ≤ 1) →
        (2 : Cardinal) ≤ Algebra.trdeg K (IntermediateField.adjoin K
          (Set.range (fun i => R1.value (jL (g i))) ∪ Set.range (fun i => R2.value (jL (g i))))) →
        ∀ f : E_K, f ≠ 0 → R1.1 (jL f) = 1 := by
      intro R1 R2 hR1g hR2g htr2 f hf
      by_contra hne1
      have hu_in_K : ∀ i : Fin n, ∃ c : K, R1.value (jL (g i)) = algebraMap K L' c := fun i =>
        value_mem_K_of_nontrivial hExtL R1 (hR1g i) hf hne1
      let M2 := IntermediateField.adjoin K (Set.range fun i => R2.value (jL (g i)))
      have hle_M2 : IntermediateField.adjoin K
          (Set.range (fun i => R1.value (jL (g i))) ∪ Set.range (fun i => R2.value (jL (g i)))) ≤ M2 := by
        apply IntermediateField.adjoin_le_iff.mpr
        rintro x (⟨i, hi⟩ | ⟨i, hi⟩)
        · obtain ⟨c, hc⟩ := hu_in_K i; dsimp only at hi; rw [← hi, hc]; exact IntermediateField.algebraMap_mem M2 c
        · dsimp only at hi; rw [← hi]; exact IntermediateField.subset_adjoin K _ ⟨i, rfl⟩
      have hM2_le1 : Algebra.trdeg K M2 ≤ 1 := by
        by_cases htriv2 : ∀ z : E_K, z ≠ 0 → R2.1 (jL z) = 1
        · let β0 : E_K →ₐ[K] L' :=
            { toFun := fun z => R2.value (jL z), map_one' := by simp, map_zero' := by simp,
              map_mul' := fun x y => by
                rw [map_mul, pval_mul R2 (by by_cases h : x = 0 <;> simp [h, htriv2])
                  (by by_cases h : y = 0 <;> simp [h, htriv2])]
              map_add' := fun x y => by
                rw [map_add, map_add R2.value]
              commutes' := fun c => by
                change R2.value (jL (algebraMap K E_K c)) = algebraMap K L' c
                rw [hExtL.commutes c, R2.value_algebraMap] }
          have hsub : M2 ≤ β0.fieldRange :=
            IntermediateField.adjoin_le_iff.mpr fun _ ⟨i, hi⟩ => ⟨g i, hi⟩
          exact (trdeg_le_of_injective (IntermediateField.inclusion hsub) (IntermediateField.inclusion_injective _)).trans
            (htr_range_le1 β0)
        · push Not at htriv2; obtain ⟨z, hz, hz_ne1⟩ := htriv2
          have hM2_bot : M2 = ⊥ := by
            refine le_antisymm (IntermediateField.adjoin_le_iff.mpr fun _ ⟨i, hi⟩ => ?_) bot_le
            obtain ⟨c, hc⟩ := value_mem_K_of_nontrivial hExtL R2 (hR2g i) hz hz_ne1
            exact ⟨c, hc.symm.trans hi⟩
          rw [hM2_bot]
          have h0 : Algebra.trdeg K (⊥ : IntermediateField K L') = 0 := trdeg_eq_zero
          rw [h0]; exact bot_le
      have : (2 : Cardinal) ≤ 1 := htr2.trans
        ((trdeg_le_of_injective (IntermediateField.inclusion hle_M2) (IntermediateField.inclusion_injective _)).trans hM2_le1)
      norm_num at this
    have htrivP := htriv_of_place P Q hPg hQg hM_trdeg_ge2
    have htrivQ := htriv_of_place Q P hQg hPg (by rwa [Set.union_comm])
    let α : E_K →ₐ[K] L' :=
      { toFun := fun z => P.value (jL z), map_one' := by simp, map_zero' := by simp,
        map_mul' := fun x y => by
          rw [map_mul, pval_mul P (by by_cases h : x = 0 <;> simp [h, htrivP])
            (by by_cases h : y = 0 <;> simp [h, htrivP])]
        map_add' := fun x y => by
          rw [map_add, map_add P.value]
        commutes' := fun c => by
          change P.value (jL (algebraMap K E_K c)) = algebraMap K L' c
          rw [hExtL.commutes c, P.value_algebraMap] }
    let β : E_K →ₐ[K] L' :=
      { toFun := fun z => Q.value (jL z), map_one' := by simp, map_zero' := by simp,
        map_mul' := fun x y => by
          rw [map_mul, pval_mul Q (by by_cases h : x = 0 <;> simp [h, htrivQ])
            (by by_cases h : y = 0 <;> simp [h, htrivQ])]
        map_add' := fun x y => by
          rw [map_add, map_add Q.value]
        commutes' := fun c => by
          change Q.value (jL (algebraMap K E_K c)) = algebraMap K L' c
          rw [hExtL.commutes c, Q.value_algebraMap] }
    have htr_pair : (2 : Cardinal) ≤ Algebra.trdeg K (IntermediateField.adjoin K ((α.fieldRange : Set L') ∪ (β.fieldRange : Set L'))) := by
      have hsub : M ≤ IntermediateField.adjoin K ((α.fieldRange : Set L') ∪ (β.fieldRange : Set L')) := by
        apply IntermediateField.adjoin_le_iff.mpr
        rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · exact IntermediateField.subset_adjoin K _ (Or.inl ⟨g i, rfl⟩)
        · exact IntermediateField.subset_adjoin K _ (Or.inr ⟨g i, rfl⟩)
      exact hM_trdeg_ge2.trans (trdeg_le_of_injective (IntermediateField.inclusion hsub) (IntermediateField.inclusion_injective _))
    have htr_le1_of_alg (E : IntermediateField K L') (hE : Algebra.trdeg K E ≤ 1)
        (hαE : ∀ y ∈ α.fieldRange, IsAlgebraic E y) (hβE : ∀ y ∈ β.fieldRange, IsAlgebraic E y) : False := by
      have : (2 : Cardinal) ≤ 1 := htr_pair.trans (trdeg_le_one_of_pair_alg α.fieldRange β.fieldRange E hE hαE hβE)
      norm_num at this
    have htr_simple (x : L') : Algebra.trdeg K K⟮x⟯ ≤ 1 :=
      (trdeg_adjoin_le_mk ({x} : Set L')).trans (by
        have : Cardinal.mk ({x} : Set L') = 1 := Cardinal.mk_singleton x
        rw [this])
    have hαx_tr : Transcendental K (α x₀) := fun ha =>
      htr_le1_of_alg K⟮β x₀⟯ (htr_simple (β x₀))
        (fun y hy => by
          haveI : FiniteDimensional K K⟮α x₀⟯ := IntermediateField.adjoin.finiteDimensional ha.isIntegral
          have hfin := htr_EK_alg α K⟮α x₀⟯ (IntermediateField.mem_adjoin_simple_self K (α x₀)) y hy
          have hK_int : IsIntegral K y := isIntegral_trans (R := K) (A := K⟮α x₀⟯) y hfin.isIntegral
          exact (hK_int.tower_top (A := K⟮β x₀⟯)).isAlgebraic)
        (htr_EK_alg β K⟮β x₀⟯ (IntermediateField.mem_adjoin_simple_self K (β x₀)))
    have hβ_tr_over : Transcendental K⟮α x₀⟯ (β x₀) := fun ha =>
      htr_le1_of_alg K⟮α x₀⟯ (htr_simple (α x₀))
        (htr_EK_alg α K⟮α x₀⟯ (IntermediateField.mem_adjoin_simple_self K (α x₀)))
        (fun y hy => by
          let Eβ : IntermediateField K⟮α x₀⟯ L' := IntermediateField.adjoin K⟮α x₀⟯ ({β x₀} : Set L')
          have h1 := htr_EK_alg β (Eβ.restrictScalars K) (IntermediateField.mem_adjoin_simple_self K⟮α x₀⟯ (β x₀)) y hy
          haveI : FiniteDimensional K⟮α x₀⟯ Eβ := IntermediateField.adjoin.finiteDimensional ha.isIntegral
          haveI : IsScalarTower K⟮α x₀⟯ Eβ L' := IsScalarTower.of_algebraMap_eq fun _ => rfl
          exact (isIntegral_trans (R := K⟮α x₀⟯) (A := Eβ) y (show IsIntegral Eβ y from h1.isIntegral)).isAlgebraic)
    have hg1_ne : α (g ⟨1, by omega⟩) ≠ β (g ⟨1, by omega⟩) := fun he => by
      have hg1_alg : Algebra.IsAlgebraic K⟮g ⟨1, by omega⟩⟯ E_K := by
        have hadd := trdeg_add_eq (R := K) (S := K⟮g ⟨1, by omega⟩⟯) (A := E_K)
        have hge1 : (1 : Cardinal) ≤ Algebra.trdeg K K⟮g ⟨1, by omega⟩⟯ := by
          have hind : AlgebraicIndependent K (fun _ : Fin 1 => (⟨g ⟨1, by omega⟩, IntermediateField.mem_adjoin_simple_self K _⟩ : K⟮g ⟨1, by omega⟩⟯)) := by
            rw [algebraicIndependent_iff]; intro p hp
            let q : Polynomial K := p.eval₂Hom Polynomial.C ![Polynomial.X]
            have hq0 : Polynomial.aeval (g ⟨1, by omega⟩) q = 0 := by
              rw [show Polynomial.aeval (g ⟨1, by omega⟩) q =
                aeval (fun _ : Fin 1 => g ⟨1, by omega⟩) p by
                  dsimp only [q]
                  rw [MvPolynomial.as_sum p, map_sum, map_sum, map_sum]
                  refine Finset.sum_congr rfl fun m _ => ?_
                  simp [MvPolynomial.eval₂Hom_monomial, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]]
              have hc : K⟮g ⟨1, by omega⟩⟯.val.comp (aeval (fun _ : Fin 1 => (⟨g ⟨1, by omega⟩, IntermediateField.mem_adjoin_simple_self K _⟩ : K⟮g ⟨1, by omega⟩⟯))) =
                  aeval (fun _ : Fin 1 => g ⟨1, by omega⟩) := by
                apply MvPolynomial.algHom_ext; intro _; simp [aeval_X]
              exact (DFunLike.congr_fun hc p).symm.trans (congrArg Subtype.val hp)
            have hq_eq0 : q = 0 := transcendental_iff_injective.mp hg1_tr (by simpa using hq0)
            ext m
            have hc := congrArg (fun r : Polynomial K => r.coeff (m 0)) hq_eq0
            dsimp only [q] at hc
            rw [MvPolynomial.as_sum p, map_sum, Polynomial.coeff_zero, ← Polynomial.lcoeff_apply, map_sum] at hc
            simp only [Polynomial.lcoeff_apply] at hc
            rw [Finset.sum_eq_single m (fun u _ hne => by
              have hne0 : u 0 ≠ m 0 := fun h => hne (Finsupp.ext fun i => by fin_cases i; exact h)
              simp [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
                Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne0.symm])
              (fun hn => by simp [notMem_support_iff.mp hn])] at hc
            simpa [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)] using hc
          simpa using hind.cardinalMk_le_trdeg
        have htr0 : Algebra.trdeg K⟮g ⟨1, by omega⟩⟯ E_K = 0 := by
          by_contra hne0
          have hpos : (1 : Cardinal) ≤ Algebra.trdeg K⟮g ⟨1, by omega⟩⟯ E_K :=
            Cardinal.one_le_iff_ne_zero.mpr hne0
          have : (2 : Cardinal) ≤ 1 := calc (2 : Cardinal) = 1 + 1 := by norm_num
            _ ≤ Algebra.trdeg K K⟮g ⟨1, by omega⟩⟯ + Algebra.trdeg K⟮g ⟨1, by omega⟩⟯ E_K := add_le_add hge1 hpos
            _ = Algebra.trdeg K E_K := hadd
            _ ≤ 1 := htr_EK
          norm_num at this
        exact trdeg_eq_zero_iff.mp htr0
      refine htr_le1_of_alg α.fieldRange (htr_range_le1 α) (fun y hy => isAlgebraic_algebraMap (⟨y, hy⟩ : α.fieldRange))
        (fun y ⟨z, hz⟩ => by
          rw [← hz]
          have hzg := hg1_alg.isAlgebraic z
          let φg : K⟮g ⟨1, by omega⟩⟯ →+* α.fieldRange :=
            { toFun := fun w => ⟨β w.val, by
                obtain ⟨p, q, hq⟩ := (IntermediateField.mem_adjoin_simple_iff K w.val).mp w.property
                rw [hq, map_div₀]
                have hpm (r : Polynomial K) : β (Polynomial.aeval (g ⟨1, by omega⟩) r) ∈ α.fieldRange := by
                  induction r using Polynomial.induction_on' with
                  | add a b ha hb => simp only [map_add]; exact α.fieldRange.add_mem ha hb
                  | monomial k c =>
                    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
                      map_mul, map_pow, β.commutes, ← he]
                    exact α.fieldRange.mul_mem (by rw [← α.commutes]; exact ⟨algebraMap K E_K c, rfl⟩)
                      (pow_mem (show α (g ⟨1, by omega⟩) ∈ α.fieldRange from ⟨g ⟨1, by omega⟩, rfl⟩) k)
                exact div_mem (hpm p) (hpm q)⟩
              map_one' := Subtype.ext (map_one β), map_zero' := Subtype.ext (map_zero β),
              map_mul' := fun x y => Subtype.ext (map_mul β x.val y.val),
              map_add' := fun x y => Subtype.ext (map_add β x.val y.val) }
          obtain ⟨P, hP_mon, hP_ev⟩ := hzg.isIntegral
          refine ⟨P.map φg, (hP_mon.map φg).ne_zero, ?_⟩
          rw [Polynomial.aeval_def, Polynomial.eval₂_map]
          have hcomp : (algebraMap α.fieldRange L').comp φg = β.toRingHom.comp (algebraMap K⟮g ⟨1, by omega⟩⟯ E_K) := rfl
          rw [hcomp, ← Polynomial.hom_eval₂ P (algebraMap K⟮g ⟨1, by omega⟩⟯ E_K) β.toRingHom z]; change β (Polynomial.eval₂ _ z P) = 0; rw [hP_ev, map_zero])
    exact ⟨α, β, fun _ => ⟨rfl, rfl⟩, hαx_tr, hβ_tr_over, hg1_ne⟩
  obtain ⟨α₁, β₁, h1_uv, hα1_tr, hβ1_tr, h1_g1_ne⟩ :=
    hbuild_embs P₁ Q₁ hP1_ne hP1_g hQ1_g h1_eq.1 h1_eq.2
  obtain ⟨α₂, β₂, h2_uv, hα2_tr, hβ2_tr, h2_g1_ne⟩ :=
    hbuild_embs P₂ Q₂ hP2_ne hP2_g hQ2_g h2_eq.1 h2_eq.2
  -- Helper: AlgebraicIndependent K ![α x₀, β x₀] from α x₀ transcendental over K and β x₀ transcendental over K⟮α x₀⟯!
  have hpair_ind (x y : L') (hx : Transcendental K x) (hy : Transcendental K⟮x⟯ y) :
      AlgebraicIndependent K ![x, y] := by
    rw [algebraicIndependent_iff]; intro p hp
    let q : Polynomial K⟮x⟯ :=
      (mvToPolyX1 p).map (Polynomial.aeval (⟨x, IntermediateField.mem_adjoin_simple_self K x⟩ : K⟮x⟯)).toRingHom
    have hq0 : Polynomial.aeval y q = 0 := by
      have : Polynomial.aeval y q = aeval ![x, y] p := by
        rw [← eval_mvToPolyX1 p x y, Polynomial.aeval_def, Polynomial.eval₂_map]
        congr 1; apply Polynomial.ringHom_ext <;> simp
      rw [this, hp]
    have hq_eq0 : q = 0 := by by_contra hne; exact hy ⟨q, hne, hq0⟩
    ext m
    have hcoeff_q : (q.coeff (m 1)).val =
        ∑ u ∈ p.support, if u 1 = m 1 then Polynomial.aeval x (Polynomial.C (p.coeff u) * Polynomial.X ^ u 0) else 0 := by
      have h1 : q.coeff (m 1) = Polynomial.aeval (⟨x, IntermediateField.mem_adjoin_simple_self K x⟩ : K⟮x⟯)
          ((mvToPolyX1 p).coeff (m 1)) := Polynomial.coeff_map _ _
      rw [h1, show (mvToPolyX1 p).coeff (m 1) =
          ∑ u ∈ p.support, (Polynomial.C (Polynomial.C (p.coeff u) * Polynomial.X ^ u 0) * Polynomial.X ^ u 1).coeff (m 1) from by
            dsimp only [mvToPolyX1]; rw [← Polynomial.lcoeff_apply, map_sum]; rfl,
        map_sum]
      change K⟮x⟯.val (∑ u ∈ p.support, _) = _; rw [map_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu1 : u 1 = m 1
      · rw [ite_eq_left hu1, Polynomial.coeff_C_mul_X_pow, ite_eq_left hu1.symm]
        exact (Polynomial.aeval_algHom_apply K⟮x⟯.val (⟨x, IntermediateField.mem_adjoin_simple_self K x⟩ : K⟮x⟯) _).symm
      · rw [ite_eq_right hu1, Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hu1), map_zero, map_zero]
    let rx : Polynomial K := ∑ u ∈ p.support, if u 1 = m 1 then Polynomial.C (p.coeff u) * Polynomial.X ^ u 0 else 0
    have hrx_ev : Polynomial.aeval x rx = 0 := by
      have h0 : (q.coeff (m 1)).val = 0 := by rw [hq_eq0]; simp
      rw [hcoeff_q] at h0; rw [← h0]; dsimp only [rx]; rw [map_sum]
      exact Finset.sum_congr rfl fun u _ => by by_cases hu1 : u 1 = m 1 <;> simp [hu1]
    have hrx0 : rx = 0 := transcendental_iff_injective.mp hx (by simpa using hrx_ev)
    have hcm : ∑ u ∈ p.support, (if u 1 = m 1 then Polynomial.C (p.coeff u) * Polynomial.X ^ u 0 else 0).coeff (m 0) = 0 := by
      have h := congrArg (fun r : Polynomial K => r.coeff (m 0)) hrx0
      rw [Polynomial.coeff_zero] at h; rw [← h]; dsimp only [rx]; rw [← Polynomial.lcoeff_apply, map_sum]; rfl
    by_cases hm : m ∈ p.support
    · rw [Finset.sum_eq_single_of_mem m hm (fun u _ hne => by
        by_cases hu1 : u 1 = m 1
        · rw [ite_eq_left hu1]
          have hu0 : u 0 ≠ m 0 := fun h => hne (Finsupp.ext fun i => by fin_cases i; exact h; exact hu1)
          rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hu0)]
        · rw [ite_eq_right hu1, Polynomial.coeff_zero])] at hcm
      rw [ite_eq_left rfl, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl] at hcm; exact hcm
    · exact notMem_support_iff.mp hm
  have hind₁ : AlgebraicIndependent K ![α₁ x₀, β₁ x₀] := hpair_ind _ _ hα1_tr hβ1_tr
  have hind₂ : AlgebraicIndependent K ![α₂ x₀, β₂ x₀] := hpair_ind _ _ hα2_tr hβ2_tr
  -- Step 1: φ₀ : K(α₁ x₀, β₁ x₀) ≃+* K(α₂ x₀, β₂ x₀) sending α₁ x₀ ↦ α₂ x₀, β₁ x₀ ↦ β₂ x₀!
  let K0₁ := IntermediateField.adjoin K (Set.range ![α₁ x₀, β₁ x₀])
  let K0₂ := IntermediateField.adjoin K (Set.range ![α₂ x₀, β₂ x₀])
  let eM1 : MvPolynomial (Fin 2) K →ₐ[K] K0₁ :=
    aeval (fun i => ⟨![α₁ x₀, β₁ x₀] i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩)
  let eM2 : MvPolynomial (Fin 2) K →ₐ[K] K0₂ :=
    aeval (fun i => ⟨![α₂ x₀, β₂ x₀] i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩)
  have heM_frac (x y : L') (hxy : AlgebraicIndependent K ![x, y]) :
      let K0 := IntermediateField.adjoin K (Set.range ![x, y])
      let eM : MvPolynomial (Fin 2) K →ₐ[K] K0 :=
        aeval (fun i => ⟨![x, y] i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩)
      @IsFractionRing (MvPolynomial (Fin 2) K) _ K0 _ eM.toRingHom.toAlgebra := by
    intro K0 eM; letI : Algebra (MvPolynomial (Fin 2) K) K0 := eM.toRingHom.toAlgebra
    have hinj : Function.Injective eM.toRingHom := fun a b hab =>
      sub_eq_zero.mp (algebraicIndependent_iff.mp hxy (a - b) (by
        have hc : K0.val.comp eM = aeval ![x, y] := by apply MvPolynomial.algHom_ext; intro i; simp [eM, aeval_X]
        rw [map_sub, sub_eq_zero]
        exact (DFunLike.congr_fun hc a).symm.trans ((congrArg Subtype.val hab).trans (DFunLike.congr_fun hc b))))
    haveI : FaithfulSMul (MvPolynomial (Fin 2) K) K0 := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
    have hmain : ∀ z ∈ K0, ∃ p q : MvPolynomial (Fin 2) K, q ≠ 0 ∧ z = (eM p).val / (eM q).val := fun z hz =>
      IntermediateField.adjoin_induction _
        (fun w ⟨i, hi⟩ => ⟨X i, 1, one_ne_zero, by simp [eM, hi]⟩)
        (fun c => ⟨C c, 1, one_ne_zero, by simp [eM]⟩)
        (fun u v _ _ ⟨p1, q1, hq1, hu⟩ ⟨p2, q2, hq2, hv⟩ =>
          ⟨p1 * q2 + p2 * q1, q1 * q2, mul_ne_zero hq1 hq2, by
            have hq1' : (eM q1).val ≠ 0 := fun h0 => hq1 (hinj (by change eM q1 = eM 0; rw [map_zero]; exact Subtype.ext h0))
            have hq2' : (eM q2).val ≠ 0 := fun h0 => hq2 (hinj (by change eM q2 = eM 0; rw [map_zero]; exact Subtype.ext h0))
            rw [hu, hv]; field_simp [hq1', hq2']; simp only [map_add, map_mul, IntermediateField.coe_add, IntermediateField.coe_mul]; ring⟩)
        (fun u _ ⟨p, q, hq, hu⟩ => by
          by_cases hp : p = 0
          · exact ⟨0, 1, one_ne_zero, by rw [hu, hp]; simp⟩
          · exact ⟨q, p, hp, by rw [hu]; simp [inv_div]⟩)
        (fun u v _ _ ⟨p1, q1, hq1, hu⟩ ⟨p2, q2, hq2, hv⟩ =>
          ⟨p1 * p2, q1 * q2, mul_ne_zero hq1 hq2, by
            rw [hu, hv]; simp only [map_mul, IntermediateField.coe_mul]; ring⟩) hz
    refine IsFractionRing.of_field _ _ fun ⟨z, hz⟩ => ?_
    obtain ⟨p, q, _, hpq⟩ := hmain z hz
    exact ⟨p, q, Subtype.ext hpq⟩
  letI : Algebra (MvPolynomial (Fin 2) K) K0₁ := eM1.toRingHom.toAlgebra
  letI : Algebra (MvPolynomial (Fin 2) K) K0₂ := eM2.toRingHom.toAlgebra
  haveI : IsFractionRing (MvPolynomial (Fin 2) K) K0₁ := heM_frac _ _ hind₁
  haveI : IsFractionRing (MvPolynomial (Fin 2) K) K0₂ := heM_frac _ _ hind₂
  let rId : MvPolynomial (Fin 2) K ≃+* MvPolynomial (Fin 2) K := RingEquiv.refl _
  let φ₀ : K0₁ ≃+* K0₂ := IsLocalization.ringEquivOfRingEquiv K0₁ K0₂ rId (MulEquivClass.map_nonZeroDivisors rId)
  have hφ₀_K (c : K) : φ₀ (algebraMap K K0₁ c) = algebraMap K K0₂ c := by
    have h := IsLocalization.ringEquivOfRingEquiv_eq (S := K0₁) (Q := K0₂) (j := rId) (MulEquivClass.map_nonZeroDivisors rId) (C c)
    change φ₀ (eM1 (C c)) = eM2 (C c) at h
    have h1 : eM1 (C c) = algebraMap K K0₁ c := by simp [eM1]
    have h2 : eM2 (C c) = algebraMap K K0₂ c := by simp [eM2]
    rwa [h1, h2] at h
  have hφ₀_x : φ₀ ⟨α₁ x₀, IntermediateField.subset_adjoin K _ ⟨0, rfl⟩⟩ =
      ⟨α₂ x₀, IntermediateField.subset_adjoin K _ ⟨0, rfl⟩⟩ := by
    have h := IsLocalization.ringEquivOfRingEquiv_eq (S := K0₁) (Q := K0₂) (j := rId) (MulEquivClass.map_nonZeroDivisors rId) (X 0)
    change φ₀ (eM1 (X 0)) = eM2 (X 0) at h
    simpa [eM1, eM2] using h
  have hφ₀_y : φ₀ ⟨β₁ x₀, IntermediateField.subset_adjoin K _ ⟨1, rfl⟩⟩ =
      ⟨β₂ x₀, IntermediateField.subset_adjoin K _ ⟨1, rfl⟩⟩ := by
    have h := IsLocalization.ringEquivOfRingEquiv_eq (S := K0₁) (Q := K0₂) (j := rId) (MulEquivClass.map_nonZeroDivisors rId) (X 1)
    change φ₀ (eM1 (X 1)) = eM2 (X 1) at h
    simpa [eM1, eM2] using h
  -- Step 2: extend φ₀ to φ₁ : K0₁⟮α₁ x₁⟯ ≃+* K0₂⟮α₂ x₁⟯ using irred_eval_of_transcendental over K⟮β₁ x₀⟯!
  have hα1_tr_over : Transcendental K⟮β₁ x₀⟯ (α₁ x₀) := fun ⟨q, hq_ne, hq_ev⟩ => by
    have hrepr : ∀ k : ℕ, ∃ a b : Polynomial K, b ≠ 0 ∧ (q.coeff k).val = Polynomial.aeval (β₁ x₀) a / Polynomial.aeval (β₁ x₀) b := fun k => by
      obtain ⟨a, b, hab⟩ := (IntermediateField.mem_adjoin_simple_iff K (q.coeff k).val).mp (q.coeff k).property
      by_cases hk : q.coeff k = 0
      · exact ⟨0, 1, one_ne_zero, by simp [hk]⟩
      · have hb : b ≠ 0 := fun h0 => hk (Subtype.ext (by rw [hab, h0, map_zero, div_zero]; rfl))
        exact ⟨a, b, hb, hab⟩
    choose num den hden_ne hcoeff_eq using hrepr
    let D : Polynomial K := ∏ k ∈ q.support, den k
    have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hden_ne k
    have hD_val_ne : Polynomial.aeval (β₁ x₀) D ≠ 0 := by
      have hβ1_tr : Transcendental K (β₁ x₀) := fun ha =>
        hβ1_tr (by
          obtain ⟨r, hr0, hr⟩ := ha
          exact ⟨r.map (algebraMap K K⟮α₁ x₀⟯), Polynomial.map_ne_zero hr0, by
            simpa [Polynomial.aeval_map_algebraMap] using hr⟩)
      exact fun h0 => hD_ne (transcendental_iff_injective.mp hβ1_tr (by simpa using h0))
    let emb1 : Polynomial K →+* MvPolynomial (Fin 2) K := Polynomial.eval₂RingHom C (X 1)
    let p : MvPolynomial (Fin 2) K :=
      ∑ k ∈ q.support, emb1 (num k * ∏ j ∈ q.support.erase k, den j) * X 0 ^ k
    have hp_ev : aeval ![α₁ x₀, β₁ x₀] p = 0 := by
      have hmul : Polynomial.aeval (β₁ x₀) D * Polynomial.aeval (α₁ x₀) q = 0 := by rw [hq_ev, mul_zero]
      rw [← hmul]; dsimp only [p]
      change _ = Polynomial.aeval (β₁ x₀) D * Polynomial.eval₂ (algebraMap K⟮β₁ x₀⟯ L') (α₁ x₀) q
      rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum,
        show ∑ k ∈ Finset.range (q.natDegree + 1), Polynomial.aeval (β₁ x₀) D * (algebraMap K⟮β₁ x₀⟯ L' (q.coeff k) * α₁ x₀ ^ k) =
          ∑ k ∈ q.support, Polynomial.aeval (β₁ x₀) D * ((q.coeff k).val * α₁ x₀ ^ k) from
          (Finset.sum_subset (fun k hk => Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp k hk)))
            (fun k _ hk => by simp [Polynomial.notMem_support_iff.mp hk])).symm]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hev1 (r : Polynomial K) : aeval ![α₁ x₀, β₁ x₀] (emb1 r) = Polynomial.aeval (β₁ x₀) r := by
        induction r using Polynomial.induction_on' with
        | add a b ha hb => simp [map_add, ha, hb]
        | monomial m c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp [emb1, map_mul, map_pow]
      rw [map_mul, map_pow, aeval_X, Matrix.cons_val_zero, hev1,
        map_mul, hcoeff_eq k, show D = den k * ∏ j ∈ q.support.erase k, den j from (Finset.mul_prod_erase q.support den hk).symm, map_mul]
      have hd_ne : Polynomial.aeval (β₁ x₀) (den k) ≠ 0 := fun h0 =>
        hD_val_ne (by rw [show D = den k * ∏ j ∈ q.support.erase k, den j from (Finset.mul_prod_erase _ _ hk).symm, map_mul, h0, zero_mul])
      field_simp [hd_ne]
    have hp_ne : p ≠ 0 := by
      obtain ⟨k0, hk0⟩ := Polynomial.support_nonempty.mpr hq_ne
      intro h0
      let Q_poly : Polynomial K := num k0 * ∏ j ∈ q.support.erase k0, den j
      have hQ_ne : Q_poly ≠ 0 :=
        mul_ne_zero (fun hn => (Polynomial.mem_support_iff.mp hk0) (Subtype.ext (by rw [hcoeff_eq k0, hn, map_zero, zero_div]; rfl)))
          (Finset.prod_ne_zero_iff.mpr fun j _ => hden_ne j)
      obtain ⟨m0, hm0⟩ := Polynomial.support_nonempty.mpr hQ_ne
      have hc := congrArg (fun _mv => _mv.coeff (Finsupp.single 0 k0 + Finsupp.single 1 m0)) h0
      dsimp only [p] at hc; rw [MvPolynomial.coeff_zero, coeff_sum] at hc
      rw [Finset.sum_eq_single k0 (fun k _ hne => by
        have h1 : ∀ r : Polynomial K,
            (emb1 r * X 0 ^ k).coeff (Finsupp.single 0 k0 + Finsupp.single 1 m0) = 0 := fun r => by
          induction r using Polynomial.induction_on' with
          | add a b ha hb => simp [map_add, add_mul, MvPolynomial.coeff_add, ha, hb]
          | monomial m c =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
            simp only [emb1, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]
            rw [show (C c * (X 1 : MvPolynomial (Fin 2) K) ^ m * X 0 ^ k) =
                monomial (Finsupp.single 0 k + Finsupp.single 1 m) c by
                  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
                  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
                    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]; ring]
            rw [coeff_monomial, ite_eq_right]
            intro he; exact hne (by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 0) he)
        exact h1 _) (fun hn => (hn hk0).elim)] at hc
      have hcm : (emb1 Q_poly * X 0 ^ k0).coeff (Finsupp.single 0 k0 + Finsupp.single 1 m0) = Q_poly.coeff m0 := by
        have hsum_q : Q_poly = ∑ m ∈ Q_poly.support, Polynomial.monomial m (Q_poly.coeff m) :=
          Polynomial.as_sum_support Q_poly
        conv_lhs => rw [hsum_q]
        rw [map_sum, Finset.sum_mul, coeff_sum]
        rw [Finset.sum_eq_single_of_mem m0 hm0 (fun m _ hne => by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
          simp only [emb1, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]
          rw [show (C (Q_poly.coeff m) * (X 1 : MvPolynomial (Fin 2) K) ^ m * X 0 ^ k0) =
              monomial (Finsupp.single 0 k0 + Finsupp.single 1 m) (Q_poly.coeff m) by
                rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
                simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
                  Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]; ring]
          rw [coeff_monomial, ite_eq_right]
          intro he; exact hne (by simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 1) he))]
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        simp only [emb1, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]
        rw [show (C (Q_poly.coeff m0) * (X 1 : MvPolynomial (Fin 2) K) ^ m0 * X 0 ^ k0) =
            monomial (Finsupp.single 0 k0 + Finsupp.single 1 m0) (Q_poly.coeff m0) by
              rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
              simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
                Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]; ring]
        rw [coeff_monomial, ite_eq_left rfl]
      rw [hcm] at hc; exact (Polynomial.mem_support_iff.mp hm0) hc
    exact hp_ne (algebraicIndependent_iff.mp hind₁ p hp_ev)
  let p_α₁ : Polynomial K0₁ :=
    (mvToPolyX1 (polyK l)).map (Polynomial.aeval (⟨α₁ x₀, IntermediateField.subset_adjoin K _ ⟨0, rfl⟩⟩ : K0₁)).toRingHom
  have hp_α₁_irr : Irreducible p_α₁ := by
    have hirr := irred_eval_of_transcendental (hpolyK_irred_over K⟮β₁ x₀⟯)
      (by simpa [degreeOf_map_eq_of_injective (algebraMap K K⟮β₁ x₀⟯).injective] using hpolyK_deg1)
      hα1_tr_over
    have heq_sub : (IntermediateField.adjoin K⟮β₁ x₀⟯ ({α₁ x₀} : Set L')).restrictScalars K = K0₁ := by
      apply le_antisymm
      · intro w hw
        exact IntermediateField.adjoin_induction _
          (fun u hu => by rw [Set.mem_singleton_iff.mp hu]; exact IntermediateField.subset_adjoin K _ ⟨0, rfl⟩)
          (fun c => by
            change c.val ∈ K0₁
            exact IntermediateField.adjoin_induction _
              (fun u hu => by rw [Set.mem_singleton_iff.mp hu]; exact IntermediateField.subset_adjoin K _ ⟨1, rfl⟩)
              (fun k => IntermediateField.algebraMap_mem K0₁ k)
              (fun _ _ _ _ ha hb => K0₁.add_mem ha hb)
              (fun _ _ ha => K0₁.inv_mem ha)
              (fun _ _ _ _ ha hb => K0₁.mul_mem ha hb) c.property)
          (fun _ _ _ _ ha hb => K0₁.add_mem ha hb)
          (fun _ _ ha => K0₁.inv_mem ha)
          (fun _ _ _ _ ha hb => K0₁.mul_mem ha hb) hw
      · apply IntermediateField.adjoin_le_iff.mpr; rintro _ ⟨i, rfl⟩; fin_cases i
        · exact IntermediateField.mem_adjoin_simple_self K⟮β₁ x₀⟯ (α₁ x₀)
        · exact IntermediateField.algebraMap_mem (IntermediateField.adjoin K⟮β₁ x₀⟯ ({α₁ x₀} : Set L'))
            (⟨β₁ x₀, IntermediateField.mem_adjoin_simple_self K (β₁ x₀)⟩ : K⟮β₁ x₀⟯)
    let e_eq : IntermediateField.adjoin K⟮β₁ x₀⟯ ({α₁ x₀} : Set L') ≃+* K0₁ :=
      { toFun := fun z => ⟨z.val, (show z.val ∈ (IntermediateField.adjoin K⟮β₁ x₀⟯ ({α₁ x₀} : Set L')).restrictScalars K from z.property) |> fun hz => by rw [heq_sub] at hz; exact hz⟩
        invFun := fun z => ⟨z.val, by
          have hz : z.val ∈ (IntermediateField.adjoin K⟮β₁ x₀⟯ ({α₁ x₀} : Set L')).restrictScalars K := by rw [heq_sub]; exact z.property
          exact hz⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl
        map_mul' := fun _ _ => Subtype.ext rfl
        map_add' := fun _ _ => Subtype.ext rfl }
    have hmap_p : ((mvToPolyX1 (MvPolynomial.map (algebraMap K K⟮β₁ x₀⟯) (polyK l))).map
        (Polynomial.aeval (⟨α₁ x₀, IntermediateField.mem_adjoin_simple_self K⟮β₁ x₀⟯ (α₁ x₀)⟩ :
          IntermediateField.adjoin K⟮β₁ x₀⟯ ({α₁ x₀} : Set L'))).toRingHom).map
        e_eq.toRingHom = p_α₁ := by
      dsimp only [p_α₁]
      have hmv : mvToPolyX1 (MvPolynomial.map (algebraMap K K⟮β₁ x₀⟯) (polyK l)) =
          (mvToPolyX1 (polyK l)).map (Polynomial.mapRingHom (algebraMap K K⟮β₁ x₀⟯)) := by
        dsimp only [mvToPolyX1]; rw [Polynomial.map_sum]
        have hsupp : (MvPolynomial.map (algebraMap K K⟮β₁ x₀⟯) (polyK l)).support = (polyK l).support := by
          ext m; simp [MvPolynomial.mem_support_iff, coeff_map, map_eq_zero_iff _ (algebraMap K K⟮β₁ x₀⟯).injective]
        rw [hsupp]; exact Finset.sum_congr rfl fun m _ => by simp [coeff_map]
      rw [hmv, Polynomial.map_map, Polynomial.map_map]
      congr 1
      apply Polynomial.ringHom_ext
      · intro c; apply Subtype.ext
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.coe_mapRingHom, Polynomial.map_C, AlgHom.toRingHom_eq_coe, Polynomial.aeval_C]
        change algebraMap K⟮β₁ x₀⟯ L' (algebraMap K K⟮β₁ x₀⟯ c) = algebraMap K L' c
        exact (IsScalarTower.algebraMap_apply K K⟮β₁ x₀⟯ L' c).symm
      · apply Subtype.ext
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.coe_mapRingHom, Polynomial.map_X, AlgHom.toRingHom_eq_coe, Polynomial.aeval_X]
        rfl
    rw [← hmap_p]; exact hirr.map (Polynomial.mapEquiv e_eq)
  obtain ⟨φ₁, hφ₁_base, hφ₁_x1⟩ := extend_equiv_simple φ₀ hp_α₁_irr
    (x₁ := α₁ x₁) (x₂ := α₂ x₁)
    (by
      have h2 : aeval ![α₁ x₀, α₁ x₁] (polyK l) = 0 := by
        have hc : α₁.comp (aeval ![x₀, x₁]) = aeval ![α₁ x₀, α₁ x₁] := by
          apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [aeval_X]
        exact (DFunLike.congr_fun hc (polyK l)).symm.trans (by rw [AlgHom.comp_apply, hmK.aeval_eq_zero, map_zero])
      rw [← eval_mvToPolyX1 (polyK l) (α₁ x₀) (α₁ x₁)] at h2
      rw [show p_α₁ = (mvToPolyX1 (polyK l)).map (Polynomial.aeval (⟨α₁ x₀, IntermediateField.subset_adjoin K _ ⟨0, rfl⟩⟩ : K0₁)).toRingHom from rfl,
        Polynomial.eval₂_map]
      rw [← h2]; congr 1; apply Polynomial.ringHom_ext
      · intro c; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C]; exact (IsScalarTower.algebraMap_apply K K0₁ L' c).symm
      · simp [Polynomial.aeval_algHom_apply])
    (by
      have h2 : aeval ![α₂ x₀, α₂ x₁] (polyK l) = 0 := by
        have hc : α₂.comp (aeval ![x₀, x₁]) = aeval ![α₂ x₀, α₂ x₁] := by
          apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [aeval_X]
        exact (DFunLike.congr_fun hc (polyK l)).symm.trans (by rw [AlgHom.comp_apply, hmK.aeval_eq_zero, map_zero])
      rw [← eval_mvToPolyX1 (polyK l) (α₂ x₀) (α₂ x₁)] at h2
      rw [show p_α₁ = (mvToPolyX1 (polyK l)).map (Polynomial.aeval (⟨α₁ x₀, IntermediateField.subset_adjoin K _ ⟨0, rfl⟩⟩ : K0₁)).toRingHom from rfl,
        Polynomial.map_map, Polynomial.eval₂_map]
      rw [← h2]; congr 1; apply Polynomial.ringHom_ext
      · intro c; simp [hφ₀_K]
      · simp [hφ₀_x])
  -- Step 3: extend φ₁ to φ : S₁ ≃+* S₂ sending β₁ x₁ ↦ β₂ x₁ using irred_eval_of_transcendental over α₁.fieldRange!
  let E1 := K0₁⟮α₁ x₁⟯
  let E2 := K0₂⟮α₂ x₁⟯
  have hβ1_tr_E1 : Transcendental α₁.fieldRange (β₁ x₀) := fun ha => by
    have hE1_alg := htr_EK_alg α₁ K⟮α₁ x₀⟯ (IntermediateField.mem_adjoin_simple_self K (α₁ x₀))
    letI : Algebra K⟮α₁ x₀⟯ α₁.fieldRange :=
      (RingHom.codRestrict (algebraMap K⟮α₁ x₀⟯ L') α₁.fieldRange fun z => by
        obtain ⟨p, q, hq⟩ := (IntermediateField.mem_adjoin_simple_iff K z.val).mp z.property
        change z.val ∈ α₁.fieldRange; rw [hq]; have hpm (r : Polynomial K) : Polynomial.aeval (α₁ x₀) r ∈ α₁.fieldRange :=
          ⟨Polynomial.aeval x₀ r, by rw [Polynomial.aeval_algHom_apply]; rfl⟩
        exact div_mem (hpm p) (hpm q)).toAlgebra
    haveI : IsScalarTower K⟮α₁ x₀⟯ α₁.fieldRange L' := IsScalarTower.of_algebraMap_eq fun _ => rfl
    haveI : Algebra.IsIntegral K⟮α₁ x₀⟯ α₁.fieldRange := ⟨fun y =>
      (isIntegral_algebraMap_iff (A := α₁.fieldRange) (B := L') (R := K⟮α₁ x₀⟯)).mp
        (show IsIntegral K⟮α₁ x₀⟯ (algebraMap α₁.fieldRange L' y) from (hE1_alg y.val y.property).isIntegral)⟩
    exact hβ1_tr (isIntegral_trans (R := K⟮α₁ x₀⟯) (A := α₁.fieldRange) (β₁ x₀) ha.isIntegral).isAlgebraic
  have hE1_eq : (E1.restrictScalars K) = (IntermediateField.adjoin α₁.fieldRange ({β₁ x₀} : Set L')).restrictScalars K := by
    let Tβ := IntermediateField.adjoin α₁.fieldRange ({β₁ x₀} : Set L')
    apply le_antisymm
    · intro w hw
      exact IntermediateField.adjoin_induction _
        (fun u hu => by rw [Set.mem_singleton_iff.mp hu]; exact IntermediateField.algebraMap_mem Tβ (⟨α₁ x₁, ⟨x₁, rfl⟩⟩ : α₁.fieldRange))
        (fun c => by
          change c.val ∈ Tβ
          exact IntermediateField.adjoin_induction _
            (fun u ⟨i, hi⟩ => by
              rw [← hi]; fin_cases i
              · exact IntermediateField.algebraMap_mem Tβ (⟨α₁ x₀, ⟨x₀, rfl⟩⟩ : α₁.fieldRange)
              · exact IntermediateField.mem_adjoin_simple_self α₁.fieldRange (β₁ x₀))
            (fun k => IntermediateField.algebraMap_mem Tβ (⟨algebraMap K L' k, ⟨algebraMap K E_K k, α₁.commutes k⟩⟩ : α₁.fieldRange))
            (fun _ _ _ _ ha hb => Tβ.add_mem ha hb)
            (fun _ _ ha => Tβ.inv_mem ha)
            (fun _ _ _ _ ha hb => Tβ.mul_mem ha hb) c.property)
        (fun _ _ _ _ ha hb => Tβ.add_mem ha hb)
        (fun _ _ ha => Tβ.inv_mem ha)
        (fun _ _ _ _ ha hb => Tβ.mul_mem ha hb) hw
    · intro w hw
      exact IntermediateField.adjoin_induction _
        (fun u hu => by rw [Set.mem_singleton_iff.mp hu]; exact IntermediateField.algebraMap_mem E1 (⟨β₁ x₀, IntermediateField.subset_adjoin K _ ⟨1, rfl⟩⟩ : K0₁))
        (fun c => by
          obtain ⟨z, hz⟩ := c.property
          change c.val ∈ E1; rw [show c.val = α₁ z from hz.symm]
          have hzm : z ∈ IntermediateField.adjoin K ({x₀, x₁} : Set E_K) := by rw [hmK.adjoin_eq_top]; trivial
          exact IntermediateField.adjoin_induction _
            (fun u hu => by
              rcases hu with hu | hu
              · rw [hu]; exact IntermediateField.algebraMap_mem E1 (⟨α₁ x₀, IntermediateField.subset_adjoin K _ ⟨0, rfl⟩⟩ : K0₁)
              · rw [Set.mem_singleton_iff.mp hu]; exact IntermediateField.mem_adjoin_simple_self K0₁ (α₁ x₁))
            (fun k => by change α₁ (algebraMap K E_K k) ∈ E1; rw [α₁.commutes]; exact IntermediateField.algebraMap_mem (E1.restrictScalars K) k)
            (fun _ _ _ _ ha hb => by change α₁ (_ + _) ∈ E1; rw [map_add]; exact E1.add_mem ha hb)
            (fun _ _ ha => by change α₁ _⁻¹ ∈ E1; rw [map_inv₀]; exact E1.inv_mem ha)
            (fun _ _ _ _ ha hb => by change α₁ (_ * _) ∈ E1; rw [map_mul]; exact E1.mul_mem ha hb) hzm)
        (fun _ _ _ _ ha hb => E1.add_mem ha hb)
        (fun _ _ ha => E1.inv_mem ha)
        (fun _ _ _ _ ha hb => E1.mul_mem ha hb) hw
  let p_β₁ : Polynomial E1 :=
    (mvToPolyX1 (polyK l)).map (Polynomial.aeval (algebraMap K0₁ E1 ⟨β₁ x₀, IntermediateField.subset_adjoin K _ ⟨1, rfl⟩⟩)).toRingHom
  have hp_β₁_irr : Irreducible p_β₁ := by
    have hirr := irred_eval_of_transcendental (hpolyK_irred_over α₁.fieldRange)
      (by simpa [degreeOf_map_eq_of_injective (algebraMap K α₁.fieldRange).injective] using hpolyK_deg1)
      hβ1_tr_E1
    let eEq : (IntermediateField.adjoin α₁.fieldRange ({β₁ x₀} : Set L')) ≃+* E1 :=
      (IntermediateField.equivOfEq hE1_eq.symm).toRingEquiv
    have hmap_p : ((mvToPolyX1 (MvPolynomial.map (algebraMap K α₁.fieldRange) (polyK l))).map
        (Polynomial.aeval (⟨β₁ x₀, IntermediateField.mem_adjoin_simple_self α₁.fieldRange (β₁ x₀)⟩ :
          IntermediateField.adjoin α₁.fieldRange ({β₁ x₀} : Set L'))).toRingHom).map eEq.toRingHom = p_β₁ := by
      rw [Polynomial.map_map]
      have hmv : mvToPolyX1 (MvPolynomial.map (algebraMap K α₁.fieldRange) (polyK l)) =
          (mvToPolyX1 (polyK l)).map (Polynomial.mapRingHom (algebraMap K α₁.fieldRange)) := by
        dsimp only [mvToPolyX1]; rw [Polynomial.map_sum]
        have hsupp : (MvPolynomial.map (algebraMap K α₁.fieldRange) (polyK l)).support = (polyK l).support := by
          ext m; simp [MvPolynomial.mem_support_iff, coeff_map, map_eq_zero_iff _ (algebraMap K α₁.fieldRange).injective]
        rw [hsupp]; exact Finset.sum_congr rfl fun m _ => by simp [coeff_map]
      rw [hmv, Polynomial.map_map]; congr 1
      apply Polynomial.ringHom_ext
      · intro c; apply Subtype.ext
        simp only [RingHom.comp_apply, Polynomial.map_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, Polynomial.aeval_C, eEq, RingEquiv.toRingHom_eq_coe]
        simp only [Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.aeval_C]
        change algebraMap K L' c = algebraMap K L' c; rfl
      · apply Subtype.ext
        simp only [RingHom.comp_apply, Polynomial.map_X, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, Polynomial.aeval_X, eEq, RingEquiv.toRingHom_eq_coe]
        simp only [Polynomial.coe_mapRingHom, Polynomial.map_X, Polynomial.aeval_X]
        rfl
    rw [← hmap_p]; exact hirr.map (Polynomial.mapEquiv eEq)
  have hφ₁_K (c : K) : φ₁ (algebraMap K E1 c) = algebraMap K E2 c := by
    change φ₁ (algebraMap K0₁ E1 (algebraMap K K0₁ c)) = algebraMap K0₂ E2 (algebraMap K K0₂ c)
    rw [hφ₁_base, hφ₀_K]
  have hφ₁_β0 : φ₁ (algebraMap K0₁ E1 ⟨β₁ x₀, IntermediateField.subset_adjoin K _ ⟨1, rfl⟩⟩) =
      algebraMap K0₂ E2 ⟨β₂ x₀, IntermediateField.subset_adjoin K _ ⟨1, rfl⟩⟩ := by
    rw [hφ₁_base, hφ₀_y]
  obtain ⟨φ, hφ_base, hφ_y1⟩ := extend_equiv_simple φ₁ hp_β₁_irr
    (x₁ := β₁ x₁) (x₂ := β₂ x₁)
    (by
      have h2 : aeval ![β₁ x₀, β₁ x₁] (polyK l) = 0 := by
        have hc : β₁.comp (aeval ![x₀, x₁]) = aeval ![β₁ x₀, β₁ x₁] := by
          apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [aeval_X]
        exact (DFunLike.congr_fun hc (polyK l)).symm.trans (by rw [AlgHom.comp_apply, hmK.aeval_eq_zero, map_zero])
      rw [← eval_mvToPolyX1 (polyK l) (β₁ x₀) (β₁ x₁)] at h2
      rw [show p_β₁ = (mvToPolyX1 (polyK l)).map (Polynomial.aeval (algebraMap K0₁ E1 ⟨β₁ x₀, IntermediateField.subset_adjoin K _ ⟨1, rfl⟩⟩)).toRingHom from rfl,
        Polynomial.eval₂_map]
      rw [← h2]; congr 1; apply Polynomial.ringHom_ext
      · intro c; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C]; exact (IsScalarTower.algebraMap_apply K E1 L' c).symm
      · simp [Polynomial.aeval_algHom_apply])
    (by
      have h2 : aeval ![β₂ x₀, β₂ x₁] (polyK l) = 0 := by
        have hc : β₂.comp (aeval ![x₀, x₁]) = aeval ![β₂ x₀, β₂ x₁] := by
          apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [aeval_X]
        exact (DFunLike.congr_fun hc (polyK l)).symm.trans (by rw [AlgHom.comp_apply, hmK.aeval_eq_zero, map_zero])
      rw [← eval_mvToPolyX1 (polyK l) (β₂ x₀) (β₂ x₁)] at h2
      rw [show p_β₁ = (mvToPolyX1 (polyK l)).map (Polynomial.aeval (algebraMap K0₁ E1 ⟨β₁ x₀, IntermediateField.subset_adjoin K _ ⟨1, rfl⟩⟩)).toRingHom from rfl,
        Polynomial.map_map, Polynomial.eval₂_map]
      rw [← h2]; congr 1; apply Polynomial.ringHom_ext
      · intro c; simp [hφ₁_K, IsScalarTower.algebraMap_apply K E2 L']
      · simp [hφ₁_β0])
  -- Step 4: verify φ(α₁ z) = α₂ z and φ(β₁ z) = β₂ z for all z ∈ E_K, then extend across remF : Fin (2 * (n - 1)) → L'!
  let S₁ : IntermediateField K L' := (E1⟮β₁ x₁⟯).restrictScalars K
  let S₂ : IntermediateField K L' := (E2⟮β₂ x₁⟯).restrictScalars K
  have hα_in_S₁ (z : E_K) : α₁ z ∈ S₁ := by
    have hz : z ∈ IntermediateField.adjoin K ({x₀, x₁} : Set E_K) := by rw [hmK.adjoin_eq_top]; trivial
    refine IntermediateField.adjoin_induction _
      (fun w hw => by
        rcases hw with hw | hw
        · rw [hw]; exact IntermediateField.algebraMap_mem E1⟮β₁ x₁⟯ (algebraMap K0₁ E1 ⟨α₁ x₀, IntermediateField.subset_adjoin K _ ⟨0, rfl⟩⟩)
        · rw [Set.mem_singleton_iff.mp hw]; exact IntermediateField.algebraMap_mem E1⟮β₁ x₁⟯ ⟨α₁ x₁, IntermediateField.mem_adjoin_simple_self K0₁ (α₁ x₁)⟩)
      (fun c => by rw [α₁.commutes]; exact IntermediateField.algebraMap_mem S₁ c)
      (fun _ _ _ _ ha hb => by rw [map_add]; exact S₁.add_mem ha hb)
      (fun _ _ ha => by rw [map_inv₀]; exact S₁.inv_mem ha)
      (fun _ _ _ _ ha hb => by rw [map_mul]; exact S₁.mul_mem ha hb) hz
  have hα_in_S₂ (z : E_K) : α₂ z ∈ S₂ := by
    have hz : z ∈ IntermediateField.adjoin K ({x₀, x₁} : Set E_K) := by rw [hmK.adjoin_eq_top]; trivial
    refine IntermediateField.adjoin_induction _
      (fun w hw => by
        rcases hw with hw | hw
        · rw [hw]; exact IntermediateField.algebraMap_mem E2⟮β₂ x₁⟯ (algebraMap K0₂ E2 ⟨α₂ x₀, IntermediateField.subset_adjoin K _ ⟨0, rfl⟩⟩)
        · rw [Set.mem_singleton_iff.mp hw]; exact IntermediateField.algebraMap_mem E2⟮β₂ x₁⟯ ⟨α₂ x₁, IntermediateField.mem_adjoin_simple_self K0₂ (α₂ x₁)⟩)
      (fun c => by rw [α₂.commutes]; exact IntermediateField.algebraMap_mem S₂ c)
      (fun _ _ _ _ ha hb => by rw [map_add]; exact S₂.add_mem ha hb)
      (fun _ _ ha => by rw [map_inv₀]; exact S₂.inv_mem ha)
      (fun _ _ _ _ ha hb => by rw [map_mul]; exact S₂.mul_mem ha hb) hz
  have hβ_in_S₁ (z : E_K) : β₁ z ∈ S₁ := by
    have hz : z ∈ IntermediateField.adjoin K ({x₀, x₁} : Set E_K) := by rw [hmK.adjoin_eq_top]; trivial
    refine IntermediateField.adjoin_induction _
      (fun w hw => by
        rcases hw with hw | hw
        · rw [hw]; exact IntermediateField.algebraMap_mem E1⟮β₁ x₁⟯ (algebraMap K0₁ E1 ⟨β₁ x₀, IntermediateField.subset_adjoin K _ ⟨1, rfl⟩⟩)
        · rw [Set.mem_singleton_iff.mp hw]; exact IntermediateField.mem_adjoin_simple_self E1 (β₁ x₁))
      (fun c => by rw [β₁.commutes]; exact IntermediateField.algebraMap_mem S₁ c)
      (fun _ _ _ _ ha hb => by rw [map_add]; exact S₁.add_mem ha hb)
      (fun _ _ ha => by rw [map_inv₀]; exact S₁.inv_mem ha)
      (fun _ _ _ _ ha hb => by rw [map_mul]; exact S₁.mul_mem ha hb) hz
  have hβ_in_S₂ (z : E_K) : β₂ z ∈ S₂ := by
    have hz : z ∈ IntermediateField.adjoin K ({x₀, x₁} : Set E_K) := by rw [hmK.adjoin_eq_top]; trivial
    refine IntermediateField.adjoin_induction _
      (fun w hw => by
        rcases hw with hw | hw
        · rw [hw]; exact IntermediateField.algebraMap_mem E2⟮β₂ x₁⟯ (algebraMap K0₂ E2 ⟨β₂ x₀, IntermediateField.subset_adjoin K _ ⟨1, rfl⟩⟩)
        · rw [Set.mem_singleton_iff.mp hw]; exact IntermediateField.mem_adjoin_simple_self E2 (β₂ x₁))
      (fun c => by rw [β₂.commutes]; exact IntermediateField.algebraMap_mem S₂ c)
      (fun _ _ _ _ ha hb => by rw [map_add]; exact S₂.add_mem ha hb)
      (fun _ _ ha => by rw [map_inv₀]; exact S₂.inv_mem ha)
      (fun _ _ _ _ ha hb => by rw [map_mul]; exact S₂.mul_mem ha hb) hz
  have hφ_α (z : E_K) : (φ ⟨α₁ z, hα_in_S₁ z⟩).val = α₂ z := by
    have hz : z ∈ IntermediateField.adjoin K ({x₀, x₁} : Set E_K) := by rw [hmK.adjoin_eq_top]; trivial
    refine IntermediateField.adjoin_induction _
      (fun w hw => by
        rcases hw with hw | hw
        · rw [hw]
          have h1 : (⟨α₁ x₀, hα_in_S₁ x₀⟩ : E1⟮β₁ x₁⟯) = algebraMap E1 E1⟮β₁ x₁⟯ (algebraMap K0₁ E1 ⟨α₁ x₀, IntermediateField.subset_adjoin K _ ⟨0, rfl⟩⟩) := rfl
          rw [h1, hφ_base, hφ₁_base, hφ₀_x]; rfl
        · rw [Set.mem_singleton_iff.mp hw]
          have h1 : (⟨α₁ x₁, hα_in_S₁ x₁⟩ : E1⟮β₁ x₁⟯) = algebraMap E1 E1⟮β₁ x₁⟯ ⟨α₁ x₁, IntermediateField.mem_adjoin_simple_self K0₁ (α₁ x₁)⟩ := rfl
          rw [h1, hφ_base, hφ₁_x1]; rfl)
      (fun c => by
        have h1 : (⟨α₁ (algebraMap K E_K c), hα_in_S₁ _⟩ : E1⟮β₁ x₁⟯) = algebraMap E1 E1⟮β₁ x₁⟯ (algebraMap K E1 c) :=
          Subtype.ext (α₁.commutes c)
        rw [h1, hφ_base, hφ₁_K, α₂.commutes]; rfl)
      (fun a b _ _ ha hb => by
        have h1 : (⟨α₁ (a + b), hα_in_S₁ _⟩ : E1⟮β₁ x₁⟯) = ⟨α₁ a, hα_in_S₁ a⟩ + ⟨α₁ b, hα_in_S₁ b⟩ := Subtype.ext (map_add α₁ a b)
        rw [h1, map_add, map_add]; exact congrArg₂ Add.add ha hb)
      (fun a _ ha => by
        have h1 : (⟨α₁ a⁻¹, hα_in_S₁ _⟩ : E1⟮β₁ x₁⟯) = (⟨α₁ a, hα_in_S₁ a⟩)⁻¹ := Subtype.ext (map_inv₀ α₁ a)
        rw [h1, map_inv₀, map_inv₀]; exact congrArg Inv.inv ha)
      (fun a b _ _ ha hb => by
        have h1 : (⟨α₁ (a * b), hα_in_S₁ _⟩ : E1⟮β₁ x₁⟯) = ⟨α₁ a, hα_in_S₁ a⟩ * ⟨α₁ b, hα_in_S₁ b⟩ := Subtype.ext (map_mul α₁ a b)
        rw [h1, map_mul, map_mul]; exact congrArg₂ Mul.mul ha hb) hz
  have hφ_β (z : E_K) : (φ ⟨β₁ z, hβ_in_S₁ z⟩).val = β₂ z := by
    have hz : z ∈ IntermediateField.adjoin K ({x₀, x₁} : Set E_K) := by rw [hmK.adjoin_eq_top]; trivial
    refine IntermediateField.adjoin_induction _
      (fun w hw => by
        rcases hw with hw | hw
        · rw [hw]
          have h1 : (⟨β₁ x₀, hβ_in_S₁ x₀⟩ : E1⟮β₁ x₁⟯) = algebraMap E1 E1⟮β₁ x₁⟯ (algebraMap K0₁ E1 ⟨β₁ x₀, IntermediateField.subset_adjoin K _ ⟨1, rfl⟩⟩) := rfl
          rw [h1, hφ_base, hφ₁_β0]; rfl
        · rw [Set.mem_singleton_iff.mp hw]
          rw [show (⟨β₁ x₁, hβ_in_S₁ x₁⟩ : E1⟮β₁ x₁⟯) = ⟨β₁ x₁, IntermediateField.mem_adjoin_simple_self E1 (β₁ x₁)⟩ from rfl, hφ_y1])
      (fun c => by
        have h1 : (⟨β₁ (algebraMap K E_K c), hβ_in_S₁ _⟩ : E1⟮β₁ x₁⟯) = algebraMap E1 E1⟮β₁ x₁⟯ (algebraMap K E1 c) :=
          Subtype.ext (β₁.commutes c)
        rw [h1, hφ_base, hφ₁_K, β₂.commutes]; rfl)
      (fun a b _ _ ha hb => by
        have h1 : (⟨β₁ (a + b), hβ_in_S₁ _⟩ : E1⟮β₁ x₁⟯) = ⟨β₁ a, hβ_in_S₁ a⟩ + ⟨β₁ b, hβ_in_S₁ b⟩ := Subtype.ext (map_add β₁ a b)
        rw [h1, map_add, map_add]; exact congrArg₂ Add.add ha hb)
      (fun a _ ha => by
        have h1 : (⟨β₁ a⁻¹, hβ_in_S₁ _⟩ : E1⟮β₁ x₁⟯) = (⟨β₁ a, hβ_in_S₁ a⟩)⁻¹ := Subtype.ext (map_inv₀ β₁ a)
        rw [h1, map_inv₀, map_inv₀]; exact congrArg Inv.inv ha)
      (fun a b _ _ ha hb => by
        have h1 : (⟨β₁ (a * b), hβ_in_S₁ _⟩ : E1⟮β₁ x₁⟯) = ⟨β₁ a, hβ_in_S₁ a⟩ * ⟨β₁ b, hβ_in_S₁ b⟩ := Subtype.ext (map_mul β₁ a b)
        rw [h1, map_mul, map_mul]; exact congrArg₂ Mul.mul ha hb) hz
  have hφ_K (c : K) : φ (algebraMap K S₁ c) = algebraMap K S₂ c := by
    change φ (algebraMap E1 E1⟮β₁ x₁⟯ (algebraMap K E1 c)) = algebraMap E2 E2⟮β₂ x₁⟯ (algebraMap K E2 c)
    rw [hφ_base, hφ₁_K]
  let i₁ : Fin n := ⟨1, by omega⟩
  let e_erase : Fin (n - 1) ≃ {i : Fin n // i ≠ i₁} :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl])).symm
  let e_idx : Fin (2 * (n - 1)) ≃ Fin (n - 1) ⊕ Fin (n - 1) :=
    (finSumFinEquiv.trans (finCongr (by omega))).symm
  let remF : Fin (2 * (n - 1)) → L' :=
    Sum.elim (fun r => a (e_erase r).val) (fun r => b (e_erase r).val) ∘ e_idx
  have hS_trdeg_le2 (α β : E_K →ₐ[K] L') (S : IntermediateField K L')
      (hS_le : S ≤ IntermediateField.adjoin K ({α x₀, α x₁, β x₀, β x₁} : Set L')) :
      Algebra.trdeg K S ≤ 2 := by
    let T0 := IntermediateField.adjoin K ({α x₀, β x₀} : Set L')
    let T1 := IntermediateField.adjoin T0 ({α x₁, β x₁} : Set L')
    haveI : Algebra.IsAlgebraic T0 T1 := by
      have ha1 := htr_EK_alg α T0 (IntermediateField.subset_adjoin K _ (by simp)) (α x₁) ⟨x₁, rfl⟩
      have hb1 := htr_EK_alg β T0 (IntermediateField.subset_adjoin K _ (by simp)) (β x₁) ⟨x₁, rfl⟩
      have hfd1 : FiniteDimensional T0 (IntermediateField.adjoin T0 ({α x₁} : Set L')) :=
        IntermediateField.adjoin.finiteDimensional ha1.isIntegral
      have hfd2 : FiniteDimensional T0 (IntermediateField.adjoin T0 ({β x₁} : Set L')) :=
        IntermediateField.adjoin.finiteDimensional hb1.isIntegral
      refine ⟨fun ⟨y, hy⟩ => ?_⟩
      have hy_alg : IsAlgebraic T0 y := by
        refine IntermediateField.adjoin_induction _
          (fun w hw => by rcases hw with rfl | rfl; exact ha1; exact hb1)
          (fun c => isAlgebraic_algebraMap c)
          (fun _ _ _ _ h1 h2 => h1.add h2)
          (fun _ _ h1 => h1.inv)
          (fun _ _ _ _ h1 h2 => h1.mul h2) hy
      exact ((isIntegral_algebraMap_iff (A := T1) (B := L') (R := T0)).mp (show IsIntegral T0 (algebraMap T1 L' ⟨y, hy⟩) from hy_alg.isIntegral)).isAlgebraic
    have hS_in_T1 : S ≤ T1.restrictScalars K := hS_le.trans (IntermediateField.adjoin_le_iff.mpr fun w hw => by
      rcases hw with rfl | rfl | rfl | rfl
      · exact IntermediateField.algebraMap_mem T1 ⟨α x₀, IntermediateField.subset_adjoin K _ (by simp)⟩
      · exact IntermediateField.subset_adjoin T0 _ (by simp)
      · exact IntermediateField.algebraMap_mem T1 ⟨β x₀, IntermediateField.subset_adjoin K _ (by simp)⟩
      · exact IntermediateField.subset_adjoin T0 _ (by simp))
    have hadd := trdeg_add_eq (R := K) (S := T0) (A := T1)
    rw [trdeg_eq_zero (R := T0) (A := T1), add_zero] at hadd
    calc Algebra.trdeg K S ≤ Algebra.trdeg K (T1.restrictScalars K) :=
          trdeg_le_of_injective (IntermediateField.inclusion hS_in_T1) (IntermediateField.inclusion_injective _)
      _ = Algebra.trdeg K T0 := hadd.symm
      _ ≤ Cardinal.mk ({α x₀, β x₀} : Set L') := trdeg_adjoin_le_mk _
      _ ≤ 2 := by
          have hsub : ({α x₀, β x₀} : Set L') ⊆ (({α x₀, β x₀} : Finset L') : Set L') := by simp
          calc Cardinal.mk ({α x₀, β x₀} : Set L')
              ≤ Cardinal.mk (({α x₀, β x₀} : Finset L') : Set L') := Cardinal.mk_le_mk_of_subset hsub
            _ = (({α x₀, β x₀} : Finset L').card : Cardinal) := Cardinal.mk_coe_finset
            _ ≤ 2 := by exact_mod_cast (Finset.card_insert_le _ _).trans (by simp)
  have hsolve_i1 (α β : E_K →ₐ[K] L') (S : IntermediateField K L')
      (hα_S : ∀ z, α z ∈ S) (hβ_S : ∀ z, β z ∈ S)
      (huv : ∀ i : Fin n, α (g i) = P₁.value (jL (g i)) ∧ β (g i) = Q₁.value (jL (g i)) ∨
        α (g i) = P₂.value (jL (g i)) ∧ β (g i) = Q₂.value (jL (g i)))
      (h12_eq : ∀ i, α (g i) = P₁.value (jL (g i)) → (P₁.value (∑ j, algebraMap L' E_L (a j) * jL (g j)) = Q₁.value (∑ j, algebraMap L' E_L (a j) * jL (g j)) ∧ P₁.value (∑ j, algebraMap L' E_L (b j) * jL (g j)) = Q₁.value (∑ j, algebraMap L' E_L (b j) * jL (g j))))
      (hne_i1 : α (g i₁) ≠ β (g i₁))
      (hrel_a : ∑ i : Fin n, a i * (α (g i) - β (g i)) = 0)
      (hrel_b : ∑ i : Fin n, b i * (α (g i) - β (g i)) = 0) :
      let M := IntermediateField.adjoin S (Set.range remF)
      a i₁ = -(∑ i ∈ Finset.univ.erase i₁, a i * (α (g i) - β (g i))) / (α (g i₁) - β (g i₁)) ∧
      b i₁ = -(∑ i ∈ Finset.univ.erase i₁, b i * (α (g i) - β (g i))) / (α (g i₁) - β (g i₁)) ∧
      (∀ i : Fin n, a i ∈ M ∧ b i ∈ M) := by
    have hd : α (g i₁) - β (g i₁) ≠ 0 := sub_ne_zero.mpr hne_i1
    have hsp_a := Finset.add_sum_erase Finset.univ (fun i => a i * (α (g i) - β (g i))) (Finset.mem_univ i₁)
    rw [hrel_a] at hsp_a
    have ha_eq : a i₁ = -(∑ i ∈ Finset.univ.erase i₁, a i * (α (g i) - β (g i))) / (α (g i₁) - β (g i₁)) := by
      field_simp [hd]; linear_combination hsp_a
    have hsp_b := Finset.add_sum_erase Finset.univ (fun i => b i * (α (g i) - β (g i))) (Finset.mem_univ i₁)
    rw [hrel_b] at hsp_b
    have hb_eq : b i₁ = -(∑ i ∈ Finset.univ.erase i₁, b i * (α (g i) - β (g i))) / (α (g i₁) - β (g i₁)) := by
      field_simp [hd]; linear_combination hsp_b
    let M := IntermediateField.adjoin S (Set.range remF)
    have hmem_ne (i : Fin n) (hi : i ≠ i₁) : a i ∈ M ∧ b i ∈ M := by
      let r := e_erase.symm ⟨i, hi⟩
      exact ⟨IntermediateField.subset_adjoin S _ ⟨e_idx.symm (Sum.inl r), by simp [remF, r]⟩,
             IntermediateField.subset_adjoin S _ ⟨e_idx.symm (Sum.inr r), by simp [remF, r]⟩⟩
    refine ⟨ha_eq, hb_eq, fun i => ?_⟩
    by_cases hi : i = i₁
    · rw [hi]; constructor
      · rw [ha_eq]; exact div_mem (neg_mem (sum_mem fun j hj => mul_mem (hmem_ne j (Finset.mem_erase.mp hj).1).1
          (sub_mem (IntermediateField.algebraMap_mem M (⟨α (g j), hα_S (g j)⟩ : S)) (IntermediateField.algebraMap_mem M (⟨β (g j), hβ_S (g j)⟩ : S)))))
          (sub_mem (IntermediateField.algebraMap_mem M (⟨α (g i₁), hα_S (g i₁)⟩ : S)) (IntermediateField.algebraMap_mem M (⟨β (g i₁), hβ_S (g i₁)⟩ : S)))
      · rw [hb_eq]; exact div_mem (neg_mem (sum_mem fun j hj => mul_mem (hmem_ne j (Finset.mem_erase.mp hj).1).2
          (sub_mem (IntermediateField.algebraMap_mem M (⟨α (g j), hα_S (g j)⟩ : S)) (IntermediateField.algebraMap_mem M (⟨β (g j), hβ_S (g j)⟩ : S)))))
          (sub_mem (IntermediateField.algebraMap_mem M (⟨α (g i₁), hα_S (g i₁)⟩ : S)) (IntermediateField.algebraMap_mem M (⟨β (g i₁), hβ_S (g i₁)⟩ : S)))
    · exact hmem_ne i hi
  have hrel_of (P Q : Place L' E_L) (hPg : ∀ i, P.1 (jL (g i)) ≤ 1) (hQg : ∀ i, Q.1 (jL (g i)) ≤ 1)
      (heq : P.value (∑ i, algebraMap L' E_L (a i) * jL (g i)) = Q.value (∑ i, algebraMap L' E_L (a i) * jL (g i)) ∧
             P.value (∑ i, algebraMap L' E_L (b i) * jL (g i)) = Q.value (∑ i, algebraMap L' E_L (b i) * jL (g i)))
      (α β : E_K →ₐ[K] L') (huv : ∀ i, α (g i) = P.value (jL (g i)) ∧ β (g i) = Q.value (jL (g i))) :
      (∑ i : Fin n, a i * (α (g i) - β (g i)) = 0) ∧ (∑ i : Fin n, b i * (α (g i) - β (g i)) = 0) := by
    have hsum_w (w : Fin n → L') (hw : P.value (∑ i, algebraMap L' E_L (w i) * jL (g i)) =
        Q.value (∑ i, algebraMap L' E_L (w i) * jL (g i))) : ∑ i : Fin n, w i * (α (g i) - β (g i)) = 0 := by
      rw [map_sum P.value, map_sum Q.value] at hw
      have h1 : ∑ i : Fin n, w i * P.value (jL (g i)) = ∑ i : Fin n, w i * Q.value (jL (g i)) := by
        simpa [pval_mul, P.algebraMap_mem_ring, Q.algebraMap_mem_ring, hPg, hQg,
          P.value_algebraMap, Q.value_algebraMap] using hw
      simpa [(huv _).1, (huv _).2, mul_sub, Finset.sum_sub_distrib] using sub_eq_zero.mpr h1
    exact ⟨hsum_w a heq.1, hsum_w b heq.2⟩
  have ⟨hrel1a, hrel1b⟩ := hrel_of P₁ Q₁ hP1_g hQ1_g h1_eq α₁ β₁ h1_uv
  have ⟨hrel2a, hrel2b⟩ := hrel_of P₂ Q₂ hP2_g hQ2_g h2_eq α₂ β₂ h2_uv
  obtain ⟨ha1_eq, hb1_eq, hmem1⟩ := hsolve_i1 α₁ β₁ S₁ hα_in_S₁ hβ_in_S₁ (fun i => Or.inl (h1_uv i)) (fun _ _ => h1_eq) h1_g1_ne hrel1a hrel1b
  obtain ⟨ha2_eq, hb2_eq, hmem2⟩ := hsolve_i1 α₂ β₂ S₂ hα_in_S₂ hβ_in_S₂ (fun i => Or.inr (h2_uv i)) (fun _ _ => h1_eq) h2_g1_ne hrel2a hrel2b
  have hind_rem_of (S : IntermediateField K L') (hS_le2 : Algebra.trdeg K S ≤ 2)
      (hmem : ∀ i : Fin n, a i ∈ IntermediateField.adjoin S (Set.range remF) ∧ b i ∈ IntermediateField.adjoin S (Set.range remF)) :
      AlgebraicIndependent S remF := by
    apply algIndep_of_trdeg_ge
    let M := IntermediateField.adjoin S (Set.range remF)
    have hmem_all : ∀ s : Fin n ⊕ Fin n, Sum.elim a b s ∈ M.restrictScalars K := by
      rintro (i | i); exact (hmem i).1; exact (hmem i).2
    have hBig_ge : ((2 * n : ℕ) : Cardinal) ≤ Algebra.trdeg K (M.restrictScalars K) := by
      have hind : AlgebraicIndependent K (fun s : Fin n ⊕ Fin n => (⟨Sum.elim a b s, hmem_all s⟩ : M.restrictScalars K)) := by
        rw [algebraicIndependent_iff]; intro p hp
        exact algebraicIndependent_iff.mp hab_ind p (by
          have hc : (M.restrictScalars K).val.comp (aeval (fun s => (⟨Sum.elim a b s, hmem_all s⟩ : M.restrictScalars K))) = aeval (Sum.elim a b) := by
            apply MvPolynomial.algHom_ext; intro s; simp [aeval_X]
          exact (DFunLike.congr_fun hc p).symm.trans (by rw [AlgHom.comp_apply, hp, map_zero]))
      have hcard := hind.cardinalMk_le_trdeg
      simpa [Cardinal.mk_sum, Cardinal.mk_fin, two_mul] using hcard
    have hadd := trdeg_add_eq (R := K) (S := S) (A := M)
    by_contra hlt; push Not at hlt
    have hle_m : Algebra.trdeg S M ≤ ((2 * (n - 1) - 1 : ℕ) : Cardinal) := by
      have hlt' : Algebra.trdeg S M < ((2 * (n - 1) - 1 : ℕ) : Cardinal) + 1 := by
        have heq : ((2 * (n - 1) - 1 : ℕ) : Cardinal) + 1 = ((2 * (n - 1) : ℕ) : Cardinal) := by norm_cast; omega
        rw [heq]; exact hlt
      exact Cardinal.lt_natCast_add_one_iff.mp hlt'
    have htot : Algebra.trdeg K (M.restrictScalars K) ≤ ((2 * n - 1 : ℕ) : Cardinal) := by
      calc Algebra.trdeg K (M.restrictScalars K) = Algebra.trdeg K S + Algebra.trdeg S M := hadd.symm
        _ ≤ 2 + ((2 * (n - 1) - 1 : ℕ) : Cardinal) := add_le_add hS_le2 hle_m
        _ = ((2 * n - 1 : ℕ) : Cardinal) := by norm_cast; omega
    have := Nat.cast_le.mp (hBig_ge.trans htot); omega
  have hS1_le2 : Algebra.trdeg K S₁ ≤ 2 := hS_trdeg_le2 α₁ β₁ S₁ (by
    let B1 := IntermediateField.adjoin K ({α₁ x₀, α₁ x₁, β₁ x₀, β₁ x₁} : Set L')
    intro w hw
    exact IntermediateField.adjoin_induction _
      (fun u hu => by rw [Set.mem_singleton_iff.mp hu]; exact IntermediateField.subset_adjoin K _ (by simp))
      (fun c => by
        change c.val ∈ B1
        exact IntermediateField.adjoin_induction _
          (fun u hu => by rw [Set.mem_singleton_iff.mp hu]; exact IntermediateField.subset_adjoin K _ (by simp))
          (fun d => by
            change d.val ∈ B1
            exact IntermediateField.adjoin_induction _
              (fun u ⟨i, hi⟩ => by rw [← hi]; fin_cases i <;> exact IntermediateField.subset_adjoin K _ (by simp))
              (fun k => IntermediateField.algebraMap_mem B1 k)
              (fun _ _ _ _ ha hb => B1.add_mem ha hb)
              (fun _ _ ha => B1.inv_mem ha)
              (fun _ _ _ _ ha hb => B1.mul_mem ha hb) d.property)
          (fun _ _ _ _ ha hb => B1.add_mem ha hb)
          (fun _ _ ha => B1.inv_mem ha)
          (fun _ _ _ _ ha hb => B1.mul_mem ha hb) c.property)
      (fun _ _ _ _ ha hb => B1.add_mem ha hb)
      (fun _ _ ha => B1.inv_mem ha)
      (fun _ _ _ _ ha hb => B1.mul_mem ha hb) hw)
  have hS2_le2 : Algebra.trdeg K S₂ ≤ 2 := hS_trdeg_le2 α₂ β₂ S₂ (by
    let B2 := IntermediateField.adjoin K ({α₂ x₀, α₂ x₁, β₂ x₀, β₂ x₁} : Set L')
    intro w hw
    exact IntermediateField.adjoin_induction _
      (fun u hu => by rw [Set.mem_singleton_iff.mp hu]; exact IntermediateField.subset_adjoin K _ (by simp))
      (fun c => by
        change c.val ∈ B2
        exact IntermediateField.adjoin_induction _
          (fun u hu => by rw [Set.mem_singleton_iff.mp hu]; exact IntermediateField.subset_adjoin K _ (by simp))
          (fun d => by
            change d.val ∈ B2
            exact IntermediateField.adjoin_induction _
              (fun u ⟨i, hi⟩ => by rw [← hi]; fin_cases i <;> exact IntermediateField.subset_adjoin K _ (by simp))
              (fun k => IntermediateField.algebraMap_mem B2 k)
              (fun _ _ _ _ ha hb => B2.add_mem ha hb)
              (fun _ _ ha => B2.inv_mem ha)
              (fun _ _ _ _ ha hb => B2.mul_mem ha hb) d.property)
          (fun _ _ _ _ ha hb => B2.add_mem ha hb)
          (fun _ _ ha => B2.inv_mem ha)
          (fun _ _ _ _ ha hb => B2.mul_mem ha hb) c.property)
      (fun _ _ _ _ ha hb => B2.add_mem ha hb)
      (fun _ _ ha => B2.inv_mem ha)
      (fun _ _ _ _ ha hb => B2.mul_mem ha hb) hw)
  have hrem_ind₁ : AlgebraicIndependent S₁ remF := hind_rem_of S₁ hS1_le2 hmem1
  have hrem_ind₂ : AlgebraicIndependent S₂ remF := hind_rem_of S₂ hS2_le2 hmem2
  obtain ⟨φ', hφ'_S, hφ'_rem⟩ := extend_equiv_algIndep φ remF hrem_ind₁ hrem_ind₂
  let M₁ := IntermediateField.adjoin S₁ (Set.range remF)
  let M₂ := IntermediateField.adjoin S₂ (Set.range remF)
  have hφ'_S' (c : S₁) : (φ' (algebraMap S₁ M₁ c)).val = (φ c).val := congrArg Subtype.val (hφ'_S c)
  have hφ'_ab : ∀ i : Fin n, (φ' ⟨a i, (hmem1 i).1⟩).val = a i ∧ (φ' ⟨b i, (hmem1 i).2⟩).val = b i := fun i => by
    have hne_case (j : Fin n) (hj : j ≠ i₁) : (φ' ⟨a j, (hmem1 j).1⟩).val = a j ∧ (φ' ⟨b j, (hmem1 j).2⟩).val = b j := by
      let r := e_erase.symm ⟨j, hj⟩
      exact ⟨congrArg Subtype.val (hφ'_rem (e_idx.symm (Sum.inl r))) |> fun h => by simpa [remF, r] using h,
             congrArg Subtype.val (hφ'_rem (e_idx.symm (Sum.inr r))) |> fun h => by simpa [remF, r] using h⟩
    by_cases hi : i = i₁
    · rw [hi]
      have hα_val (j : Fin n) : (φ' (algebraMap S₁ M₁ ⟨α₁ (g j), hα_in_S₁ (g j)⟩)).val = α₂ (g j) :=
        (hφ'_S' _).trans (hφ_α (g j))
      have hβ_val (j : Fin n) : (φ' (algebraMap S₁ M₁ ⟨β₁ (g j), hβ_in_S₁ (g j)⟩)).val = β₂ (g j) :=
        (hφ'_S' _).trans (hφ_β (g j))
      constructor
      · exact (apply_div_neg_sum_sub_equiv M₁.toSubfield M₂.toSubfield φ' (Finset.univ.erase i₁)
          (fun j => ⟨a j, (hmem1 j).1⟩)
          (fun j => algebraMap S₁ M₁ ⟨α₁ (g j), hα_in_S₁ (g j)⟩)
          (fun j => algebraMap S₁ M₁ ⟨β₁ (g j), hβ_in_S₁ (g j)⟩)
          (algebraMap S₁ M₁ ⟨α₁ (g i₁), hα_in_S₁ (g i₁)⟩)
          (algebraMap S₁ M₁ ⟨β₁ (g i₁), hβ_in_S₁ (g i₁)⟩)
          ⟨a i₁, (hmem1 i₁).1⟩
          a (fun j => α₂ (g j)) (fun j => β₂ (g j)) (α₂ (g i₁)) (β₂ (g i₁))
          (fun j hj => (hne_case j (Finset.mem_erase.mp hj).1).1)
          (fun j _ => hα_val j) (fun j _ => hβ_val j)
          (hα_val i₁) (hβ_val i₁) ha1_eq).trans ha2_eq.symm
      · exact (apply_div_neg_sum_sub_equiv M₁.toSubfield M₂.toSubfield φ' (Finset.univ.erase i₁)
          (fun j => ⟨b j, (hmem1 j).2⟩)
          (fun j => algebraMap S₁ M₁ ⟨α₁ (g j), hα_in_S₁ (g j)⟩)
          (fun j => algebraMap S₁ M₁ ⟨β₁ (g j), hβ_in_S₁ (g j)⟩)
          (algebraMap S₁ M₁ ⟨α₁ (g i₁), hα_in_S₁ (g i₁)⟩)
          (algebraMap S₁ M₁ ⟨β₁ (g i₁), hβ_in_S₁ (g i₁)⟩)
          ⟨b i₁, (hmem1 i₁).2⟩
          b (fun j => α₂ (g j)) (fun j => β₂ (g j)) (α₂ (g i₁)) (β₂ (g i₁))
          (fun j hj => (hne_case j (Finset.mem_erase.mp hj).1).2)
          (fun j _ => hα_val j) (fun j _ => hβ_val j)
          (hα_val i₁) (hβ_val i₁) hb1_eq).trans hb2_eq.symm
    · exact hne_case i hi
  have hF_le₁ : ∀ c : F_K, algebraMap F_K L' c ∈ M₁.toSubfield := hFK_sub (M₁.restrictScalars K) hmem1
  have hF_le₂ : ∀ c : F_K, algebraMap F_K L' c ∈ M₂.toSubfield := hFK_sub (M₂.restrictScalars K) hmem2
  obtain ⟨τ, hτ_on_M₁⟩ := lift_equiv_subfield M₁.toSubfield M₂.toSubfield hF_le₁ hF_le₂ φ'
  have hτ_K (c : K) : τ (algebraMap K L' c) = algebraMap K L' c := by
    have hmemK : algebraMap K L' c ∈ M₁.toSubfield := (algebraMap S₁ M₁ (algebraMap K S₁ c)).property
    have := hτ_on_M₁ ⟨algebraMap K L' c, hmemK⟩
    change τ (algebraMap K L' c) = (φ' (algebraMap S₁ M₁ (algebraMap K S₁ c))).val at this
    rw [this, hφ'_S', hφ_K]; rfl
  have hτ_ab (i : Fin n) : τ (a i) = a i ∧ τ (b i) = b i :=
    ⟨(hτ_on_M₁ ⟨a i, (hmem1 i).1⟩).trans (hφ'_ab i).1,
     (hτ_on_M₁ ⟨b i, (hmem1 i).2⟩).trans (hφ'_ab i).2⟩
  refine ⟨τ, hFK_eq τ hτ_K hτ_ab, ?_, ?_⟩
  · rw [map_sum P₁.value, map_sum P₂.value, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pval_mul P₁ (P₁.algebraMap_mem_ring _) (hP1_g i), P₁.value_algebraMap,
      pval_mul P₂ (P₂.algebraMap_mem_ring _) (hP2_g i), P₂.value_algebraMap,
      map_mul, (hτ_ab i).1, ← (h1_uv i).1, ← (h2_uv i).1]
    congr 1
    have hmem_a : α₁ (g i) ∈ M₁.toSubfield := (algebraMap S₁ M₁ ⟨α₁ (g i), hα_in_S₁ (g i)⟩).property
    have h1 := hτ_on_M₁ ⟨α₁ (g i), hmem_a⟩
    change τ (α₁ (g i)) = (φ' (algebraMap S₁ M₁ ⟨α₁ (g i), hα_in_S₁ (g i)⟩)).val at h1
    rw [h1, hφ'_S']; exact hφ_α (g i)
  · rw [h1_eq.2, h2_eq.2, map_sum Q₁.value, map_sum Q₂.value, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pval_mul Q₁ (Q₁.algebraMap_mem_ring _) (hQ1_g i), Q₁.value_algebraMap,
      pval_mul Q₂ (Q₂.algebraMap_mem_ring _) (hQ2_g i), Q₂.value_algebraMap,
      map_mul, (hτ_ab i).2, ← (h1_uv i).2, ← (h2_uv i).2]
    congr 1
    have hmem_b : β₁ (g i) ∈ M₁.toSubfield := (algebraMap S₁ M₁ ⟨β₁ (g i), hβ_in_S₁ (g i)⟩).property
    have h1 := hτ_on_M₁ ⟨β₁ (g i), hmem_b⟩
    change τ (β₁ (g i)) = (φ' (algebraMap S₁ M₁ ⟨β₁ (g i), hβ_in_S₁ (g i)⟩)).val at h1
    rw [h1, hφ'_S']; exact hφ_β (g i)

end Conjectures.CenterManuscripts.NodeAlg
