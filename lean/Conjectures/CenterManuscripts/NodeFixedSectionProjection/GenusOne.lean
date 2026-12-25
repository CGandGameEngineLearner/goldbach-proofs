import Mathlib
import Conjectures.CenterManuscripts.NodeFixedSectionProjection.CurveSetup

noncomputable section

namespace Conjectures.CenterManuscripts.NodeAlg

open MvPolynomial IntermediateField Module Curve WithZero

/-- A function field over an algebraically closed field of genus 0 is isomorphic to RatFunc. -/
lemma algEquiv_ratFunc_of_genus_zero {L F : Type} [Field L] [IsAlgClosed L] [CharZero L]
    [Field F] [Algebra L F] [IsFunctionField L F] (hg : genus L F = 0) :
    ∃ t : F, Transcendental L t ∧ L⟮t⟯ = ⊤ := by
  obtain ⟨P⟩ : Nonempty (Place L F) := inferInstance
  have hP1 : P.deg = 1 := P.deg_eq_one
  let D : Divisor L F := Finsupp.single P 1
  have hdeg : D.deg = 1 := by simp [D, hP1]
  have hell : D.ell = 2 := by
    have h := Divisor.ell_eq_deg_add_one_sub_genus_of_le_deg (D := D) (by omega)
    omega
  have hlt : (0 : Divisor L F).ell < D.ell := by rw [Divisor.ell_zero, hell]; omega
  obtain ⟨t, htD, ht0⟩ : ∃ t ∈ D.sections, t ∉ (0 : Divisor L F).sections := by
    by_contra! hsub
    have hle : D.ell ≤ (0 : Divisor L F).ell := Submodule.finrank_mono fun f hf => hsub f hf
    omega
  have ht_ne : t ≠ 0 := fun h0 => ht0 (h0 ▸ (0 : Divisor L F).sections.zero_mem)
  have ht_pole : poles L t = D := by
    have hneg : P.ord t < 0 := by
      by_contra hge
      apply ht0
      intro Q
      by_cases hQP : Q = P
      · subst hQP
        have := (Q.valuation_le_one_iff).mpr (not_lt.mp hge)
        simpa using this
      · have h := htD Q
        simp [D, hQP] at h
        exact h
    have hge : -1 ≤ P.ord t := by
      have h := htD P
      simp [D] at h
      rw [← WithZero.exp_log ((map_ne_zero P.1).mpr ht_ne), exp_le_exp] at h
      have hlo : P.ord t = -(P.1 t).log := rfl
      omega
    ext Q
    by_cases hQP : Q = P
    · subst hQP
      simp [poles_apply, D]
      omega
    · have h := htD Q
      simp [D, hQP] at h
      have h0 : 0 ≤ Q.ord t := Q.valuation_le_one_iff.mp h
      simp [poles_apply, D, hQP, h0]
  have hfin1 : Module.finrank L⟮t⟯ F = 1 := by
    have h1 : (Module.finrank L⟮t⟯ F : ℤ) = 1 := by
      rw [← Curve.deg_poles_eq_finrank, ht_pole, hdeg]
    exact_mod_cast h1
  have htr : Transcendental L t := by
    intro ha
    have h0 : P.ord t = 0 := P.ord_eq_zero_of_isAlgebraic ha
    have : (poles L t) P = 0 := by simp [poles_apply, h0]
    rw [ht_pole] at this
    simp [D] at this
  have : FiniteDimensional L⟮t⟯ F := Module.finite_of_finrank_pos (by omega)
  have htop : L⟮t⟯ = ⊤ := by
    apply top_unique; intro z _
    have hdep : ¬ LinearIndependent L⟮t⟯ (![(1 : F), z]) := by
      intro hli
      have := hli.fintype_card_le_finrank
      simp [hfin1] at this
    rw [Fintype.not_linearIndependent_iff] at hdep
    obtain ⟨c, hsum, hc_ne⟩ := hdep
    rw [Fin.sum_univ_two] at hsum
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def, mul_one] at hsum
    by_cases hc1 : c 1 = 0
    · obtain ⟨i, hi⟩ := hc_ne
      fin_cases i
      · simp [hc1] at hsum; exact (hi hsum).elim
      · exact (hi hc1).elim
    · have hz : z = (-(c 0 / c 1) : L⟮t⟯) := by
        have h1 : (c 1 : F) * z = -(c 0 : F) := eq_neg_of_add_eq_zero_right hsum
        have hc1' : (c 1 : F) ≠ 0 := by exact_mod_cast hc1
        push_cast
        have h1' : (c 1 : F) * z = -(c 0 : F) := h1
        have : z = -((c 0 : F) / (c 1 : F)) := by field_simp [hc1']; linear_combination h1'
        simpa using this
      rw [hz]; exact (-(c 0 / c 1) : L⟮t⟯).property
  exact ⟨t, htr, htop⟩

/-- A plane model of genus 0 admits a nonconstant parametrization over RatFunc L. -/
lemma genus_zero_imp_par {l : Input} {F : Type} [Field F] [Algebra K F] [IsFunctionField K F]
    {x₀ x₁ : F} (hm : IsPlaneModel (polyK l) x₀ x₁) (hg : genus K F = 0) : par l := by
  obtain ⟨t, ht, htop⟩ := algEquiv_ratFunc_of_genus_zero hg
  let f : RatFunc K →ₐ[K] F := IsFractionRing.liftAlgHom
    (g := (Polynomial.aeval t : Polynomial K →ₐ[K] F))
    (transcendental_iff_injective.mp ht)
  have hsurj : Function.Surjective f := by
    rw [← AlgHom.fieldRange_eq_top, ← htop]
    apply le_antisymm
    · rintro _ ⟨r, rfl⟩
      induction r using RatFunc.induction_on with
      | f p q =>
        have hpoly : ∀ s : Polynomial K,
            f (algebraMap (Polynomial K) (RatFunc K) s) ∈ K⟮t⟯ := fun s => by
          have hf_s : f (algebraMap (Polynomial K) (RatFunc K) s) = Polynomial.aeval t s :=
            IsFractionRing.lift_algebraMap (transcendental_iff_injective.mp ht) s
          rw [hf_s]
          clear hf_s
          induction s using Polynomial.induction_on' with
          | add a b ha hb => simp only [map_add]; exact K⟮t⟯.add_mem ha hb
          | monomial k c =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
              Polynomial.aeval_C, Polynomial.aeval_X]
            exact K⟮t⟯.mul_mem (IntermediateField.algebraMap_mem _ _)
              (pow_mem (subset_adjoin K _ rfl) k)
        change f (algebraMap (Polynomial K) (RatFunc K) p /
          algebraMap (Polynomial K) (RatFunc K) q) ∈ K⟮t⟯
        rw [map_div₀]
        exact K⟮t⟯.div_mem (hpoly p) (hpoly q)
    · apply adjoin_le_iff.mpr; intro z hz; rw [Set.mem_singleton_iff.mp hz]
      refine ⟨RatFunc.X, ?_⟩
      change f (algebraMap (Polynomial K) (RatFunc K) Polynomial.X) = t
      exact (IsFractionRing.lift_algebraMap (transcendental_iff_injective.mp ht) Polynomial.X).trans
        (Polynomial.aeval_X t)
  let e : RatFunc K ≃ₐ[K] F := AlgEquiv.ofBijective f ⟨f.injective, hsurj⟩
  refine ⟨e.symm x₀, e.symm x₁, ?_, ?_⟩
  · have h := congrArg e.symm hm.aeval_eq_zero
    rw [map_zero] at h
    have hcomp : (aeval ![e.symm x₀, e.symm x₁] : MvPolynomial (Fin 2) K →ₐ[K] RatFunc K) =
        e.symm.toAlgHom.comp (aeval ![x₀, x₁]) := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp
    have hev : aeval ![e.symm x₀, e.symm x₁] (polyK l) = 0 :=
      (DFunLike.congr_fun hcomp (polyK l)).trans h
    have h_eq : @aeval ℤ (RatFunc K) (Fin 2) _ _ (RatFunc.instAlgebraOfPolynomial K ℤ)
        ![e.symm x₀, e.symm x₁] (poly l) = aeval ![e.symm x₀, e.symm x₁] (polyK l) := by
      rw [polyK, aeval_def, aeval_def, eval₂_map]
      congr 1
    exact h_eq.trans hev
  · rintro ⟨h0, _⟩
    have : IsAlgebraic K x₀ := by
      have := (isAlgebraic_algHom_iff e.toAlgHom e.injective).mpr h0
      simpa using this
    exact hm.transcendental this

/-- If there is a K-algebra embedding from F₁ into an elliptic function field F₂,
then genus K F₁ ≤ 1. -/
lemma genus_le_one_of_algHom_elliptic {F₁ : Type} [Field F₁] [Algebra K F₁]
    [IsFunctionField K F₁] {E : WeierstrassCurve K} [E.IsElliptic]
    (ι : F₁ →ₐ[K] E.toAffine.FunctionField) : genus K F₁ ≤ 1 := by
  obtain ⟨A, B, hdisc, ⟨eS⟩⟩ := short_weierstrass_equiv E
  let Es : WeierstrassCurve K := ⟨0, 0, 0, A, B⟩
  let F₂ := Es.toAffine.FunctionField
  let j : F₁ →ₐ[K] F₂ := eS.toAlgHom.comp ι
  have hΔ : Es.Δ ≠ 0 := by
    have : Es.Δ = -16 * (4 * A ^ 3 + 27 * B ^ 2) := by
      simp [Es, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
    rw [this]; exact mul_ne_zero (by norm_num) hdisc
  have : Es.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  haveI : IsFunctionField K F₂ := by
    let Coord := Es.toAffine.CoordinateRing
    let x : F₂ := algebraMap Coord F₂ (algebraMap (Polynomial K) Coord Polynomial.X)
    let y : F₂ := algebraMap Coord F₂ (AdjoinRoot.root Es.toAffine.polynomial)
    have hxy : y ^ 2 = x ^ 3 + algebraMap K F₂ A * x + algebraMap K F₂ B := by
      have hr := AdjoinRoot.mk_self (f := Es.toAffine.polynomial)
      change AdjoinRoot.mk Es.toAffine.polynomial
        (Polynomial.X ^ 2 + Polynomial.C (Polynomial.C (0 : K) * Polynomial.X + Polynomial.C 0) *
          Polynomial.X - Polynomial.C (Polynomial.X ^ 3 + Polynomial.C 0 * Polynomial.X ^ 2 +
          Polynomial.C A * Polynomial.X + Polynomial.C B)) = 0 at hr
      rw [map_sub, map_add, map_pow, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C] at hr
      have hr' := congrArg (algebraMap Coord F₂) hr
      simp only [map_sub, map_add, map_mul, map_pow, map_zero, zero_mul, add_zero] at hr'
      exact sub_eq_zero.mp hr'
    have htr : Transcendental K x := by
      intro ⟨p, hp0, hp⟩
      apply hp0
      have h1 : ∀ r : Polynomial K, Polynomial.aeval x r = algebraMap (Polynomial K) F₂ r := by
        intro r; induction r using Polynomial.induction_on' with
        | add a b ha hb => simp only [map_add, ha, hb]
        | monomial k c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial]
          simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]; rfl
      have h0 : algebraMap Coord F₂ (algebraMap (Polynomial K) Coord p) = 0 :=
        (IsScalarTower.algebraMap_apply (Polynomial K) Coord F₂ p).symm.trans ((h1 p).symm.trans hp)
      exact FaithfulSMul.algebraMap_injective (Polynomial K) Coord
        (IsFractionRing.injective Coord F₂ (h0.trans (by simp)))
    have htop : K⟮x, y⟯ = ⊤ := by
      apply top_unique; intro z _
      obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := Coord) z
      have hpoly : ∀ r : Polynomial K, algebraMap Coord F₂ (algebraMap (Polynomial K) Coord r) ∈ K⟮x, y⟯ := by
        intro r; induction r using Polynomial.induction_on' with
        | add r s hr hs => simp only [map_add]; exact K⟮x, y⟯.add_mem hr hs
        | monomial k c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp only [map_mul, map_pow]
          exact K⟮x, y⟯.mul_mem (IntermediateField.algebraMap_mem _ _)
            (K⟮x, y⟯.pow_mem (subset_adjoin K _ (Or.inl rfl)) k)
      have hmem : ∀ c : Coord, algebraMap Coord F₂ c ∈ K⟮x, y⟯ := by
        intro c; refine AdjoinRoot.induction_on (f := Es.toAffine.polynomial) c fun q => ?_
        induction q using Polynomial.induction_on' with
        | add r s hr hs => simp only [map_add] at hr hs ⊢; exact K⟮x, y⟯.add_mem hr hs
        | monomial k r =>
          have hk : algebraMap Coord F₂
              (AdjoinRoot.mk Es.toAffine.polynomial (Polynomial.monomial k r)) =
              algebraMap Coord F₂ (algebraMap (Polynomial K) Coord r) * y ^ k := by
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]; rfl
          rw [hk]; exact K⟮x, y⟯.mul_mem (hpoly r) (K⟮x, y⟯.pow_mem (subset_adjoin K _ (Or.inr rfl)) k)
      exact K⟮x, y⟯.div_mem (hmem a) (hmem b)
    have hf_irr : Irreducible (X 1 ^ 2 - (X 0 ^ 3 + C A * X 0 + C B) : MvPolynomial (Fin 2) K) := by
      have hf_eq : Polynomial.Bivariate.equivMvPolynomial K Es.toAffine.polynomial =
          (X 1 ^ 2 - (X 0 ^ 3 + C A * X 0 + C B) : MvPolynomial (Fin 2) K) := by
        simp [Es, WeierstrassCurve.Affine.polynomial, map_sub, map_add, map_mul, map_pow]
      rw [← hf_eq]
      exact (WeierstrassCurve.Affine.irreducible_polynomial (W := Es.toAffine)).map
        (Polynomial.Bivariate.equivMvPolynomial K)
    exact (⟨⟨hf_irr, htr, by simp [map_sub, map_add, map_mul, map_pow, aeval_X]; linear_combination hxy⟩,
      htop⟩ : IsPlaneModel _ x y).isFunctionField
  obtain ⟨ω₂, hω₂_ne, hω₂_ord⟩ := genus_short_weierstrass_eq_one A B hdisc
  letI : Algebra F₁ F₂ := j.toAlgebra
  haveI : IsScalarTower K F₁ F₂ := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
  have hpull_mem : ∀ η ∈ regularForms K F₁,
      KaehlerDifferential.map K K F₁ F₂ η ∈ regularForms K F₂ := by
    intro η hη
    rw [mem_regularForms_iff] at hη ⊢
    intro Q
    by_cases htop : Q.ring.comap j.toRingHom = ⊤
    · obtain ⟨t, ht⟩ := IsFunctionField.exists_isSeparating (k := K) (K := F₁)
      obtain ⟨f, rfl⟩ := exists_smul_eq_of_ne_zero ht.diff_ne_zero η
      have hmap : KaehlerDifferential.map K K F₁ F₂ (f • diff K t) = j f • diff K (j t) := by
        rw [map_smul, KaehlerDifferential.map_D]
        exact (IsScalarTower.algebraMap_smul F₁ f (diff K (j t)))
      rw [hmap]
      have hf_reg : Q.1 (j f) ≤ 1 := by
        have : f ∈ Q.ring.comap j.toRingHom := by rw [htop]; trivial
        exact this
      have ht_reg : Q.1 (j t) ≤ 1 := by
        have : t ∈ Q.ring.comap j.toRingHom := by rw [htop]; trivial
        exact this
      by_cases hjf : j f = 0
      · simp [hjf]
      · by_cases hdt : diff K (j t) = 0
        · simp [hdt]
        · rw [Q.ordForm_smul hjf hdt]
          exact add_nonneg (Q.valuation_le_one_iff.mp hf_reg) (Q.ordForm_diff_nonneg ht_reg)
    · have hcov : (Q.ring.comap j.toRingHom).IsOver K := fun c => by
        show j (algebraMap K F₁ c) ∈ Q.ring
        rw [j.commutes]
        exact Q.algebraMap_mem_ring c
      obtain ⟨P, hP⟩ := (eq_top_or_exists_ring_eq _ hcov).resolve_left htop
      let u := P.uniformizer
      have hu : P.ord u = 1 := P.ord_uniformizer
      have hdu : diff K u ≠ 0 := P.diff_ne_zero_of_ord_eq_one hu
      obtain ⟨g, rfl⟩ := exists_smul_eq_of_ne_zero hdu η
      have hg0 : 0 ≤ P.ord g := by
        have := hη P
        by_cases hg_z : g = 0
        · simp [hg_z]
        · rw [P.ordForm_smul hg_z hdu, P.ordForm_diff_of_ord_eq_one hu, add_zero] at this
          exact this
      have hg_reg : Q.1 (j g) ≤ 1 := by
        have hmem : g ∈ P.ring := P.valuation_le_one_iff.mpr hg0
        rw [hP] at hmem; exact hmem
      have hu_reg : Q.1 (j u) ≤ 1 := by
        have hmem : u ∈ P.ring := P.valuation_le_one_iff.mpr (by omega)
        rw [hP] at hmem; exact hmem
      have hmap : KaehlerDifferential.map K K F₁ F₂ (g • diff K u) = j g • diff K (j u) := by
        rw [map_smul, KaehlerDifferential.map_D]
        exact (IsScalarTower.algebraMap_smul F₁ g (diff K (j u)))
      rw [hmap]
      by_cases hjg : j g = 0
      · simp [hjg]
      · by_cases hdt : diff K (j u) = 0
        · simp [hdt]
        · rw [Q.ordForm_smul hjg hdt]
          exact add_nonneg (Q.valuation_le_one_iff.mp hg_reg) (Q.ordForm_diff_nonneg hu_reg)
  have hpull_inj : Function.Injective (fun η : regularForms K F₁ =>
      (⟨KaehlerDifferential.map K K F₁ F₂ η.val, hpull_mem η.val η.property⟩ :
        regularForms K F₂)) := by
    intro η₁ η₂ heq
    apply Subtype.ext
    have heq' : KaehlerDifferential.map K K F₁ F₂ (η₁.val - η₂.val) = 0 := by
      rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val heq
    obtain ⟨t, ht⟩ := IsFunctionField.exists_isSeparating (k := K) (K := F₁)
    obtain ⟨f, hf⟩ := exists_smul_eq_of_ne_zero ht.diff_ne_zero (η₁.val - η₂.val)
    rw [← hf, map_smul, KaehlerDifferential.map_D,
      show f • (KaehlerDifferential.D K F₂ (algebraMap F₁ F₂ t)) = j f • diff K (j t) from
        IsScalarTower.algebraMap_smul F₁ f (diff K (j t))] at heq'
    have htr_jt : Transcendental K (j t) :=
      (isAlgebraic_algHom_iff j j.injective).not.mpr ht.transcendental
    have hdjt : diff K (j t) ≠ 0 := htr_jt.diff_ne_zero
    have hfz : j f = 0 := (smul_eq_zero.mp heq').resolve_right hdjt
    have hf0 : f = 0 := j.injective (hfz.trans (map_zero j).symm)
    exact sub_eq_zero.mp (by rw [← hf, hf0, zero_smul])
  have hspan_ω : ∀ η ∈ regularForms K F₂, ∃ c : K, η = c • ω₂ := by
    intro η hη
    obtain ⟨g, rfl⟩ := exists_smul_eq_of_ne_zero hω₂_ne η
    have hg_reg : ∀ Q : Place K F₂, Q.1 g ≤ 1 := fun Q => by
      by_cases hg0 : g = 0
      · simp [hg0]
      · have h : 0 ≤ Q.ordForm (g • ω₂) := (Curve.mem_regularForms_iff.mp hη) Q
        rw [Q.ordForm_smul hg0 hω₂_ne, hω₂_ord Q, add_zero] at h
        exact Q.valuation_le_one_iff.mpr h
    have hg_alg : IsAlgebraic K g := isAlgebraic_iff_valuation_le_one.mpr hg_reg
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root (minpoly K g) (by
      intro hd0
      exact minpoly.ne_zero hg_alg.isIntegral (by
        have := Polynomial.eq_C_of_degree_eq_zero hd0
        have := Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero dvd_rfl (minpoly.aeval K g)
        exact absurd (minpoly.irreducible hg_alg.isIntegral).not_isUnit (fun h => h (Polynomial.isUnit_iff_degree_eq_zero.mpr hd0))))
    have hlin : minpoly K g = Polynomial.X - Polynomial.C c := by
      have hd1 := Polynomial.degree_eq_one_of_irreducible_of_root (minpoly.irreducible hg_alg.isIntegral) hc
      have hmon := minpoly.monic hg_alg.isIntegral
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hc
      have hq1 : q = 1 := by
        have hqm : q.Monic := by
          have := congrArg Polynomial.leadingCoeff hq
          rw [Polynomial.leadingCoeff_mul, (Polynomial.monic_X_sub_C c).leadingCoeff, one_mul,
            hmon.leadingCoeff] at this
          exact this.symm
        have hqd : q.natDegree = 0 := by
          have := congrArg Polynomial.natDegree hq
          have h1 : (minpoly K g).natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some hd1
          rw [h1, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hqm.ne_zero,
            Polynomial.natDegree_X_sub_C] at this
          omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero hqd]
        have := hqm.leadingCoeff; rw [Polynomial.eq_C_of_natDegree_eq_zero hqd, Polynomial.leadingCoeff_C] at this
        simp [this]
      rw [hq, hq1, mul_one]
    have hgc : g = algebraMap K F₂ c := by
      have := minpoly.aeval K g
      rw [hlin, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at this
      exact sub_eq_zero.mp this
    rw [hgc]
    exact ⟨c, IsScalarTower.algebraMap_smul F₂ c ω₂⟩
  choose pullC hpullC using fun η : regularForms K F₁ => hspan_ω _ (hpull_mem η.val η.property)
  let pullK : regularForms K F₁ →ₗ[K] K := {
    toFun := pullC
    map_add' := fun a b => by
      have h : (pullC (a + b) - (pullC a + pullC b)) • ω₂ = 0 := by
        rw [sub_smul, add_smul, ← hpullC (a + b), ← hpullC a, ← hpullC b,
          show (a + b).val = a.val + b.val from rfl, map_add, sub_self]
      have h0 : algebraMap K F₂ (pullC (a + b) - (pullC a + pullC b)) • ω₂ = 0 := by
        rwa [IsScalarTower.algebraMap_smul]
      exact sub_eq_zero.mp ((map_eq_zero_iff _ (algebraMap K F₂).injective).mp
        ((smul_eq_zero.mp h0).resolve_right hω₂_ne))
    map_smul' := fun r a => by
      have h : (pullC (r • a) - r * pullC a) • ω₂ = 0 := by
        rw [sub_smul, mul_smul, ← hpullC (r • a), ← hpullC a,
          show (r • a).val = r • a.val from rfl, ← IsScalarTower.algebraMap_smul F₁ r a.val,
          map_smul, IsScalarTower.algebraMap_smul F₁ r _, sub_self]
      have h0 : algebraMap K F₂ (pullC (r • a) - r * pullC a) • ω₂ = 0 := by
        rwa [IsScalarTower.algebraMap_smul]
      exact sub_eq_zero.mp ((map_eq_zero_iff _ (algebraMap K F₂).injective).mp
        ((smul_eq_zero.mp h0).resolve_right hω₂_ne))
  }
  have hpullK_inj : Function.Injective pullK := fun a b hab =>
    hpull_inj (Subtype.ext (by
      change KaehlerDifferential.map K K F₁ F₂ a.val = KaehlerDifferential.map K K F₁ F₂ b.val
      rw [hpullC a, hpullC b]; exact congrArg (· • ω₂) hab))
  have hle : genus K F₁ ≤ Module.finrank K K :=
    LinearMap.finrank_le_finrank_of_injective (f := pullK) hpullK_inj
  simpa using hle

/-- If `one l` holds, any plane model `F` of `polyK l` over `K` has genus 1. -/
lemma genus_eq_one_of_one {l : Input} (hl : one l) {F : Type} [Field F] [Algebra K F]
    [IsFunctionField K F] {x₀ x₁ : F} (hm : IsPlaneModel (polyK l) x₀ x₁) :
    genus K F = 1 := by
  have hnot_hi : ¬ high l := hl.2.1
  unfold high at hnot_hi
  push Not at hnot_hi
  obtain ⟨E, hEll, x, y, hxy, hnt⟩ := hnot_hi hl.1
  let : E.IsElliptic := hEll
  have htr : Transcendental K x ∨ Transcendental K y := by
    by_contra! hh
    exact hnt (not_not.mp hh.1) (not_not.mp hh.2)
  have hle : genus K F ≤ 1 := by
    rcases htr with hx | hy
    · have heq : IsIrreducibleEquation (polyK l) x y :=
        ⟨hl.1, hx, by
          rw [polyK, aeval_def, eval₂_map]
          have h1 : (algebraMap K E.toAffine.FunctionField).comp (Int.castRingHom K) =
              algebraMap ℤ E.toAffine.FunctionField := RingHom.ext_int _ _
          rw [h1]
          rw [show (aeval ![x, y] (poly l)) = eval₂ (algebraMap ℤ E.toAffine.FunctionField) ![x, y] (poly l) from rfl] at hxy
          convert hxy using 2⟩
      obtain ⟨ι, _, _⟩ := hm.exists_algHom heq
      exact genus_le_one_of_algHom_elliptic ι
    · let f' := rename (Equiv.swap (0 : Fin 2) 1) (polyK l)
      have hm' : IsPlaneModel f' x₁ x₀ := by
        refine ⟨⟨hl.1.map (renameEquiv K (Equiv.swap 0 1)), ?_, ?_⟩, ?_⟩
        · intro ha
          obtain ⟨q, hq0, hq⟩ := ha
          have hev_eq : ∀ s : Polynomial K,
              aeval ![x₀, x₁] (Polynomial.eval₂ C (X 1) s) = Polynomial.aeval x₁ s := by
            intro s
            induction s using Polynomial.induction_on' with
            | add r t hr ht => simp [Polynomial.eval₂_add, map_add, hr, ht]
            | monomial k c => simp [← Polynomial.C_mul_X_pow_eq_monomial]
          have hdvd := (hm.toIsIrreducibleEquation.aeval_eq_zero_iff_dvd
            (Polynomial.eval₂ C (X 1) q)).mp ((hev_eq q).trans hq)
          obtain ⟨r, hr⟩ := hdvd
          have hr0 : r ≠ 0 := fun hz => by
            rw [hz, mul_zero] at hr
            apply hq0
            apply AddMonoidAlgebra.ext; refine Finsupp.ext fun k => ?_
            have := congrArg (fun p : MvPolynomial (Fin 2) K => p.coeff (Finsupp.single 1 k)) hr
            have hc : ∀ s : Polynomial K,
                (Polynomial.eval₂ (C : K →+* MvPolynomial (Fin 2) K) (X 1) s).coeff
                  (Finsupp.single 1 k) = s.coeff k := by
              intro s
              induction s using Polynomial.induction_on' with
              | add a1 b1 h1 h2 => simp [Polynomial.eval₂_add, h1, h2]
              | monomial n c =>
                rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval₂_mul,
                  Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X,
                  coeff_C_mul, X_pow_eq_monomial, coeff_monomial, Polynomial.coeff_C_mul,
                  Polynomial.coeff_X_pow]
                by_cases hnk : n = k
                · subst hnk; simp
                · have hne : Finsupp.single (1 : Fin 2) n ≠ Finsupp.single 1 k := fun he =>
                    hnk (by simpa using congrArg (fun g => g 1) he)
                  simp [hne, Ne.symm hnk]
            simpa [hc] using this
          have hdeg0 : (polyK l).degreeOf 0 = 0 := by
            have := congrArg (MvPolynomial.degreeOf 0) hr
            rw [degreeOf_mul_eq hl.1.ne_zero hr0] at this
            have hq_deg0_all : ∀ s : Polynomial K,
                (Polynomial.eval₂ (C : K →+* MvPolynomial (Fin 2) K) (X 1) s).degreeOf 0 = 0 := by
              intro s
              induction s using Polynomial.induction_on' with
              | add a1 b1 h1 h2 =>
                rw [Polynomial.eval₂_add]
                exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (by simp [h1, h2]))
              | monomial n c =>
                rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval₂_mul,
                  Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
                exact Nat.eq_zero_of_le_zero
                  ((degreeOf_C_mul_le _ _ _).trans (degreeOf_X_pow_of_ne n (by decide)).le)
            have hq_deg0 := hq_deg0_all q
            omega
          rw [polyK_eq_map_polyQ, degreeOf_map_eq_of_injective (algebraMap ℚ K).injective] at hdeg0
          exact degreeOf_zero_ne_zero_of_one hl hdeg0
        · rw [aeval_rename]
          have hsw : (![x₁, x₀] ∘ Equiv.swap (0 : Fin 2) 1) = ![x₀, x₁] := by
            ext i; fin_cases i <;> rfl
          rw [hsw]; exact hm.aeval_eq_zero
        · rw [Set.pair_comm]; exact hm.adjoin_eq_top
      have heq' : IsIrreducibleEquation f' y x :=
        ⟨hl.1.map (renameEquiv K (Equiv.swap 0 1)), hy, by
          rw [aeval_rename]
          have hsw : (![y, x] ∘ Equiv.swap (0 : Fin 2) 1) = ![x, y] := by
            ext i; fin_cases i <;> rfl
          rw [hsw, polyK, aeval_def, eval₂_map]
          have h1 : (algebraMap K E.toAffine.FunctionField).comp (Int.castRingHom K) =
              algebraMap ℤ E.toAffine.FunctionField := RingHom.ext_int _ _
          rw [h1]
          rw [show (aeval ![x, y] (poly l)) = eval₂ (algebraMap ℤ E.toAffine.FunctionField) ![x, y] (poly l) from rfl] at hxy
          convert hxy using 2⟩
      obtain ⟨ι, _, _⟩ := hm'.exists_algHom heq'
      exact genus_le_one_of_algHom_elliptic ι
  have hne0 : genus K F ≠ 0 := fun h0 => hl.2.2 (genus_zero_imp_par hm h0)
  omega

/-- A singular irreducible plane cubic over K has a rational parametrization. -/
lemma cubic_sing_imp_par {l : Input} (habs : absq l) (hd : (poly l).totalDegree = 3)
    (hs : (singSet l).Nonempty) : par l := by
  obtain ⟨⟨a, b⟩, hu0, hpd⟩ := hs
  let f : MvPolynomial (Fin 2) K := polyK l
  let shift : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
    aeval ![X 0 + C a, X 1 + C b]
  let h : MvPolynomial (Fin 2) K := shift f
  have hdeg_le : h.totalDegree ≤ 3 := by
    have : h.totalDegree ≤ f.totalDegree := by
      rw [show h = shift f from rfl, MvPolynomial.as_sum f, map_sum]
      refine (totalDegree_finset_sum_le _ _).trans (Finset.sup_le fun m hm => ?_)
      rw [monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
        map_mul, show shift (C (f.coeff m)) = C (f.coeff m) by simp [shift]]
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      refine (totalDegree_mul _ _).trans ?_
      have b0 : (shift (X 0 ^ m 0)).totalDegree ≤ m 0 := by
        rw [map_pow]; refine (totalDegree_pow _ _).trans ?_
        have : (X 0 + C a : MvPolynomial (Fin 2) K).totalDegree ≤ 1 :=
          (totalDegree_add _ _).trans (max_le (by simp [totalDegree_X]) (by simp [totalDegree_C]))
        simpa [shift] using Nat.mul_le_mul_left (m 0) this
      have b1 : (shift (X 1 ^ m 1)).totalDegree ≤ m 1 := by
        rw [map_pow]; refine (totalDegree_pow _ _).trans ?_
        have : (X 1 + C b : MvPolynomial (Fin 2) K).totalDegree ≤ 1 :=
          (totalDegree_add _ _).trans (max_le (by simp [totalDegree_X]) (by simp [totalDegree_C]))
        simpa [shift] using Nat.mul_le_mul_left (m 1) this
      have hml := le_totalDegree hm
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hml
      rw [← MvPolynomial.as_sum f]; omega
    rw [totalDegree_polyK, hd] at this; exact this
  have hh0 : h.coeff 0 = 0 := by
    rw [← constantCoeff_eq]
    have : constantCoeff.comp shift.toRingHom = eval ![a, b] := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [shift]
      · intro i; fin_cases i <;> simp [shift]
    have := DFunLike.congr_fun this f
    change constantCoeff h = eval ![a, b] f at this
    rw [this]
    have hev : eval ![a, b] f = ev l (a, b) := by
      change aeval ![a, b] (polyK l) = aeval ![a, b] (poly l)
      exact aeval_polyK_eq_aeval_poly l ![a, b]
    exact hev.trans hu0
  have hh_lin (i : Fin 2) : h.coeff (Finsupp.single i 1) = 0 := by
    have hpd_eq : pderiv i h = shift (pderiv i f) := by
      have : ∀ p : MvPolynomial (Fin 2) K, pderiv i (shift p) = shift (pderiv i p) := by
        intro p
        induction p using MvPolynomial.induction_on with
        | C c => simp [shift]
        | add p q hp hq => simp [map_add, hp, hq]
        | mul_X p j hp =>
          rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add,
            smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
            map_mul, map_mul, hp]
          fin_cases j <;> fin_cases i <;> simp [shift, map_add, pderiv_X]
      exact this f
    have h1 : (pderiv i h).coeff 0 = h.coeff (Finsupp.single i 1) := by
      rw [coeff_pderiv]; simp
    rw [← h1, hpd_eq, ← constantCoeff_eq]
    have : constantCoeff.comp shift.toRingHom = eval ![a, b] := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [shift]
      · intro j; fin_cases j <;> simp [shift]
    have hcf := DFunLike.congr_fun this (pderiv i f)
    change constantCoeff (shift (pderiv i f)) = eval ![a, b] (pderiv i f) at hcf
    rw [hcf]
    have hpi : pderiv i f = MvPolynomial.map (Int.castRingHom K) (pderiv i (poly l)) := by
      dsimp only [f, polyK]
      induction (poly l) using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p j hp =>
        rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          map_mul, map_mul, hp, pderiv_X, map_X]
        by_cases hji : j = i <;> simp [hji, pderiv_X]
    rw [hpi, eval_map]
    exact hpd i
  -- h(x, y) = Q(x, y) + C(x, y), homogeneous of degrees 2 and 3.
  let Q : Polynomial K :=
    ∑ m ∈ h.support.filter (fun m => m 0 + m 1 = 2),
      Polynomial.C (h.coeff m) * Polynomial.X ^ (m 1)
  let C3 : Polynomial K :=
    ∑ m ∈ h.support.filter (fun m => m 0 + m 1 = 3),
      Polynomial.C (h.coeff m) * Polynomial.X ^ (m 1)
  have hC3_ne : C3 ≠ 0 := by
    have hdeg3 : h.totalDegree = 3 := by
      let unshift : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
        aeval ![X 0 - C a, X 1 - C b]
      have hback : unshift h = f := by
        have : unshift.comp shift = AlgHom.id K _ := by
          apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [shift, unshift]
        exact DFunLike.congr_fun this f
      have hle' : f.totalDegree ≤ h.totalDegree := by
        rw [← hback, MvPolynomial.as_sum h, map_sum]
        refine (totalDegree_finset_sum_le _ _).trans (Finset.sup_le fun m hm => ?_)
        rw [monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
          map_mul, show unshift (C (h.coeff m)) = C (h.coeff m) by simp [unshift]]
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, zero_add]
        refine (totalDegree_mul _ _).trans ?_
        have b0 : (unshift (X 0 ^ m 0)).totalDegree ≤ m 0 := by
          rw [map_pow]; refine (totalDegree_pow _ _).trans ?_
          have : (X 0 - C a : MvPolynomial (Fin 2) K).totalDegree ≤ 1 :=
            (totalDegree_sub _ _).trans (max_le (by simp [totalDegree_X]) (by simp [totalDegree_C]))
          simpa [unshift] using Nat.mul_le_mul_left (m 0) this
        have b1 : (unshift (X 1 ^ m 1)).totalDegree ≤ m 1 := by
          rw [map_pow]; refine (totalDegree_pow _ _).trans ?_
          have : (X 1 - C b : MvPolynomial (Fin 2) K).totalDegree ≤ 1 :=
            (totalDegree_sub _ _).trans (max_le (by simp [totalDegree_X]) (by simp [totalDegree_C]))
          simpa [unshift] using Nat.mul_le_mul_left (m 1) this
        have hml := le_totalDegree hm
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hml
        rw [← MvPolynomial.as_sum h]; omega
      rw [totalDegree_polyK, hd] at hle'
      omega
    have hne : h.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro he
      have : h = 0 := by rw [MvPolynomial.as_sum h, he, Finset.sum_empty]
      rw [this, totalDegree_zero] at hdeg3; norm_num at hdeg3
    obtain ⟨m₀, hm₀, hsup⟩ := Finset.exists_mem_eq_sup h.support hne (fun m => m.sum fun _ e => e)
    have hm₀_deg : m₀ 0 + m₀ 1 = 3 := by
      have : h.totalDegree = m₀.sum (fun _ e => e) := hsup
      rw [hdeg3, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
      exact this.symm
    intro h0
    have hc := congrArg (fun p : Polynomial K => p.coeff (m₀ 1)) h0
    rw [Polynomial.coeff_zero, ← Polynomial.lcoeff_apply, map_sum] at hc
    simp only [Polynomial.lcoeff_apply] at hc
    rw [Finset.sum_eq_single m₀] at hc
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc
      exact MvPolynomial.mem_support_iff.mp hm₀ hc
    · intro m hm hne
      have hm_deg := (Finset.mem_filter.mp hm).2
      have h1ne : m 1 ≠ m₀ 1 := fun he => hne (Finsupp.ext fun i => by
        fin_cases i
        · change m 0 = m₀ 0; omega
        · exact he)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm h1ne]
    · intro hns; exact (hns (Finset.mem_filter.mpr ⟨hm₀, hm₀_deg⟩)).elim
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    -- If Q = 0, then h is homogeneous of degree 3, hence factors into 3 linear factors over K!
    have hhom : h = ∑ m ∈ h.support.filter (fun m => m 0 + m 1 = 3),
        monomial m (h.coeff m) := by
      refine (MvPolynomial.as_sum h).trans ?_
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnf => ?_
      have hd_le := (le_totalDegree hm).trans hdeg_le
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hd_le
      have hne3 : m 0 + m 1 ≠ 3 := fun he => hnf (Finset.mem_filter.mpr ⟨hm, he⟩)
      have hc0 : h.coeff m = 0 := by
        by_cases h2 : m 0 + m 1 = 2
        · have hc := congrArg (fun p : Polynomial K => p.coeff (m 1)) hQ0
          rw [Polynomial.coeff_zero, ← Polynomial.lcoeff_apply, map_sum] at hc
          simp only [Polynomial.lcoeff_apply] at hc
          rw [Finset.sum_eq_single m] at hc
          · simpa [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using hc
          · intro m' hm' hne'
            have h2' := (Finset.mem_filter.mp hm').2
            have h1ne : m' 1 ≠ m 1 := fun he => hne' (Finsupp.ext fun i => by
              fin_cases i
              · change m' 0 = m 0; omega
              · exact he)
            simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm h1ne]
          · intro hns; exact (hns (Finset.mem_filter.mpr ⟨hm, h2⟩)).elim
        · have h01 : m 0 + m 1 ≤ 1 := by omega
          by_cases hm0 : m 0 = 0
          · by_cases hm1 : m 1 = 0
            · have : m = 0 := Finsupp.ext fun i => by fin_cases i <;> simp [hm0, hm1]
              rw [this]; exact hh0
            · have : m = Finsupp.single 1 1 := Finsupp.ext fun i => by fin_cases i <;> simp [hm0] <;> omega
              rw [this]; exact hh_lin 1
          · have : m = Finsupp.single 0 1 := Finsupp.ext fun i => by fin_cases i <;> simp <;> omega
            rw [this]; exact hh_lin 0
      exact (MvPolynomial.mem_support_iff.mp hm hc0).elim
    -- Factor h as a homogeneous cubic over algebraically closed K!
    have hC3_eval : ∀ r : K, C3.eval r = 0 → (X 1 - C r * X 0 : MvPolynomial (Fin 2) K) ∣ h := by
      intro r hr
      -- Write h(X₀, X₁) = X₀^3 * C3(X₁/X₀); since (X - r) ∣ C3, homogenize the quotient!
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
      have hq_deg : q.natDegree ≤ 2 := by
        have := congrArg Polynomial.natDegree hq
        rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) (fun h0 => by
          rw [h0, mul_zero] at hq; exact hC3_ne hq), Polynomial.natDegree_X_sub_C] at this
        have hC3_le : C3.natDegree ≤ 3 := by
          refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m hm => ?_)
          have h3 := (Finset.mem_filter.mp hm).2
          refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
          rw [Polynomial.natDegree_X_pow]; omega
        omega
      let qh : MvPolynomial (Fin 2) K :=
        ∑ k ∈ Finset.range 3, C (q.coeff k) * X 0 ^ (2 - k) * X 1 ^ k
      refine ⟨qh, ?_⟩
      have hhom_eq : h = ∑ k ∈ Finset.range 4, C (C3.coeff k) * X 0 ^ (3 - k) * X 1 ^ k := by
        rw [hhom]
        have hsum_eq : ∑ m ∈ h.support.filter (fun m => m 0 + m 1 = 3),
            monomial m (h.coeff m) =
            ∑ k ∈ Finset.range 4, ∑ m ∈ (h.support.filter (fun m => m 0 + m 1 = 3)).filter
              (fun m => m 1 = k), monomial m (h.coeff m) := by
          symm
          exact Finset.sum_fiberwise_of_maps_to (fun m hm => by
            have := (Finset.mem_filter.mp hm).2; exact Finset.mem_range.mpr (by omega)) _
        rw [hsum_eq]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk_le : k ≤ 3 := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        have hck : C3.coeff k = ∑ m ∈ (h.support.filter (fun m => m 0 + m 1 = 3)).filter
            (fun m => m 1 = k), h.coeff m := by
          rw [show C3 = ∑ m ∈ h.support.filter (fun m => m 0 + m 1 = 3),
            Polynomial.C (h.coeff m) * Polynomial.X ^ m 1 from rfl,
            ← Polynomial.lcoeff_apply, map_sum]
          simp only [Polynomial.lcoeff_apply]
          conv_rhs => rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun m _ => ?_
          by_cases hmk : m 1 = k <;> simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hmk,
            Ne.symm]
        rw [hck, map_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m hm => ?_
        have h3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
        have h1 := (Finset.mem_filter.mp hm).2
        have h0 : m 0 = 3 - k := by omega
        rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, h0, h1]
        ring
      rw [hhom_eq]
      have hq_exp : ∀ k ∈ Finset.range 4,
          C3.coeff k = (if k = 0 then 0 else q.coeff (k - 1)) - r * (if k = 3 then 0 else q.coeff k) := by
        intro k hk
        have hk_le : k ≤ 3 := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        rw [hq, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        interval_cases k
        · simp
        · simp [Polynomial.coeff_X_mul]
        · simp [Polynomial.coeff_X_mul]
        · simp [Polynomial.coeff_X_mul,
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < 3)]
      have hsum_lhs : ∑ k ∈ Finset.range 4, (C : K →+* MvPolynomial (Fin 2) K) (C3.coeff k) * X 0 ^ (3 - k) * X 1 ^ k =
          (∑ k ∈ Finset.range 3, (C : K →+* MvPolynomial (Fin 2) K) (q.coeff k) * X 0 ^ (2 - k) * X 1 ^ (k + 1)) -
          (C : K →+* MvPolynomial (Fin 2) K) r * X 0 * (∑ k ∈ Finset.range 3, (C : K →+* MvPolynomial (Fin 2) K) (q.coeff k) * X 0 ^ (2 - k) * X 1 ^ k) := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        have e0 := hq_exp 0 (by decide)
        have e1 := hq_exp 1 (by decide)
        have e2 := hq_exp 2 (by decide)
        have e3 := hq_exp 3 (by decide)
        simp only [Nat.reduceEqDiff, ite_true, ite_false, Nat.reduceSub, zero_sub, mul_zero,
          sub_zero] at e0 e1 e2 e3
        rw [e0, e1, e2, e3]
        simp only [map_sub, map_neg, map_mul, pow_zero, pow_one, mul_one]
        ring
      have hfac_lhs : (X 1 - (C : K →+* MvPolynomial (Fin 2) K) r * X 0) * qh =
          (∑ k ∈ Finset.range 3, (C : K →+* MvPolynomial (Fin 2) K) (q.coeff k) * X 0 ^ (2 - k) * X 1 ^ (k + 1)) -
          (C : K →+* MvPolynomial (Fin 2) K) r * X 0 * qh := by
        rw [sub_mul]
        congr 1
        dsimp only [qh]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [pow_succ]; ring
      exact hsum_lhs.trans hfac_lhs.symm
    have hlin_dvd : ∃ u : MvPolynomial (Fin 2) K, u.totalDegree = 1 ∧ u ∣ h := by
      by_cases hd0 : C3.degree = 0
      · have hC3_c := Polynomial.eq_C_of_degree_eq_zero hd0
        have hc0 : C3.coeff 0 ≠ 0 := fun hz => hC3_ne (by rw [hC3_c, hz, map_zero])
        refine ⟨X 0, by simp [totalDegree_X], ?_⟩
        -- C3 only has k = 0 term, so h = C(C3.coeff 0) * X 0^3!
        refine ⟨C (C3.coeff 0) * X 0 ^ 2, ?_⟩
        have hhom_eq : h = C (C3.coeff 0) * X 0 ^ 3 := by
          rw [hhom]
          have : ∀ m ∈ h.support.filter (fun m => m 0 + m 1 = 3), m = Finsupp.single 0 3 := by
            intro m hm
            have h3 := (Finset.mem_filter.mp hm).2
            by_cases hm1 : m 1 = 0
            · ext i; fin_cases i <;> simp [hm1] <;> omega
            · exfalso
              have hck : C3.coeff (m 1) = 0 := by
                rw [hC3_c, Polynomial.coeff_C, ite_eq_right hm1]
              have hc : C3.coeff (m 1) = h.coeff m := by
                rw [show C3 = ∑ m' ∈ h.support.filter (fun m' => m' 0 + m' 1 = 3),
                  Polynomial.C (h.coeff m') * Polynomial.X ^ m' 1 from rfl,
                  ← Polynomial.lcoeff_apply, map_sum]
                simp only [Polynomial.lcoeff_apply]
                rw [Finset.sum_eq_single m]
                · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
                · intro m' hm' hne
                  have h3' := (Finset.mem_filter.mp hm').2
                  have h1ne : m' 1 ≠ m 1 := fun he => hne (Finsupp.ext fun i => by
                    fin_cases i
                    · change m' 0 = m 0; omega
                    · exact he)
                  simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm h1ne]
                · intro hns; exact (hns hm).elim
              exact MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp hm).1 (hc.symm.trans hck)
          rw [Finset.sum_eq_single (Finsupp.single (0 : Fin 2) 3)
            (fun m hm hne => (hne (this m hm)).elim)]
          · rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
            have hck : C3.coeff 0 = h.coeff (Finsupp.single (0 : Fin 2) 3) := by
              rw [show C3 = ∑ m' ∈ h.support.filter (fun m' => m' 0 + m' 1 = 3),
                Polynomial.C (h.coeff m') * Polynomial.X ^ m' 1 from rfl,
                ← Polynomial.lcoeff_apply, map_sum]
              simp only [Polynomial.lcoeff_apply]
              rw [Finset.sum_eq_single (Finsupp.single (0 : Fin 2) 3)]
              · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
              · intro m' hm' hne
                exact (hne (this m' hm')).elim
              · intro hns
                rw [notMem_support_iff.mp (fun hm => hns (Finset.mem_filter.mpr ⟨hm, by simp⟩))]
                simp
            rw [hck]; simp
          · intro hns
            rw [notMem_support_iff.mp (fun hm => hns (Finset.mem_filter.mpr ⟨hm, by simp⟩))]
            simp
        rw [hhom_eq]; ring
      · obtain ⟨r, hr⟩ := IsAlgClosed.exists_root C3 hd0
        refine ⟨X 1 - C r * X 0, ?_, hC3_eval r hr⟩
        have hle : (X 1 - C r * X 0 : MvPolynomial (Fin 2) K).totalDegree ≤ 1 :=
          (totalDegree_sub _ _).trans (max_le (by simp [totalDegree_X])
            ((totalDegree_mul _ _).trans (by simp [totalDegree_C, totalDegree_X])))
        have hge : 1 ≤ (X 1 - C r * X 0 : MvPolynomial (Fin 2) K).totalDegree := by
          have hc : (X 1 - C r * X 0 : MvPolynomial (Fin 2) K).coeff (Finsupp.single 1 1) = 1 := by
            simp [coeff_X, coeff_C_mul, show Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 from
              fun he => by simpa using congrArg (fun g => g 0) he]
          have hm := le_totalDegree (MvPolynomial.mem_support_iff.mpr (by rw [hc]; exact one_ne_zero))
          simpa using hm
        omega
    obtain ⟨u, hu_deg, q, hq⟩ := hlin_dvd
    have hh_irr : Irreducible h := by
      let eqv : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
        AlgEquiv.ofAlgHom shift (aeval ![X 0 - C a, X 1 - C b])
          (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [shift])
          (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [shift])
      exact habs.map eqv
    rcases hh_irr.isUnit_or_isUnit hq with hu | hq_u
    · have hu0 := (isUnit_iff_totalDegree_zero hu.ne_zero).mp hu
      omega
    · have hq0 := (isUnit_iff_totalDegree_zero hq_u.ne_zero).mp hq_u
      have hdeg_sum := congrArg MvPolynomial.totalDegree hq
      rw [totalDegree_mul_of_isDomain (fun hz => by rw [hz, totalDegree_zero] at hu_deg; omega)
        hq_u.ne_zero, hu_deg, hq0, add_zero] at hdeg_sum
      have hdeg3 : h.totalDegree = 3 := by
        let unshift : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
          aeval ![X 0 - C a, X 1 - C b]
        have hback : unshift h = f := by
          have : unshift.comp shift = AlgHom.id K _ := by
            apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [shift, unshift]
          exact DFunLike.congr_fun this f
        have hle' : f.totalDegree ≤ h.totalDegree := by
          rw [← hback, MvPolynomial.as_sum h, map_sum]
          refine (totalDegree_finset_sum_le _ _).trans (Finset.sup_le fun m hm => ?_)
          rw [monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
            map_mul, show unshift (C (h.coeff m)) = C (h.coeff m) by simp [unshift]]
          refine (totalDegree_mul _ _).trans ?_
          rw [totalDegree_C, zero_add]
          refine (totalDegree_mul _ _).trans ?_
          have b0 : (unshift (X 0 ^ m 0)).totalDegree ≤ m 0 := by
            rw [map_pow]; refine (totalDegree_pow _ _).trans ?_
            have : (X 0 - C a : MvPolynomial (Fin 2) K).totalDegree ≤ 1 :=
              (totalDegree_sub _ _).trans (max_le (by simp [totalDegree_X]) (by simp [totalDegree_C]))
            simpa [unshift] using Nat.mul_le_mul_left (m 0) this
          have b1 : (unshift (X 1 ^ m 1)).totalDegree ≤ m 1 := by
            rw [map_pow]; refine (totalDegree_pow _ _).trans ?_
            have : (X 1 - C b : MvPolynomial (Fin 2) K).totalDegree ≤ 1 :=
              (totalDegree_sub _ _).trans (max_le (by simp [totalDegree_X]) (by simp [totalDegree_C]))
            simpa [unshift] using Nat.mul_le_mul_left (m 1) this
          have hml := le_totalDegree hm
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hml
          rw [← MvPolynomial.as_sum h]; omega
        rw [totalDegree_polyK, hd] at hle'; omega
      omega
  let t : RatFunc K := RatFunc.X
  have ht : Transcendental K t := RatFunc.transcendental_X (K := K)
  have hC3t : Polynomial.aeval t C3 ≠ 0 := fun hz =>
    hC3_ne (transcendental_iff_injective.mp ht (hz.trans (map_zero _).symm))
  let x : RatFunc K := -(Polynomial.aeval t Q) / (Polynomial.aeval t C3)
  let y : RatFunc K := t * x
  refine ⟨x + algebraMap K _ a, y + algebraMap K _ b, ?_, ?_⟩
  · have hzero_h : aeval ![x, y] h = 0 := by
      have hdecomp : h = ∑ m ∈ h.support.filter (fun m => m 0 + m 1 = 2), monomial m (h.coeff m) +
          ∑ m ∈ h.support.filter (fun m => m 0 + m 1 = 3), monomial m (h.coeff m) := by
        rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h2 h3 => by omega)]
        refine (MvPolynomial.as_sum h).trans ?_
        symm
        refine Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _)
          (Finset.filter_subset _ _)) fun m hm hnu => ?_
        have hd_le := (le_totalDegree hm).trans hdeg_le
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hd_le
        have hne2 : m 0 + m 1 ≠ 2 := fun h2 => hnu (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, h2⟩))
        have hne3 : m 0 + m 1 ≠ 3 := fun h3 => hnu (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, h3⟩))
        have h01 : m 0 + m 1 ≤ 1 := by omega
        have hc0 : h.coeff m = 0 := by
          by_cases hm0 : m 0 = 0
          · by_cases hm1 : m 1 = 0
            · have : m = 0 := Finsupp.ext fun i => by fin_cases i <;> simp [hm0, hm1]
              rw [this]; exact hh0
            · have : m = Finsupp.single 1 1 := Finsupp.ext fun i => by fin_cases i <;> simp [hm0] <;> omega
              rw [this]; exact hh_lin 1
          · have : m = Finsupp.single 0 1 := Finsupp.ext fun i => by fin_cases i <;> simp <;> omega
            rw [this]; exact hh_lin 0
        exact (MvPolynomial.mem_support_iff.mp hm hc0).elim
      rw [hdecomp, map_add, map_sum, map_sum]
      have hterm2 : ∑ m ∈ h.support.filter (fun m => m 0 + m 1 = 2),
          aeval ![x, y] (monomial m (h.coeff m)) = x ^ 2 * Polynomial.aeval t Q := by
        rw [show Polynomial.aeval t Q = ∑ m ∈ h.support.filter (fun m => m 0 + m 1 = 2),
          algebraMap K _ (h.coeff m) * t ^ (m 1) by
          simp [Q, map_sum, Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow],
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have h2 := (Finset.mem_filter.mp hm).2
        rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
        simp only [y, mul_pow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        calc algebraMap K _ (h.coeff m) * (x ^ m 0 * (t ^ m 1 * x ^ m 1))
            = x ^ (m 0 + m 1) * (algebraMap K _ (h.coeff m) * t ^ m 1) := by rw [pow_add]; ring
          _ = x ^ 2 * (algebraMap K _ (h.coeff m) * t ^ m 1) := by rw [h2]
      have hterm3 : ∑ m ∈ h.support.filter (fun m => m 0 + m 1 = 3),
          aeval ![x, y] (monomial m (h.coeff m)) = x ^ 3 * Polynomial.aeval t C3 := by
        rw [show Polynomial.aeval t C3 = ∑ m ∈ h.support.filter (fun m => m 0 + m 1 = 3),
          algebraMap K _ (h.coeff m) * t ^ (m 1) by
          simp [C3, map_sum, Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow],
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have h3 := (Finset.mem_filter.mp hm).2
        rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
        simp only [y, mul_pow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        calc algebraMap K _ (h.coeff m) * (x ^ m 0 * (t ^ m 1 * x ^ m 1))
            = x ^ (m 0 + m 1) * (algebraMap K _ (h.coeff m) * t ^ m 1) := by rw [pow_add]; ring
          _ = x ^ 3 * (algebraMap K _ (h.coeff m) * t ^ m 1) := by rw [h3]
      rw [hterm2, hterm3]
      dsimp only [x]
      field_simp [hC3t]
      ring
    have heq : (aeval ![x, y]).comp shift = aeval ![x + algebraMap K _ a, y + algebraMap K _ b] := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [shift]
    have h_eq : @aeval ℤ (RatFunc K) (Fin 2) _ _ (RatFunc.instAlgebraOfPolynomial K ℤ)
        ![x + algebraMap K (RatFunc K) a, y + algebraMap K (RatFunc K) b] (poly l) =
        aeval ![x + algebraMap K (RatFunc K) a, y + algebraMap K (RatFunc K) b] (polyK l) := by
      rw [polyK, aeval_def, aeval_def, eval₂_map]
      congr 1
    exact h_eq.trans ((DFunLike.congr_fun heq (polyK l)).symm.trans hzero_h)
  · rintro ⟨hx, hy⟩
    have hx' : IsAlgebraic K x := by
      have := hx.sub (isAlgebraic_algebraMap a)
      simpa only [add_sub_cancel_right] using this
    have hy' : IsAlgebraic K y := by
      have := hy.sub (isAlgebraic_algebraMap b)
      simpa only [add_sub_cancel_right] using this
    by_cases hx0 : x = 0
    · have hQ0 : Polynomial.aeval t Q = 0 := by
        have := (div_eq_zero_iff.mp hx0).resolve_right hC3t
        exact neg_eq_zero.mp this
      exact hQ_ne (transcendental_iff_injective.mp ht (hQ0.trans (map_zero _).symm))
    · have ht_alg : IsAlgebraic K t := by
        have : t = y * x⁻¹ := by
          dsimp only [y]; rw [mul_assoc, mul_inv_cancel₀ hx0, mul_one]
        rw [this]
        exact hy'.mul hx'.inv
      exact ht ht_alg

end Conjectures.CenterManuscripts.NodeAlg
