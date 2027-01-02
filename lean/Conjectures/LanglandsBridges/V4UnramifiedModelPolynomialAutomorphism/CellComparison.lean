import Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.MaschkeLift

namespace V4UMPA
noncomputable section
open MvPolynomial IsLocalRing

section WordDensity

/-- Apply an additive homomorphism coefficientwise to a multivariate polynomial. -/
def mapCoeff {R S σ : Type} [CommSemiring R] [CommSemiring S] (f : R →+ S)
    (p : MvPolynomial σ R) : MvPolynomial σ S :=
  ∑ m ∈ p.support, monomial m (f (p.coeff m))

lemma coeff_mapCoeff {R S σ : Type} [CommSemiring R] [CommSemiring S] (f : R →+ S)
    (p : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (mapCoeff f p).coeff m = f (p.coeff m) := by
  classical
  unfold mapCoeff
  rw [coeff_sum]
  by_cases hm : m ∈ p.support
  · rw [Finset.sum_eq_single m]
    · simp [coeff_monomial]
    · intro b _ hne; simp [coeff_monomial, hne]
    · intro h; exact (h hm).elim
  · rw [Finset.sum_eq_zero fun b hb => by
      simp [coeff_monomial, show b ≠ m from fun h => hm (h ▸ hb)]]
    rw [notMem_support_iff.mp hm, map_zero]

lemma mapCoeff_zero {R S σ : Type} [CommSemiring R] [CommSemiring S] (f : R →+ S) :
    mapCoeff (σ := σ) f 0 = 0 := by
  ext m; simp [coeff_mapCoeff]

lemma mapCoeff_add {R S σ : Type} [CommSemiring R] [CommSemiring S] (f : R →+ S)
    (p q : MvPolynomial σ R) :
    mapCoeff f (p + q) = mapCoeff f p + mapCoeff f q := by
  ext m; simp [coeff_mapCoeff, map_add]

lemma mapCoeff_sum {R S σ ι : Type} [CommSemiring R] [CommSemiring S] (f : R →+ S)
    (s : Finset ι) (g : ι → MvPolynomial σ R) :
    mapCoeff f (∑ i ∈ s, g i) = ∑ i ∈ s, mapCoeff f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mapCoeff_zero f
  | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mapCoeff_add, ih]

private lemma algIndep_empty {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
    (h : Function.Injective (algebraMap K A)) :
    AlgebraicIndependent K (fun x : (∅ : Finset A) => x.1) := by
  rw [algebraicIndependent_iff]
  intro p hp
  have hconst : ∀ q : MvPolynomial (∅ : Finset A) K,
      q = C (MvPolynomial.eval Fin.elim0 (MvPolynomial.rename
        (fun x : (∅ : Finset A) => (Finset.notMem_empty x.1 x.2).elim) q)) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C r => simp
    | add a b ha hb =>
      conv_lhs => rw [ha, hb]
      simp only [map_add, C_add]
    | mul_X _ x _ => exact (Finset.notMem_empty x.1 x.2).elim
  rw [hconst p] at hp ⊢
  rw [aeval_C] at hp
  rw [(map_eq_zero_iff (algebraMap K A) h).mp hp, C_0]

private lemma eval_optionEquivLeft {K τ A : Type} [CommSemiring K] [CommSemiring A]
    [Algebra K A] (g : τ → A) (a : A) (Q : MvPolynomial (Option τ) K) :
    Polynomial.eval₂ (aeval g).toRingHom a (MvPolynomial.optionEquivLeft K τ Q) =
    aeval (Option.elim' a g) Q := by
  induction Q using MvPolynomial.induction_on with
  | C r =>
    rw [MvPolynomial.optionEquivLeft_C, Polynomial.eval₂_C, aeval_C]
    exact (aeval g).commutes r
  | add p q hp hq =>
    rw [map_add, Polynomial.eval₂_add, map_add, hp, hq]
  | mul_X p o hp =>
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hp]
    congr 1
    cases o with
    | none =>
      rw [MvPolynomial.optionEquivLeft_X_none, Polynomial.eval₂_X, aeval_X]
      rfl
    | some y =>
      rw [MvPolynomial.optionEquivLeft_X_some, Polynomial.eval₂_C, aeval_X]
      exact aeval_X g y

private lemma no_poly_rel_of_prime_lt
    {K σ : Type} [Field K]
    {I J : Ideal (MvPolynomial σ K)} [I.IsPrime] [J.IsPrime]
    (hIJ : I ≤ J)
    {τ : Type} (idx : τ → σ)
    (htJ_ind : AlgebraicIndependent K (fun y : τ =>
      algebraMap (MvPolynomial σ K ⧸ J) (FractionRing (MvPolynomial σ K ⧸ J))
        (Ideal.Quotient.mk J (X (idx y)))))
    {p₀ : MvPolynomial σ K} (hp₀J : p₀ ∈ J) (hp₀I : p₀ ∉ I)
    (u : Polynomial (MvPolynomial τ K)) (hu : u ≠ 0) :
    Polynomial.eval₂ (aeval fun y : τ =>
      algebraMap (MvPolynomial σ K ⧸ I) (FractionRing (MvPolynomial σ K ⧸ I))
        (Ideal.Quotient.mk I (X (idx y)))).toRingHom
      (algebraMap (MvPolynomial σ K ⧸ I) (FractionRing (MvPolynomial σ K ⧸ I))
        (Ideal.Quotient.mk I p₀)) u ≠ 0 := by
  let RI := MvPolynomial σ K ⧸ I
  let RJ := MvPolynomial σ K ⧸ J
  let FI := FractionRing RI
  let FJ := FractionRing RJ
  let q₀ : FI := algebraMap RI FI (Ideal.Quotient.mk I p₀)
  let liftR : MvPolynomial τ K →+* RI :=
    (Ideal.Quotient.mk I).comp (aeval (fun y : τ => X (idx y))).toRingHom
  have hliftR_FI : ∀ c : MvPolynomial τ K,
      algebraMap RI FI (liftR c) =
        (aeval fun y : τ => algebraMap RI FI (Ideal.Quotient.mk I (X (idx y)))) c := by
    intro c
    induction c using MvPolynomial.induction_on with
    | C r =>
      simp only [liftR, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
      exact (IsScalarTower.algebraMap_apply K RI FI r).symm
    | add a b ha hb => rw [liftR.map_add, (algebraMap RI FI).map_add, map_add, ha, hb]
    | mul_X a y ha =>
      rw [liftR.map_mul, (algebraMap RI FI).map_mul, map_mul, ha, aeval_X]
      simp only [liftR, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
  have hri_eq : ∀ w : Polynomial (MvPolynomial τ K),
      algebraMap RI FI (Polynomial.eval₂ liftR (Ideal.Quotient.mk I p₀) w) =
      Polynomial.eval₂ (aeval fun y : τ =>
        algebraMap RI FI (Ideal.Quotient.mk I (X (idx y)))).toRingHom q₀ w := by
    have h_add : ∀ x y : RI, algebraMap RI FI (x + y) =
        algebraMap RI FI x + algebraMap RI FI y := (algebraMap RI FI).map_add
    have h_mul : ∀ x y : RI, algebraMap RI FI (x * y) =
        algebraMap RI FI x * algebraMap RI FI y := (algebraMap RI FI).map_mul
    have h_pow : ∀ (x : RI) (k : ℕ), algebraMap RI FI (x ^ k) =
        algebraMap RI FI x ^ k := (algebraMap RI FI).map_pow
    intro w
    induction w using Polynomial.induction_on' with
    | add a b ha hb => rw [Polynomial.eval₂_add, h_add, Polynomial.eval₂_add, ha, hb]
    | monomial k c =>
      rw [Polynomial.eval₂_monomial, Polynomial.eval₂_monomial, h_mul, h_pow, hliftR_FI c]
      rfl
  induction hn : u.natDegree using Nat.strong_induction_on generalizing u with
  | _ d ih =>
    intro hzero
    by_cases hc0 : u.coeff 0 = 0
    · obtain ⟨v, rfl⟩ := Polynomial.X_dvd_iff.mpr hc0
      have hv_ne : v ≠ 0 := right_ne_zero_of_mul hu
      have hv_lt : v.natDegree < d := by
        rw [← hn, Polynomial.natDegree_X_mul hv_ne]; omega
      have hq0_ne : q₀ ≠ 0 := fun hz =>
        hp₀I (Ideal.Quotient.eq_zero_iff_mem.mp
          ((map_eq_zero_iff _ (IsFractionRing.injective RI FI)).mp hz))
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_X] at hzero
      exact ih v.natDegree hv_lt v hv_ne rfl ((mul_eq_zero.mp hzero).resolve_left hq0_ne)
    · have hRI0 : Polynomial.eval₂ liftR (Ideal.Quotient.mk I p₀) u = 0 :=
        (map_eq_zero_iff _ (IsFractionRing.injective RI FI)).mp ((hri_eq u).trans hzero)
      have hfac := congrArg (Ideal.Quotient.factor hIJ) hRI0
      have hp₀_zero : Ideal.Quotient.factor hIJ (Ideal.Quotient.mk I p₀) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hp₀J
      rw [map_zero, Polynomial.hom_eval₂, hp₀_zero, Polynomial.eval₂_at_zero] at hfac
      have hFJ0 := congrArg (algebraMap RJ FJ) hfac
      rw [(algebraMap RJ FJ).map_zero] at hFJ0
      let liftJ : MvPolynomial τ K →+* RJ := (Ideal.Quotient.factor hIJ).comp liftR
      have hr_add : ∀ x y : RJ, algebraMap RJ FJ (x + y) =
          algebraMap RJ FJ x + algebraMap RJ FJ y := (algebraMap RJ FJ).map_add
      have hr_mul : ∀ x y : RJ, algebraMap RJ FJ (x * y) =
          algebraMap RJ FJ x * algebraMap RJ FJ y := (algebraMap RJ FJ).map_mul
      have hliftJ_eq : ∀ c0 : MvPolynomial τ K,
          aeval (fun y : τ => algebraMap RJ FJ (Ideal.Quotient.mk J (X (idx y)))) c0 =
          algebraMap RJ FJ (liftJ c0) := by
        intro c0
        induction c0 using MvPolynomial.induction_on with
        | C r =>
          simp only [aeval_C, liftJ, liftR, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
            RingHom.coe_coe]
          have hC : Ideal.Quotient.factor hIJ (Ideal.Quotient.mk I (algebraMap K _ r)) =
              Ideal.Quotient.mk J (C r) := rfl
          rw [hC]
          exact IsScalarTower.algebraMap_apply K RJ FJ r
        | add a b ha hb => rw [map_add, liftJ.map_add, hr_add, ha, hb]
        | mul_X a y ha =>
          rw [map_mul, aeval_X, liftJ.map_mul, hr_mul, ha]
          congr 2; simp [liftJ, liftR, aeval_X]
      have hc0_ev := (hliftJ_eq (u.coeff 0)).trans hFJ0
      exact hc0 (htJ_ind (hc0_ev.trans (map_zero _).symm))

/-- Transcendence degree of `Frac(K[σ] / I)` over `K`, bounded by `|σ|`. -/
private def trdegOfPrime
    {K σ : Type} [Field K] [Fintype σ]
    (I : Ideal (MvPolynomial σ K)) [I.IsPrime] : ℕ := by
  classical
  let S := (Finset.range (Fintype.card σ + 1)).filter fun k =>
    ∃ s : Finset (FractionRing (MvPolynomial σ K ⧸ I)),
      AlgebraicIndependent K (fun x : s => x.1) ∧ s.card = k
  exact S.max' ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), ∅,
    algIndep_empty (algebraMap K _).injective, rfl⟩⟩

/-- In a quotient of a polynomial ring by a prime ideal, `trdeg` strictly decreases when passing
to a strictly larger prime ideal. -/
lemma trdeg_lt_of_prime_lt
    {K σ : Type} [Field K] [Fintype σ]
    {I J : Ideal (MvPolynomial σ K)} [I.IsPrime] [J.IsPrime]
    (hIJ : I < J) :
    trdegOfPrime J < trdegOfPrime I := by
  classical
  let RI := MvPolynomial σ K ⧸ I
  let RJ := MvPolynomial σ K ⧸ J
  let FI := FractionRing RI
  let FJ := FractionRing RJ
  have hgen_all : ∀ (L : Ideal (MvPolynomial σ K)) [L.IsPrime],
      IntermediateField.adjoin K
        (Set.range fun i : σ =>
          algebraMap (MvPolynomial σ K ⧸ L) (FractionRing (MvPolynomial σ K ⧸ L))
            (Ideal.Quotient.mk L (X i))) = ⊤ := by
    intro L _
    let RL := MvPolynomial σ K ⧸ L
    let FL := FractionRing RL
    apply le_antisymm le_top
    intro x _
    obtain ⟨⟨a, b⟩, hb⟩ := IsLocalization.surj (nonZeroDivisors RL) x
    have hin : ∀ q : RL, algebraMap RL FL q ∈ IntermediateField.adjoin K
        (Set.range fun i : σ => algebraMap RL FL (Ideal.Quotient.mk L (X i))) := by
      intro q
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
      induction p using MvPolynomial.induction_on with
      | C r =>
        have hr : algebraMap RL FL (Ideal.Quotient.mk L (C r)) = algebraMap K FL r :=
          (IsScalarTower.algebraMap_apply K RL FL r).symm
        rw [hr]; exact IntermediateField.algebraMap_mem _ r
      | add p₁ p₂ h₁ h₂ =>
        rw [show Ideal.Quotient.mk L (p₁ + p₂) =
          Ideal.Quotient.mk L p₁ + Ideal.Quotient.mk L p₂ from rfl, RingHom.map_add]
        exact IntermediateField.add_mem _ h₁ h₂
      | mul_X p i hp =>
        rw [show Ideal.Quotient.mk L (p * X i) =
          Ideal.Quotient.mk L p * Ideal.Quotient.mk L (X i) from rfl, RingHom.map_mul]
        exact IntermediateField.mul_mem _ hp (IntermediateField.subset_adjoin K _ ⟨i, rfl⟩)
    have hdiv : x = algebraMap RL FL a / algebraMap RL FL b.1 :=
      (eq_div_iff (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2)).mpr hb
    exact hdiv ▸ IntermediateField.div_mem _ (hin a) (hin b.1)
  have hbound : ∀ (L : Ideal (MvPolynomial σ K)) [L.IsPrime]
      (s : Finset (FractionRing (MvPolynomial σ K ⧸ L))),
      AlgebraicIndependent K (fun x : s => x.1) → s.card ≤ Fintype.card σ := by
    intro L _ s hs
    by_cases hs0 : s = ∅
    · rw [hs0, Finset.card_empty]; exact Nat.zero_le _
    let RL := MvPolynomial σ K ⧸ L
    let FL := FractionRing RL
    haveI : Nonempty s := (Finset.nonempty_iff_ne_empty.mpr hs0).to_subtype
    haveI : Algebra.IsAlgebraic
        (Algebra.adjoin K (Set.range fun i : σ => algebraMap RL FL (Ideal.Quotient.mk L (X i)))) FL := by
      rw [← IntermediateField.isAlgebraic_adjoin_iff_top, hgen_all L, Algebra.isAlgebraic_iff_isIntegral]
      exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
    obtain ⟨t, hts, ht⟩ := exists_isTranscendenceBasis_subset (R := K)
      (Set.range fun i : σ => algebraMap RL FL (Ideal.Quotient.mk L (X i)))
    obtain ⟨u, hsu, hu⟩ := exists_isTranscendenceBasis_superset (R := K) (A := FL)
      (s := (s : Set FL)) hs
    have hcard_eq : Cardinal.mk u = Cardinal.mk t := by simpa using hu.lift_cardinalMk_eq ht
    have hcard_t : Cardinal.mk t ≤ Fintype.card σ := by
      calc Cardinal.mk t ≤ Cardinal.mk (Set.range fun i : σ =>
              algebraMap RL FL (Ideal.Quotient.mk L (X i))) := Cardinal.mk_le_mk_of_subset hts
        _ ≤ Cardinal.mk σ := Cardinal.mk_range_le
        _ = Fintype.card σ := Cardinal.mk_fintype σ
    have hcard_s : Cardinal.mk (s : Set FL) ≤ Cardinal.mk u := Cardinal.mk_le_mk_of_subset hsu
    have hle : (s.card : Cardinal) ≤ Fintype.card σ := by
      calc (s.card : Cardinal) = Cardinal.mk (s : Set FL) := by simp
        _ ≤ Cardinal.mk u := hcard_s
        _ = Cardinal.mk t := hcard_eq
        _ ≤ Fintype.card σ := hcard_t
    exact_mod_cast hle
  have hmax_le : ∀ (L : Ideal (MvPolynomial σ K)) [L.IsPrime]
      (s : Finset (FractionRing (MvPolynomial σ K ⧸ L))),
      AlgebraicIndependent K (fun x : s => x.1) → s.card ≤ trdegOfPrime L := fun L _ s hs => by
    classical
    unfold trdegOfPrime
    exact Finset.le_max' _ s.card (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbound L s hs)), s, hs, rfl⟩)
  have hmax_ex : ∀ (L : Ideal (MvPolynomial σ K)) [L.IsPrime],
      ∃ s : Finset (FractionRing (MvPolynomial σ K ⧸ L)),
        AlgebraicIndependent K (fun x : s => x.1) ∧ s.card = trdegOfPrime L := fun L _ => by
    classical
    unfold trdegOfPrime
    have hmem := Finset.max'_mem
      ((Finset.range (Fintype.card σ + 1)).filter fun k =>
        ∃ s : Finset (FractionRing (MvPolynomial σ K ⧸ L)),
          AlgebraicIndependent K (fun x : s => x.1) ∧ s.card = k)
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), ∅,
        algIndep_empty (algebraMap K _).injective, rfl⟩⟩
    exact (Finset.mem_filter.mp hmem).2
  obtain ⟨sJ, hsJ_ind, hsJ_card⟩ := hmax_ex J
  haveI : Algebra.IsAlgebraic (Algebra.adjoin K
      (Set.range fun i : σ => algebraMap RJ FJ (Ideal.Quotient.mk J (X i)))) FJ := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, hgen_all J, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨tJ, htJ_sub, htJ_tb⟩ := exists_isTranscendenceBasis_subset (R := K)
    (Set.range fun i : σ => algebraMap RJ FJ (Ideal.Quotient.mk J (X i)))
  have hftJ : tJ.Finite := (Set.finite_range _).subset htJ_sub
  let tJ_fs : Finset FJ := hftJ.toFinset
  have htJ_card_ge : trdegOfPrime J ≤ tJ_fs.card := by
    by_cases hs0 : sJ = ∅
    · rw [← hsJ_card, hs0, Finset.card_empty]; exact Nat.zero_le _
    · haveI : Nonempty sJ := Finset.nonempty_iff_ne_empty.mpr hs0 |>.to_subtype
      obtain ⟨u, hsu, hu⟩ := exists_isTranscendenceBasis_superset (R := K) (A := FJ)
        (s := (sJ : Set FJ)) hsJ_ind
      have hcard_eq : Cardinal.mk u = Cardinal.mk tJ := by simpa using hu.lift_cardinalMk_eq htJ_tb
      have hle : (sJ.card : Cardinal) ≤ tJ_fs.card := by
        calc (sJ.card : Cardinal) = Cardinal.mk (sJ : Set FJ) := by simp
          _ ≤ Cardinal.mk u := Cardinal.mk_le_mk_of_subset hsu
          _ = Cardinal.mk tJ := hcard_eq
          _ = Cardinal.mk (tJ_fs : Set FJ) := by rw [hftJ.coe_toFinset]
          _ = tJ_fs.card := Cardinal.mk_coe_finset
      exact hsJ_card ▸ (by exact_mod_cast hle)
  have hpick : ∀ y : tJ_fs, ∃ i : σ, algebraMap RJ FJ (Ideal.Quotient.mk J (X i)) = y.1 :=
    fun y => htJ_sub (hftJ.mem_toFinset.mp y.2)
  choose idx hidx using hpick
  have hex_p₀ : ∃ p₀ : MvPolynomial σ K, p₀ ∈ J ∧ p₀ ∉ I := by
    by_contra hall; push Not at hall
    exact hIJ.ne (le_antisymm hIJ.le hall)
  obtain ⟨p₀, hp₀J, hp₀I⟩ := hex_p₀
  let q₀ : FI := algebraMap RI FI (Ideal.Quotient.mk I p₀)
  let emb : Option tJ_fs → FI := fun o =>
    match o with
    | none => q₀
    | some y => algebraMap RI FI (Ideal.Quotient.mk I (X (idx y)))
  have hind_opt : AlgebraicIndependent K emb := by
    rw [algebraicIndependent_iff]
    intro P hP
    by_contra hPne
    let Ppoly : Polynomial (MvPolynomial tJ_fs K) := MvPolynomial.optionEquivLeft K tJ_fs P
    have hPpoly_ne : Ppoly ≠ 0 := fun h0 =>
      hPne ((MvPolynomial.optionEquivLeft K tJ_fs).injective (by rwa [map_zero]))
    have htJ_ind : AlgebraicIndependent K (fun y : tJ_fs =>
        algebraMap RJ FJ (Ideal.Quotient.mk J (X (idx y)))) := by
      have hf_eq : (fun y : tJ_fs => algebraMap RJ FJ (Ideal.Quotient.mk J (X (idx y)))) =
          Subtype.val ∘ (fun y : tJ_fs => (⟨y.1, hftJ.mem_toFinset.mp y.2⟩ : tJ)) :=
        funext fun y => hidx y
      rw [hf_eq]
      exact htJ_tb.1.comp (fun y : tJ_fs => (⟨y.1, hftJ.mem_toFinset.mp y.2⟩ : tJ))
        (fun _ _ h => Subtype.ext (congrArg (fun z : tJ => z.1) h))
    have hev_eq : Polynomial.eval₂ (aeval fun y : tJ_fs =>
        algebraMap RI FI (Ideal.Quotient.mk I (X (idx y)))).toRingHom q₀ Ppoly =
        aeval emb P := by
      have h := eval_optionEquivLeft (fun y : tJ_fs =>
        algebraMap RI FI (Ideal.Quotient.mk I (X (idx y)))) q₀ P
      have hopt : Option.elim' q₀ (fun y : tJ_fs =>
          algebraMap RI FI (Ideal.Quotient.mk I (X (idx y)))) = emb := by
        funext o; cases o <;> rfl
      exact h.trans (congrArg (fun f => aeval f P) hopt)
    exact no_poly_rel_of_prime_lt hIJ.le idx htJ_ind hp₀J hp₀I Ppoly hPpoly_ne
      (hev_eq.trans hP)
  have hcard_emb : (Finset.univ.image emb).card ≤ trdegOfPrime I := by
    have hinj_e : Function.Injective emb := hind_opt.injective
    have hs_ind : AlgebraicIndependent K (fun x : Finset.univ.image emb => x.1) := by
      let e_opt : Option tJ_fs ≃ Finset.univ.image emb :=
        { toFun := fun o => ⟨emb o, Finset.mem_image.mpr ⟨o, Finset.mem_univ _, rfl⟩⟩
          invFun := fun x => Classical.choose (Finset.mem_image.mp x.2)
          left_inv := fun o => hinj_e (Classical.choose_spec
            (Finset.mem_image.mp (Finset.mem_image.mpr ⟨o, Finset.mem_univ _, rfl⟩))).2
          right_inv := fun x => Subtype.ext (Classical.choose_spec (Finset.mem_image.mp x.2)).2 }
      have heq_f : emb ∘ e_opt.symm = (fun x : Finset.univ.image emb => x.1) :=
        funext fun x => (Classical.choose_spec (Finset.mem_image.mp x.2)).2
      rw [← heq_f]
      exact hind_opt.comp e_opt.symm e_opt.symm.injective
    exact hmax_le I _ hs_ind
  have hcard_eq_opt : (Finset.univ.image emb).card = tJ_fs.card + 1 := by
    rw [Finset.card_image_of_injective _ hind_opt.injective, Finset.card_univ, Fintype.card_option,
      Fintype.card_coe]
  omega

/-- If a descending chain of prime ideals `vanM 0 ≥ vanM 1 ≥ ...` in `K[σ]` satisfies
`vanM (M + 1) = vanM M → vanM M = I`, then it stabilizes to `I` at some `M ≤ |σ| + 1`. -/
theorem ideal_eq_of_stabilizing_primes
    {K σ : Type} [Field K] [Fintype σ]
    (vanM : ℕ → Ideal (MvPolynomial σ K))
    (I : Ideal (MvPolynomial σ K))
    (hprime : ∀ M, (vanM M).IsPrime)
    (hanti : ∀ M, vanM (M + 1) ≤ vanM M)
    (hstab : ∀ M, vanM (M + 1) = vanM M → vanM M = I) :
    ∃ M ≤ Fintype.card σ + 1, vanM M = I := by
  classical
  haveI : ∀ M, (vanM M).IsPrime := hprime
  have hmax_le_bound : ∀ M, trdegOfPrime (vanM M) ≤ Fintype.card σ := fun M => by
    unfold trdegOfPrime
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ _)).1)
  by_contra hall; push Not at hall
  have hdrop : ∀ M, M ≤ Fintype.card σ →
      trdegOfPrime (vanM M) < trdegOfPrime (vanM (M + 1)) := fun M hM =>
    trdeg_lt_of_prime_lt (lt_of_le_of_ne (hanti M) fun heq => hall M (by omega) (hstab M heq))
  have hinc : ∀ M, M ≤ Fintype.card σ + 1 → M ≤ trdegOfPrime (vanM M) := by
    intro M; induction M with
    | zero => intro _; exact Nat.zero_le _
    | succ M ih => intro hM; have := ih (by omega); have := hdrop M (by omega); omega
  have := hinc (Fintype.card σ + 1) le_rfl
  have := hmax_le_bound (Fintype.card σ + 1)
  omega

/-- Direct helper: given a `kd`-basis `{e_j}` of an extension field `E` (with `i : kd →+* E`),
projecting `E[σ]` onto coordinate `j` sends `Ideal.map (MvPolynomial.map i) I` into `I`! -/
lemma coord_proj_mem_ideal_map
    {kd E σ : Type} [Field kd] [Field E] (i : kd →+* E) (I : Ideal (MvPolynomial σ kd))
    (f : E →+ kd) (hf_smul : ∀ (a : kd) (x : E), f (i a * x) = a * f x)
    (p : MvPolynomial σ E) (hp : p ∈ Ideal.map (MvPolynomial.map i) I) :
    mapCoeff f p ∈ I := by
  letI : Algebra kd E := i.toAlgebra
  let proj : MvPolynomial σ E →+ MvPolynomial σ kd :=
    { toFun := mapCoeff f
      map_zero' := mapCoeff_zero f
      map_add' := mapCoeff_add f }
  have hmul : ∀ (r : MvPolynomial σ E) (q : MvPolynomial σ kd), q ∈ I →
      proj (r * MvPolynomial.map i q) ∈ I := by
    intro r q hq
    induction r using MvPolynomial.induction_on' with
    | add r₁ r₂ h₁ h₂ => rw [add_mul, map_add]; exact I.add_mem h₁ h₂
    | monomial m s =>
      have heq : proj (monomial m s * MvPolynomial.map i q) =
          C (f s) * (monomial m 1 * q) := by
        ext d
        change (mapCoeff f (monomial m s * MvPolynomial.map i q)).coeff d =
          (C (f s) * (monomial m 1 * q)).coeff d
        rw [coeff_mapCoeff, coeff_monomial_mul', coeff_C_mul, coeff_monomial_mul']
        split_ifs with hmd
        · rw [coeff_map, one_mul, mul_comm s, hf_smul, mul_comm]
        · simp [map_zero f]
      rw [heq]
      exact I.mul_mem_left _ (I.mul_mem_left _ hq)
  have hmul_all : ∀ x ∈ Ideal.map (MvPolynomial.map i) I,
      ∀ r : MvPolynomial σ E, proj (r * x) ∈ I := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨q, hq, rfl⟩ r
      exact hmul r q hq
    · intro r; simp
    · intro a b _ _ ha hb r; rw [mul_add, map_add]; exact I.add_mem (ha r) (hb r)
    · intro s a _ ha r
      rw [show r * (s • a) = (r * s) * a by simp [smul_eq_mul, mul_assoc]]
      exact ha (r * s)
  simpa [proj] using hmul_all p hp 1

end WordDensity

section CoefficientDescent

/-- Given a `kd`-defined ideal `I₁ ⊆ kd[σ]` and `P ∈ E[σ]` whose cleared word-evaluation
equals an `OL`-polynomial `Q ∈ OL[τ]`, if the cleared word-evaluation is injective mod `I₁`
over `E` and mod `I₁` after reduction mod `π`, then `P` agrees mod `I₁` with a polynomial
in `OL[σ]`. -/
theorem descent_to_OL_of_const_ideal
    {kd OL L E σ τ : Type}
    [Field kd] [CommRing OL] [IsDomain OL] [IsLocalRing OL] [ValuationRing OL]
    [Field L] [Field E]
    (i_kd_OL : kd →+* OL) (i_OL_L : OL →+* L) (i_L_E : L →+* E)
    (hi_OL_L : Function.Injective i_OL_L)
    (hi_L_E : Function.Injective i_L_E)
    (hL_frac : ∀ x : L, ∃ a b : OL, b ≠ 0 ∧ x = i_OL_L a / i_OL_L b)
    (I₁ : Ideal (MvPolynomial σ kd))
    (clr : MvPolynomial σ OL → MvPolynomial τ OL)
    (hclr_add : ∀ p q, clr (p + q) = clr p + clr q)
    (hclr_smul : ∀ c p, clr (C c * p) = C c * clr p)
    (clrE : MvPolynomial σ E → MvPolynomial τ E)
    (hclrE_add : ∀ p q, clrE (p + q) = clrE p + clrE q)
    (hclrE_smul : ∀ c p, clrE (C c * p) = C c * clrE p)
    (hclrE_map : ∀ p : MvPolynomial σ OL,
      clrE (MvPolynomial.map (i_L_E.comp i_OL_L) p) =
        MvPolynomial.map (i_L_E.comp i_OL_L) (clr p))
    (hclrE_J : ∀ p ∈ Ideal.map (MvPolynomial.map (i_L_E.comp (i_OL_L.comp i_kd_OL))) I₁,
      clrE p = 0)
    (hker_E : ∀ p : MvPolynomial σ E, clrE p = 0 →
      p ∈ Ideal.map (MvPolynomial.map (i_L_E.comp (i_OL_L.comp i_kd_OL))) I₁)
    (hker_k : ∀ p : MvPolynomial σ (ResidueField OL),
      (∀ (r : MvPolynomial σ OL), MvPolynomial.map (residue OL) r = p →
        MvPolynomial.map (residue OL) (clr r) = 0) →
      p ∈ Ideal.map (MvPolynomial.map ((residue OL).comp i_kd_OL)) I₁)
    (P : MvPolynomial σ E) (Q : MvPolynomial τ OL)
    (hPQ : clrE P = MvPolynomial.map (i_L_E.comp i_OL_L) Q) :
    ∃ f : MvPolynomial σ OL,
      P - MvPolynomial.map (i_L_E.comp i_OL_L) f ∈
        Ideal.map (MvPolynomial.map (i_L_E.comp (i_OL_L.comp i_kd_OL))) I₁ := by
  classical
  let i_kd_L : kd →+* L := i_OL_L.comp i_kd_OL
  let i_kd_E : kd →+* E := i_L_E.comp i_kd_L
  let i_OL_E : OL →+* E := i_L_E.comp i_OL_L
  letI : Algebra kd E := i_kd_E.toAlgebra
  letI : Algebra L E := i_L_E.toAlgebra
  letI : Algebra kd L := i_kd_L.toAlgebra
  letI : Algebra kd (ResidueField OL) := ((residue OL).comp i_kd_OL).toAlgebra
  haveI : IsScalarTower kd L E := IsScalarTower.of_algebraMap_eq' rfl
  let A₁ := MvPolynomial σ kd ⧸ I₁
  let B := Module.Basis.ofVectorSpace kd A₁
  let rep : Module.Basis.ofVectorSpaceIndex kd A₁ → MvPolynomial σ kd :=
    fun α => Classical.choose (Ideal.Quotient.mk_surjective (B α))
  have hrep : ∀ α, Ideal.Quotient.mk I₁ (rep α) = B α :=
    fun α => Classical.choose_spec (Ideal.Quotient.mk_surjective (B α))
  let J₁E : Ideal (MvPolynomial σ E) := Ideal.map (MvPolynomial.map i_kd_E) I₁
  have hdecomp_kd : ∀ p : MvPolynomial σ kd,
      ∃ (c : Module.Basis.ofVectorSpaceIndex kd A₁ →₀ kd),
        p - c.sum (fun α r => C r * rep α) ∈ I₁ := by
    intro p
    refine ⟨B.repr (Ideal.Quotient.mk I₁ p), ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    have hsr := B.linearCombination_repr (Ideal.Quotient.mk I₁ p)
    rw [Finsupp.linearCombination_apply] at hsr
    conv_lhs => rw [← hsr]
    rw [Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← hrep α, ← smul_eq_C_mul]
    exact map_smul (Ideal.Quotient.mkₐ kd I₁) _ _
  have hdecomp_E : ∀ p : MvPolynomial σ E,
      ∃ (c : Module.Basis.ofVectorSpaceIndex kd A₁ →₀ E),
        p - c.sum (fun α r => C r * MvPolynomial.map i_kd_E (rep α)) ∈ J₁E := by
    intro p
    induction p using MvPolynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
      obtain ⟨c₁, hc₁⟩ := h₁
      obtain ⟨c₂, hc₂⟩ := h₂
      refine ⟨c₁ + c₂, ?_⟩
      have hsum : (c₁ + c₂).sum (fun α r => C r * MvPolynomial.map i_kd_E (rep α)) =
          c₁.sum (fun α r => C r * MvPolynomial.map i_kd_E (rep α)) +
          c₂.sum (fun α r => C r * MvPolynomial.map i_kd_E (rep α)) :=
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [map_add, add_mul])
      rw [hsum, show p₁ + p₂ -
          ((c₁.sum fun α r => C r * MvPolynomial.map i_kd_E (rep α)) +
            (c₂.sum fun α r => C r * MvPolynomial.map i_kd_E (rep α))) =
          (p₁ - c₁.sum fun α r => C r * MvPolynomial.map i_kd_E (rep α)) +
          (p₂ - c₂.sum fun α r => C r * MvPolynomial.map i_kd_E (rep α)) by abel]
      exact J₁E.add_mem hc₁ hc₂
    | monomial m r =>
      obtain ⟨c, hc⟩ := hdecomp_kd (monomial m 1)
      refine ⟨c.mapRange (fun a => r * i_kd_E a) (by simp), ?_⟩
      have hm_eq : monomial m r = C r * MvPolynomial.map i_kd_E (monomial m 1) := by
        simp [map_monomial, C_mul_monomial]
      have hsum_eq : (c.mapRange (fun a => r * i_kd_E a) (by simp)).sum
            (fun α s => C s * MvPolynomial.map i_kd_E (rep α)) =
          C r * MvPolynomial.map i_kd_E (c.sum fun α a => C a * rep α) := by
        rw [Finsupp.sum_mapRange_index (fun _ => by simp), Finsupp.sum, Finsupp.sum,
          map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        simp [map_mul, map_C, mul_assoc]
      rw [hm_eq, hsum_eq, ← mul_sub, ← map_sub]
      exact J₁E.mul_mem_left _ (Ideal.mem_map_of_mem (MvPolynomial.map i_kd_E) hc)
  have hind_field : ∀ (K : Type) [Field K] (j : kd →+* K)
      (c : Module.Basis.ofVectorSpaceIndex kd A₁ →₀ K),
      c.sum (fun α r => C r * MvPolynomial.map j (rep α)) ∈ Ideal.map (MvPolynomial.map j) I₁ →
      c = 0 := by
    intro K _ j c hc
    letI : Algebra kd K := j.toAlgebra
    let eK := Module.Basis.ofVectorSpace kd K
    ext α
    by_contra hne
    have hex_u : ∃ u, eK.repr (c α) u ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne (eK.repr.injective (by ext u; simpa using hall u))
    obtain ⟨u, hu⟩ := hex_u
    let f : K →+ kd := (eK.coord u).toAddMonoidHom
    have hf_smul : ∀ (a : kd) (x : K), f (j a * x) = a * f x := fun a x => by
      change eK.repr (a • x) u = a * eK.repr x u
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    have hproj := coord_proj_mem_ideal_map j I₁ f hf_smul _ hc
    have hp_eq : mapCoeff f (c.sum fun β r => C r * MvPolynomial.map j (rep β)) =
        c.sum fun β r => C (f r) * rep β := by
      rw [Finsupp.sum, Finsupp.sum, mapCoeff_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      ext m
      rw [coeff_mapCoeff, coeff_C_mul, coeff_C_mul, coeff_map, mul_comm (c β), hf_smul, mul_comm]
    rw [hp_eq, ← Ideal.Quotient.eq_zero_iff_mem, Finsupp.sum, map_sum] at hproj
    let cf : Module.Basis.ofVectorSpaceIndex kd A₁ →₀ kd := c.mapRange f (map_zero f)
    have hlin : Finsupp.linearCombination kd B cf = 0 := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (fun _ => by simp)]
      rw [Finsupp.sum]
      rw [← hproj]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [← hrep β]
      change (f (c β)) • (Ideal.Quotient.mk I₁ (rep β)) =
        Ideal.Quotient.mk I₁ (C (f (c β)) * rep β)
      rw [← smul_eq_C_mul]
      exact (map_smul (Ideal.Quotient.mkₐ kd I₁) (f (c β)) (rep β)).symm
    have hcf0 : cf = 0 := B.linearIndependent hlin
    exact hu (by
      change f (c α) = 0
      simpa [cf, Finsupp.mapRange_apply] using congrArg (fun d => d α) hcf0)
  obtain ⟨c, hc⟩ := hdecomp_E P
  have hclrE_sum : ∀ (d : Module.Basis.ofVectorSpaceIndex kd A₁ →₀ E),
      clrE (d.sum fun α r => C r * MvPolynomial.map i_kd_E (rep α)) =
      d.sum fun α r => C r * MvPolynomial.map i_OL_E (clr (MvPolynomial.map i_kd_OL (rep α))) := by
    intro d
    rw [Finsupp.sum, Finsupp.sum]
    have hadd : ∀ {ι : Type} (S : Finset ι) (g : ι → MvPolynomial σ E),
        clrE (∑ β ∈ S, g β) = ∑ β ∈ S, clrE (g β) := by
      intro ι S g; induction S using Finset.induction_on with
      | empty =>
        have h0 : clrE 0 = 0 := by simpa using hclrE_smul 0 0
        simpa using h0
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, hclrE_add, ih]
    rw [hadd]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [hclrE_smul]
    congr 1
    have hmap_eq : MvPolynomial.map i_kd_E (rep β) =
        MvPolynomial.map i_OL_E (MvPolynomial.map i_kd_OL (rep β)) := by
      rw [MvPolynomial.map_map]; rfl
    rw [hmap_eq, hclrE_map]
  have hsum_eq_Q :
      c.sum (fun α r => C r * MvPolynomial.map i_OL_E (clr (MvPolynomial.map i_kd_OL (rep α)))) =
      MvPolynomial.map i_OL_E Q := by
    rw [← hclrE_sum c]
    have hsub := hclrE_add (P - c.sum fun α r => C r * MvPolynomial.map i_kd_E (rep α))
      (c.sum fun α r => C r * MvPolynomial.map i_kd_E (rep α))
    rw [sub_add_cancel, hclrE_J _ hc, zero_add, hPQ] at hsub
    exact hsub.symm
  -- Step 1: Every `c α` lies in `L` (using an `L`-basis of `E` and any functional killing `1`!).
  have hc_in_L : ∀ α, ∃ x : L, i_L_E x = c α := by
    have hproj_ker : ∀ (ψ : E →ₗ[L] L), ψ 1 = 0 → ∀ α, ψ (c α) = 0 := by
      intro ψ hψ1 α
      let q_poly : MvPolynomial σ kd → MvPolynomial τ OL := fun p => clr (MvPolynomial.map i_kd_OL p)
      let cψ : Module.Basis.ofVectorSpaceIndex kd A₁ →₀ L :=
        c.mapRange ψ.toAddMonoidHom (map_zero ψ)
      have hψ_eval : clrE (cψ.sum fun β r => C (i_L_E r) * MvPolynomial.map i_kd_E (rep β)) = 0 := by
        have hQ0 : mapCoeff ψ.toAddMonoidHom (MvPolynomial.map i_OL_E Q) = 0 := by
          ext m
          rw [coeff_mapCoeff, coeff_map]
          change ψ (i_OL_E (Q.coeff m)) = (0 : MvPolynomial τ L).coeff m
          rw [show (0 : MvPolynomial τ L).coeff m = 0 by simp,
            show i_OL_E (Q.coeff m) = (i_OL_L (Q.coeff m)) • (1 : E) by
              rw [Algebra.smul_def, mul_one]; rfl, map_smul, hψ1, smul_zero]
        have hsum_mr := congrArg (mapCoeff ψ.toAddMonoidHom) hsum_eq_Q
        rw [hQ0, Finsupp.sum, mapCoeff_sum] at hsum_mr
        have h0 : cψ.sum (fun β r => C r * MvPolynomial.map i_OL_L (q_poly (rep β))) = 0 := by
          rw [← hsum_mr, Finsupp.sum]
          have hsub : cψ.support ⊆ c.support := Finsupp.support_mapRange
          rw [Finset.sum_subset hsub fun β _ hβ => by
            rw [Finsupp.notMem_support_iff.mp hβ, C_0, zero_mul]]
          refine Finset.sum_congr rfl fun β _ => ?_
          ext m
          have hcψβ : cψ β = ψ (c β) := rfl
          rw [hcψβ, coeff_mapCoeff, coeff_C_mul, coeff_C_mul, coeff_map, coeff_map,
            show c β * i_OL_E ((q_poly (rep β)).coeff m) =
              i_OL_L ((q_poly (rep β)).coeff m) • c β by
                rw [Algebra.smul_def, mul_comm]; rfl]
          change ψ (c β) * i_OL_L ((q_poly (rep β)).coeff m) =
            ψ (i_OL_L ((q_poly (rep β)).coeff m) • c β)
          rw [map_smul, smul_eq_mul, mul_comm]
        have := congrArg (MvPolynomial.map i_L_E) h0
        rw [map_zero] at this
        have hcψE : (cψ.sum fun β r => C (i_L_E r) * MvPolynomial.map i_kd_E (rep β)) =
            (cψ.mapRange i_L_E (map_zero i_L_E)).sum
              (fun β r => C r * MvPolynomial.map i_kd_E (rep β)) := by
          rw [Finsupp.sum_mapRange_index (by intro _; simp only [C_0, zero_mul])]
        rw [← this, hcψE, hclrE_sum (cψ.mapRange i_L_E (map_zero i_L_E)),
          Finsupp.sum_mapRange_index (by intro _; simp only [C_0, zero_mul]),
          Finsupp.sum, Finsupp.sum, map_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [map_mul, map_C, MvPolynomial.map_map]
      have hmem := hker_E _ hψ_eval
      have hz := hind_field E i_kd_E (cψ.mapRange i_L_E (map_zero i_L_E)) (by
        rw [Finsupp.sum_mapRange_index (fun _ => by simp)]; exact hmem)
      exact hi_L_E (by
        have := congrArg (fun d => d α) hz
        simpa [cψ] using this)
    -- Any element `x : E` killed by all `L`-linear `ψ : E →ₗ[L] L` with `ψ 1 = 0` lies in `L`!
    intro α
    let eL' := Module.Basis.ofVectorSpace L E
    have hex_u : ∃ u, eL'.repr 1 u ≠ 0 := by
      by_contra hall; push Not at hall
      exact one_ne_zero (eL'.repr.injective (by ext u; simpa using hall u))
    obtain ⟨u₀, hu₀⟩ := hex_u
    refine ⟨(eL'.repr 1 u₀)⁻¹ * eL'.repr (c α) u₀, ?_⟩
    apply eq_of_sub_eq_zero
    let y : E := i_L_E ((eL'.repr 1 u₀)⁻¹ * eL'.repr (c α) u₀) - c α
    have hy_u0 : eL'.repr y u₀ = 0 := by
      simp only [y, map_sub, Finsupp.sub_apply]
      rw [show i_L_E ((eL'.repr 1 u₀)⁻¹ * eL'.repr (c α) u₀) =
        ((eL'.repr 1 u₀)⁻¹ * eL'.repr (c α) u₀) • (1 : E) by
          rw [Algebra.smul_def, mul_one]; rfl,
        map_smul, Finsupp.smul_apply, smul_eq_mul, mul_assoc, mul_comm (eL'.repr (c α) u₀),
        ← mul_assoc, inv_mul_cancel₀ hu₀, one_mul, sub_self]
    have hy_other : ∀ u, u ≠ u₀ → eL'.repr y u = 0 := by
      intro u hu
      let ψ : E →ₗ[L] L := eL'.coord u - (eL'.repr 1 u / eL'.repr 1 u₀) • eL'.coord u₀
      have hψ1 : ψ 1 = 0 := by
        simp [ψ, LinearMap.sub_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
          smul_eq_mul, div_mul_cancel₀ _ hu₀]
      have hψc : ψ (c α) = 0 := hproj_ker ψ hψ1 α
      have hψy : ψ y = 0 := by
        dsimp only [y]
        rw [map_sub, hψc, sub_zero,
          show i_L_E ((eL'.repr 1 u₀)⁻¹ * eL'.repr (c α) u₀) =
            ((eL'.repr 1 u₀)⁻¹ * eL'.repr (c α) u₀) • (1 : E) by
              rw [Algebra.smul_def, mul_one]; rfl,
          map_smul, hψ1, smul_zero]
      simp only [ψ, LinearMap.sub_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
        smul_eq_mul, hy_u0, mul_zero, sub_zero] at hψy
      exact hψy
    exact eL'.repr.injective (by
      ext u
      rw [map_zero, Finsupp.zero_apply]
      by_cases h : u = u₀
      · subst h; exact hy_u0
      · exact hy_other u h)
  choose cL hcL using hc_in_L
  -- Step 2: Every `cL α` lies in `OL` (by picking `α₀ ∈ c.support` minimizing valuation)!
  let cLf : Module.Basis.ofVectorSpaceIndex kd A₁ →₀ L :=
    c.support.sum fun α => Finsupp.single α (cL α)
  have hcLf_apply : ∀ α, cLf α = cL α := by
    intro α
    by_cases hα : α ∈ c.support
    · dsimp only [cLf]
      rw [show (∑ x ∈ c.support, Finsupp.single x (cL x)) α =
        ∑ x ∈ c.support, Finsupp.single x (cL x) α from map_sum (Finsupp.applyAddHom α) _ _,
        Finset.sum_eq_single α]
      · simp
      · intro β _ hne; exact Finsupp.single_eq_of_ne (Ne.symm hne)
      · intro h; exact (h hα).elim
    · have hc0 : c α = 0 := Finsupp.notMem_support_iff.mp hα
      have hcL0 : cL α = 0 := hi_L_E (by rw [hcL α, hc0, map_zero])
      dsimp only [cLf]
      rw [show (∑ x ∈ c.support, Finsupp.single x (cL x)) α =
        ∑ x ∈ c.support, Finsupp.single x (cL x) α from map_sum (Finsupp.applyAddHom α) _ _,
        Finset.sum_eq_zero, hcL0]
      intro β hβ
      exact Finsupp.single_eq_of_ne (fun h => hα (h ▸ hβ))
  have hcL_in_OL : ∀ α, ∃ a : OL, i_OL_L a = cL α := by
    by_contra hall; push Not at hall
    -- Pick common nonzero denominator `d ∈ OL` clearing all `cL α` for `α ∈ c.support`
    have hclear_c : ∀ (S : Finset (Module.Basis.ofVectorSpaceIndex kd A₁)),
        ∃ (d : OL) (num : Module.Basis.ofVectorSpaceIndex kd A₁ → OL),
          d ≠ 0 ∧ ∀ α ∈ S, i_OL_L d * cL α = i_OL_L (num α) := by
      intro S
      induction S using Finset.induction_on with
      | empty => exact ⟨1, fun _ => 0, one_ne_zero, fun _ h => (Finset.notMem_empty _ h).elim⟩
      | @insert a s ha ih =>
        obtain ⟨d, num, hd, hnum⟩ := ih
        obtain ⟨p, q, hq, hapq⟩ := hL_frac (cL a)
        refine ⟨d * q, fun β => if β = a then d * p else q * num β, mul_ne_zero hd hq, ?_⟩
        intro β hβ
        by_cases hβa : β = a
        · subst hβa; dsimp only; rw [if_pos rfl, map_mul, map_mul, mul_assoc, hapq,
            mul_div_cancel₀ _ ((map_ne_zero_iff i_OL_L hi_OL_L).mpr hq)]
        · have hβs : β ∈ s := (Finset.mem_insert.mp hβ).resolve_left hβa
          dsimp only; rw [if_neg hβa, map_mul, map_mul, mul_comm (i_OL_L d), mul_assoc, hnum β hβs]
    obtain ⟨d, num, hd0, hnum⟩ := hclear_c c.support
    -- Pick `α₀ ∈ c.support` with `num α₀` dividing ALL `num α` (`α ∈ c.support`) via `ValuationRing.dvd_total`!
    have hSne : c.support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      obtain ⟨α, hα⟩ := hall
      apply hα 0
      have hc0 : c α = 0 := Finsupp.notMem_support_iff.mp (by rw [hempty]; exact Finset.notMem_empty α)
      exact hi_L_E (by rw [hcL α, hc0, map_zero, map_zero])
    have hmin_ex : ∀ (S : Finset (Module.Basis.ofVectorSpaceIndex kd A₁)), S.Nonempty →
        ∃ α₀ ∈ S, ∀ α ∈ S, num α₀ ∣ num α := by
      intro S; induction S using Finset.induction_on with
      | empty => intro h; exact (Finset.not_nonempty_empty h).elim
      | @insert a s _ ih =>
        intro _
        by_cases hs : s.Nonempty
        · obtain ⟨b, hb, hbd⟩ := ih hs
          rcases ValuationRing.dvd_total (num a) (num b) with h | h
          · refine ⟨a, Finset.mem_insert_self _ _, fun x hx => ?_⟩
            rcases Finset.mem_insert.mp hx with rfl | hxs
            · exact dvd_refl _
            · exact dvd_trans h (hbd x hxs)
          · refine ⟨b, Finset.mem_insert_of_mem hb, fun x hx => ?_⟩
            rcases Finset.mem_insert.mp hx with rfl | hxs
            · exact h
            · exact hbd x hxs
        · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
          exact ⟨a, Finset.mem_insert_self _ _, fun x hx => by rw [Finset.mem_singleton.mp hx]⟩
    obtain ⟨α₀, hα₀, hdiv⟩ := hmin_ex c.support hSne
    have hnum0_ne : num α₀ ≠ 0 := by
      intro h0
      obtain ⟨α, hα⟩ := hall
      by_cases hmem : α ∈ c.support
      · obtain ⟨q, hq⟩ := hdiv α hmem
        rw [h0, zero_mul] at hq
        have hcL0 : cL α = 0 := (mul_eq_zero.mp (by rw [hnum α hmem, hq, map_zero])).resolve_left
          ((map_ne_zero_iff i_OL_L hi_OL_L).mpr hd0)
        exact hα 0 (by rw [hcL0, map_zero])
      · have hc0 : c α = 0 := Finsupp.notMem_support_iff.mp hmem
        exact hα 0 (hi_L_E (by rw [hcL α, hc0, map_zero, map_zero]))
    have hnum_not_all : ¬ ∀ α ∈ c.support, d ∣ num α := by
      intro hall_d
      obtain ⟨α, hα⟩ := hall
      by_cases hmem : α ∈ c.support
      · obtain ⟨t, ht⟩ := hall_d α hmem
        apply hα t
        exact (mul_left_cancel₀ ((map_ne_zero_iff i_OL_L hi_OL_L).mpr hd0)
          (by rw [hnum α hmem, ht, map_mul])).symm
      · have hc0 : c α = 0 := Finsupp.notMem_support_iff.mp hmem
        exact hα 0 (hi_L_E (by rw [hcL α, hc0, map_zero, map_zero]))
    have hd_not_dvd : ¬ d ∣ num α₀ := fun hd0' =>
      hnum_not_all fun α hα => dvd_trans hd0' (hdiv α hα)
    obtain ⟨m_val, hm_val⟩ := (ValuationRing.dvd_total (num α₀) d).resolve_right hd_not_dvd
    have hm_mem : m_val ∈ maximalIdeal OL := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      apply hd_not_dvd
      exact ⟨↑(hu.unit⁻¹), by rw [hm_val, mul_assoc, hu.mul_val_inv, mul_one]⟩
    -- Divide `num α` by `num α₀` to get `b_val α ∈ OL` with `b_val α₀ = 1`!
    choose b_val hb_val using fun α (hα : α ∈ c.support) => hdiv α hα
    let g_res : MvPolynomial σ (ResidueField OL) :=
      ∑ α ∈ c.support.attach,
        C (residue OL (b_val α.1 α.2)) * MvPolynomial.map ((residue OL).comp i_kd_OL) (rep α.1)
    have hres_zero : ∀ r : MvPolynomial σ OL, MvPolynomial.map (residue OL) r = g_res →
        MvPolynomial.map (residue OL) (clr r) = 0 := by
      intro r hr
      let r₀ : MvPolynomial σ OL :=
        ∑ α ∈ c.support.attach, C (b_val α.1 α.2) * MvPolynomial.map i_kd_OL (rep α.1)
      have hr_diff : ∃ t : MvPolynomial σ OL,
          ∀ m, (r - r₀).coeff m ∈ maximalIdeal OL := by
        refine ⟨0, fun m => ?_⟩
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        change residue OL ((r - r₀).coeff m) = 0
        rw [← coeff_map, map_sub, hr]
        have hr0_res : MvPolynomial.map (residue OL) r₀ = g_res := by
          dsimp only [r₀, g_res]
          rw [map_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [map_mul, map_C, MvPolynomial.map_map]
        rw [hr0_res, sub_self]; simp
      have hclr_r0 : clr r₀ = C m_val * Q := by
        apply MvPolynomial.map_injective i_OL_E (hi_L_E.comp hi_OL_L)
        rw [← hclrE_map, map_mul, map_C, ← hPQ]
        have hsum_r0 : MvPolynomial.map i_OL_E r₀ =
            C (i_OL_E m_val) * c.sum fun α s => C s * MvPolynomial.map i_kd_E (rep α) := by
          dsimp only [r₀]
          rw [map_sum, Finsupp.sum, Finset.mul_sum, ← Finset.sum_attach c.support]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [map_mul, map_C, MvPolynomial.map_map, ← mul_assoc, ← map_mul]
          refine congrArg (· * MvPolynomial.map i_kd_E (rep α.1)) (congrArg C ?_)
          have hL : i_OL_L (b_val α.1 α.2) = i_OL_L m_val * cL α.1 := by
            have hmul : i_OL_L d * i_OL_L (b_val α.1 α.2) =
                i_OL_L d * (i_OL_L m_val * cL α.1) := by
              calc i_OL_L d * i_OL_L (b_val α.1 α.2)
                  = i_OL_L (num α₀ * m_val) * i_OL_L (b_val α.1 α.2) := by rw [hm_val]
                _ = i_OL_L m_val * i_OL_L (num α₀ * b_val α.1 α.2) := by
                      simp only [map_mul]; ring
                _ = i_OL_L m_val * i_OL_L (num α.1) :=
                      congrArg (i_OL_L m_val * i_OL_L ·) (hb_val α.1 α.2).symm
                _ = i_OL_L m_val * (i_OL_L d * cL α.1) := by
                      rw [hnum α.1 α.2]
                _ = i_OL_L d * (i_OL_L m_val * cL α.1) := by ring
            exact mul_left_cancel₀ ((map_ne_zero_iff i_OL_L hi_OL_L).mpr hd0) hmul
          simpa [i_OL_E, hcL] using congrArg i_L_E hL
        rw [hsum_r0, hclrE_smul, hclrE_sum c, hsum_eq_Q, hPQ]
      have hclr_diff0 : MvPolynomial.map (residue OL) (clr (r - r₀)) = 0 := by
        -- `r - r₀` has every coeff in `maximalIdeal OL`!
        have hadd_clr : ∀ {ι : Type} (S : Finset ι) (g : ι → MvPolynomial σ OL),
            clr (∑ m ∈ S, g m) = ∑ m ∈ S, clr (g m) := by
          intro ι S g; induction S using Finset.induction_on with
          | empty => simpa using hclr_smul 0 0
          | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hclr_add, ih]
        rw [show r - r₀ = ∑ m ∈ (r - r₀).support, monomial m ((r - r₀).coeff m) from
          (r - r₀).as_sum, hadd_clr, map_sum]
        refine Finset.sum_eq_zero fun m _ => ?_
        have hmon : monomial m ((r - r₀).coeff m) = C ((r - r₀).coeff m) * monomial m 1 := by
          rw [C_mul_monomial, mul_one]
        rw [hmon, hclr_smul, map_mul, map_C]
        have hmem_m : residue OL ((r - r₀).coeff m) = 0 := by
          change Ideal.Quotient.mk (maximalIdeal OL) _ = 0
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (hr_diff.choose_spec m)
        rw [hmem_m, map_zero, zero_mul]
      have hsplit : clr r = clr (r - r₀) + clr r₀ := by rw [← hclr_add, sub_add_cancel]
      rw [hsplit, map_add, hclr_diff0, zero_add, hclr_r0, map_mul, map_C]
      have hmz : residue OL m_val = 0 := by
        change Ideal.Quotient.mk (maximalIdeal OL) _ = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hm_mem
      rw [hmz, map_zero, zero_mul]
    have hmem_k := hker_k g_res hres_zero
    let c_res : Module.Basis.ofVectorSpaceIndex kd A₁ →₀ ResidueField OL :=
      c.support.attach.sum fun α => Finsupp.single α.1 (residue OL (b_val α.1 α.2))
    have hsum_res : c_res.sum (fun α s => C s * MvPolynomial.map ((residue OL).comp i_kd_OL) (rep α)) =
        g_res := by
      dsimp only [c_res, g_res]
      have hadd_f : ∀ (S : Finset {x // x ∈ c.support}),
          (S.sum fun α => Finsupp.single α.1 (residue OL (b_val α.1 α.2))).sum
            (fun α s => C s * MvPolynomial.map ((residue OL).comp i_kd_OL) (rep α)) =
          S.sum fun α => C (residue OL (b_val α.1 α.2)) *
            MvPolynomial.map ((residue OL).comp i_kd_OL) (rep α.1) := by
        intro S; induction S using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha,
            Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [map_add, add_mul]),
            Finsupp.sum_single_index (by simp), ih]
      exact hadd_f c.support.attach
    have hc_res0 : c_res = 0 := hind_field (ResidueField OL) ((residue OL).comp i_kd_OL) c_res
      (by rw [hsum_res]; exact hmem_k)
    have hb0_one : b_val α₀ hα₀ = 1 :=
      mul_left_cancel₀ hnum0_ne (by rw [← hb_val α₀ hα₀, mul_one])
    have hval0 : c_res α₀ = residue OL (b_val α₀ hα₀) := by
      dsimp only [c_res]
      rw [show (∑ α ∈ c.support.attach, Finsupp.single α.1 (residue OL (b_val α.1 α.2))) α₀ =
        ∑ α ∈ c.support.attach, Finsupp.single α.1 (residue OL (b_val α.1 α.2)) α₀ from
          map_sum (Finsupp.applyAddHom α₀) _ _, Finset.sum_eq_single ⟨α₀, hα₀⟩]
      · simp
      · intro β _ hne
        exact Finsupp.single_eq_of_ne (fun h => hne (Subtype.ext h.symm))
      · intro h; exact (h (Finset.mem_attach _ _)).elim
    have h10 : (1 : ResidueField OL) = 0 := by
      rw [← map_one (residue OL), ← hb0_one, ← hval0, hc_res0, Finsupp.zero_apply]
    exact one_ne_zero h10
  choose a_OL ha_OL using hcL_in_OL
  refine ⟨c.support.sum fun α => C (a_OL α) * MvPolynomial.map i_kd_OL (rep α), ?_⟩
  have heq : MvPolynomial.map i_OL_E (c.support.sum fun α => C (a_OL α) * MvPolynomial.map i_kd_OL (rep α)) =
      c.sum fun α r => C r * MvPolynomial.map i_kd_E (rep α) := by
    rw [map_sum, Finsupp.sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_mul, map_C, MvPolynomial.map_map]
    congr 1
    · congr 1; exact (congrArg i_L_E (ha_OL α)).trans (hcL α)
  rw [heq]; exact hc

/-- Exact mirror for the inverse map `h_j ∈ OL[σ]` when `Q_j ∈ E[σ]` agrees on `μ₂` with an
`OL`-polynomial `R_j ∈ OL[τ]`. -/
theorem descent_to_OL_of_OL_ideal
    {OL L E σ τ : Type}
    [CommRing OL] [IsDomain OL] [IsDiscreteValuationRing OL]
    [Field L] [Field E]
    (i_OL_L : OL →+* L) (i_L_E : L →+* E)
    (hi_OL_L : Function.Injective i_OL_L)
    (hi_L_E : Function.Injective i_L_E)
    (hL_frac : ∀ x : L, ∃ a b : OL, b ≠ 0 ∧ x = i_OL_L a / i_OL_L b)
    {π : OL} (hπ : Irreducible π)
    (J : Ideal (MvPolynomial σ OL))
    (clr : MvPolynomial σ OL → MvPolynomial τ OL)
    (hclr_add : ∀ p q, clr (p + q) = clr p + clr q)
    (hclr_smul : ∀ c p, clr (C c * p) = C c * clr p)
    (hclr_J : ∀ p ∈ J, clr p = 0)
    (clrE : MvPolynomial σ E → MvPolynomial τ E)
    (hclrE_add : ∀ p q, clrE (p + q) = clrE p + clrE q)
    (hclrE_smul : ∀ c p, clrE (C c * p) = C c * clrE p)
    (hclrE_map : ∀ p : MvPolynomial σ OL,
      clrE (MvPolynomial.map (i_L_E.comp i_OL_L) p) =
        MvPolynomial.map (i_L_E.comp i_OL_L) (clr p))
    (hclrE_J : ∀ p ∈ Ideal.map (MvPolynomial.map (i_L_E.comp i_OL_L)) J,
      clrE p = 0)
    (hker_E : ∀ p : MvPolynomial σ E, clrE p = 0 →
      p ∈ Ideal.map (MvPolynomial.map (i_L_E.comp i_OL_L)) J)
    (hker_k : ∀ p : MvPolynomial σ OL,
      MvPolynomial.map (residue OL) (clr p) = 0 →
      ∃ (r : MvPolynomial σ OL) (q : MvPolynomial σ OL), q ∈ J ∧ p - q = C π * r)
    (P : MvPolynomial σ E) (R : MvPolynomial τ OL)
    (hPR : clrE P = MvPolynomial.map (i_L_E.comp i_OL_L) R) :
    ∃ h : MvPolynomial σ OL,
      P - MvPolynomial.map (i_L_E.comp i_OL_L) h ∈
        Ideal.map (MvPolynomial.map (i_L_E.comp i_OL_L)) J := by
  classical
  let i_OL_E : OL →+* E := i_L_E.comp i_OL_L
  letI : Algebra L E := i_L_E.toAlgebra
  -- Step 1: Descend `P` from `E[σ] / J_E` to `L[σ] / J_L` using an `L`-basis of `E` containing `1`.
  let JL : Ideal (MvPolynomial σ L) := Ideal.map (MvPolynomial.map i_OL_L) J
  let JE : Ideal (MvPolynomial σ E) := Ideal.map (MvPolynomial.map i_OL_E) J
  have hJE_eq : JE = Ideal.map (MvPolynomial.map i_L_E) JL := by
    rw [Ideal.map_map]
    exact congrArg (fun f : MvPolynomial σ OL →+* MvPolynomial σ E => Ideal.map f J)
      (RingHom.ext fun p => by
        change MvPolynomial.map i_OL_E p = MvPolynomial.map i_L_E (MvPolynomial.map i_OL_L p)
        rw [MvPolynomial.map_map])
  -- Pick an `L`-linear map `proj : E →ₗ[L] L` with `proj 1 = 1`!
  have hproj_ex : ∃ φ : E →ₗ[L] L, φ 1 = 1 := by
    let e := Module.Basis.ofVectorSpace L E
    have h1ne : (1 : E) ≠ 0 := one_ne_zero
    have hex_i : ∃ u, e.repr 1 u ≠ 0 := by
      by_contra hall; push Not at hall
      exact h1ne (e.repr.injective (by ext u; simpa using hall u))
    obtain ⟨u, hu⟩ := hex_i
    exact ⟨(e.repr 1 u)⁻¹ • e.coord u, by
      simp [LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul, inv_mul_cancel₀ hu]⟩
  obtain ⟨φ, hφ1⟩ := hproj_ex
  let PL : MvPolynomial σ L := mapCoeff φ.toAddMonoidHom P
  have hclrL_def : ∀ p : MvPolynomial σ L,
      ∃ q : MvPolynomial τ L, clrE (MvPolynomial.map i_L_E p) = MvPolynomial.map i_L_E q := by
    intro p
    induction p using MvPolynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
      obtain ⟨q₁, hq₁⟩ := h₁; obtain ⟨q₂, hq₂⟩ := h₂
      exact ⟨q₁ + q₂, by rw [map_add, hclrE_add, hq₁, hq₂, map_add]⟩
    | monomial m r =>
      obtain ⟨a, b, hb, hr⟩ := hL_frac r
      have hbm : MvPolynomial.map i_L_E (monomial m r) =
          C (i_L_E (i_OL_L b)⁻¹) * MvPolynomial.map i_OL_E (monomial m a) := by
        rw [map_monomial, map_monomial, C_mul_monomial, hr]
        congr 1; simp [i_OL_E, div_eq_inv_mul]
      refine ⟨C (i_OL_L b)⁻¹ * MvPolynomial.map i_OL_L (clr (monomial m a)), ?_⟩
      rw [hbm, hclrE_smul, hclrE_map, map_mul, map_C, MvPolynomial.map_map]
  have hPL_mem : P - MvPolynomial.map i_L_E PL ∈ JE := by
    apply hker_E
    obtain ⟨qL, hqL⟩ := hclrL_def PL
    have hclrE_sub : clrE (P - MvPolynomial.map i_L_E PL) =
        clrE P - clrE (MvPolynomial.map i_L_E PL) := by
      have hneg : clrE (-MvPolynomial.map i_L_E PL) = -clrE (MvPolynomial.map i_L_E PL) := by
        simpa using hclrE_smul (-1) (MvPolynomial.map i_L_E PL)
      rw [sub_eq_add_neg, hclrE_add, hneg, ← sub_eq_add_neg]
    rw [hclrE_sub, hPR, hqL, sub_eq_zero]
    have hclrE_sum : ∀ {ι : Type} (S : Finset ι) (g : ι → MvPolynomial σ E),
        clrE (∑ x ∈ S, g x) = ∑ x ∈ S, clrE (g x) := by
      intro ι S g; induction S using Finset.induction_on with
      | empty => simpa using hclrE_smul 0 0
      | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hclrE_add, ih]
    choose qm hqm using fun m : σ →₀ ℕ => hclrL_def (monomial m 1)
    have hP_exp : clrE P = ∑ m ∈ P.support, C (P.coeff m) * MvPolynomial.map i_L_E (qm m) := by
      conv_lhs => rw [P.as_sum]
      rw [hclrE_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hmon : monomial m (P.coeff m) = C (P.coeff m) * MvPolynomial.map i_L_E (monomial m 1) := by
        simp [map_monomial, C_mul_monomial]
      rw [hmon, hclrE_smul, hqm m]
    have hPL_exp : MvPolynomial.map i_L_E qL =
        ∑ m ∈ P.support, C (i_L_E (PL.coeff m)) * MvPolynomial.map i_L_E (qm m) := by
      rw [← hqL]
      conv_lhs => rw [PL.as_sum]
      rw [map_sum, hclrE_sum]
      have hsub_supp : PL.support ⊆ P.support := fun m hm => by
        rw [MvPolynomial.mem_support_iff] at hm ⊢
        intro h0
        apply hm
        rw [show PL.coeff m = φ (P.coeff m) from coeff_mapCoeff _ _ _, h0, map_zero]
      rw [Finset.sum_subset hsub_supp fun m _ hm => by
        rw [MvPolynomial.notMem_support_iff.mp hm, monomial_zero, map_zero]
        simpa using hclrE_smul 0 0]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hmon : MvPolynomial.map i_L_E (monomial m (PL.coeff m)) =
          C (i_L_E (PL.coeff m)) * MvPolynomial.map i_L_E (monomial m 1) := by
        simp [map_monomial, C_mul_monomial]
      rw [hmon, hclrE_smul, hqm m]
    rw [hPL_exp]
    have hqL_eq_R : qL = MvPolynomial.map i_OL_L R := by
      have h1 : MvPolynomial.map i_L_E qL =
          ∑ m ∈ P.support, C (i_L_E (φ (P.coeff m))) * MvPolynomial.map i_L_E (qm m) := by
        convert hPL_exp using 2 with m
        rw [show PL.coeff m = φ (P.coeff m) from coeff_mapCoeff _ _ _]
      ext t
      apply hi_L_E
      have hcoeff_R : (MvPolynomial.map i_OL_E R).coeff t =
          ∑ m ∈ P.support, P.coeff m * i_L_E ((qm m).coeff t) := by
        rw [← hPR, hP_exp, coeff_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [coeff_C_mul, coeff_map]
      have hcoeff_qL : (MvPolynomial.map i_L_E qL).coeff t =
          ∑ m ∈ P.support, i_L_E (φ (P.coeff m)) * i_L_E ((qm m).coeff t) := by
        rw [h1, coeff_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [coeff_C_mul, coeff_map]
      have hφ_eq := congrArg φ hcoeff_R
      have hLHS : φ ((MvPolynomial.map i_OL_E R).coeff t) = i_OL_L (R.coeff t) := by
        rw [coeff_map, show i_OL_E (R.coeff t) = i_OL_L (R.coeff t) • (1 : E) by
          rw [Algebra.smul_def, mul_one]; rfl, map_smul, hφ1, smul_eq_mul, mul_one]
      have hRHS : φ (∑ m ∈ P.support, P.coeff m * i_L_E ((qm m).coeff t)) =
          ∑ m ∈ P.support, φ (P.coeff m) * (qm m).coeff t := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [mul_comm, show i_L_E ((qm m).coeff t) * P.coeff m =
          (qm m).coeff t • P.coeff m by rw [Algebra.smul_def]; rfl, map_smul, smul_eq_mul, mul_comm]
      rw [hLHS, hRHS] at hφ_eq
      rw [coeff_map, hφ_eq]
      rw [show i_L_E (∑ m ∈ P.support, φ (P.coeff m) * (qm m).coeff t) =
        ∑ m ∈ P.support, i_L_E (φ (P.coeff m)) * i_L_E ((qm m).coeff t) by
          simp [map_sum, map_mul]]
      exact (coeff_map i_L_E qL t).symm.trans hcoeff_qL
    rw [← hPL_exp, hqL_eq_R, MvPolynomial.map_map]
  -- Step 2: Clear denominators of `PL` in `OL[σ]`: `∃ k : ℕ, ∃ p : MvPolynomial σ OL, π^k • PL ≡ p mod JL`.
  have hclear_PL : ∃ (k : ℕ) (p : MvPolynomial σ OL),
      C (i_OL_L (π ^ k)) * PL = MvPolynomial.map i_OL_L p := by
    induction PL using MvPolynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
      obtain ⟨k₁, q₁, hq₁⟩ := h₁; obtain ⟨k₂, q₂, hq₂⟩ := h₂
      refine ⟨max k₁ k₂, C (π ^ (max k₁ k₂ - k₁)) * q₁ + C (π ^ (max k₁ k₂ - k₂)) * q₂, ?_⟩
      have e1 : π ^ max k₁ k₂ = π ^ (max k₁ k₂ - k₁) * π ^ k₁ := by
        rw [← pow_add]; congr 1; omega
      have e2 : π ^ max k₁ k₂ = π ^ (max k₁ k₂ - k₂) * π ^ k₂ := by
        rw [← pow_add]; congr 1; omega
      rw [map_add, map_mul, map_mul, map_C, map_C, mul_add]
      rw [show C (i_OL_L (π ^ max k₁ k₂)) * p₁ =
            C (i_OL_L (π ^ (max k₁ k₂ - k₁))) * (C (i_OL_L (π ^ k₁)) * p₁) by
              rw [e1, map_mul, map_mul, mul_assoc],
          show C (i_OL_L (π ^ max k₁ k₂)) * p₂ =
            C (i_OL_L (π ^ (max k₁ k₂ - k₂))) * (C (i_OL_L (π ^ k₂)) * p₂) by
              rw [e2, map_mul, map_mul, mul_assoc], hq₁, hq₂]
    | monomial m r =>
      obtain ⟨a, b, hb, hr⟩ := hL_frac r
      obtain ⟨k, u, hbu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb hπ
      refine ⟨k, monomial m (a * ↑(u⁻¹)), ?_⟩
      rw [C_mul_monomial, map_monomial]
      congr 1
      rw [hr, hbu, map_mul, map_mul, mul_div_assoc']
      have hu0 : i_OL_L (u : OL) ≠ 0 := (map_ne_zero_iff i_OL_L hi_OL_L).mpr u.ne_zero
      have hπ0 : i_OL_L (π ^ k) ≠ 0 :=
        (map_ne_zero_iff i_OL_L hi_OL_L).mpr (pow_ne_zero k hπ.ne_zero)
      field_simp [hu0, hπ0]
      rw [mul_assoc, ← i_OL_L.map_mul (u : OL) (↑(u⁻¹) : OL),
        u.mul_inv, i_OL_L.map_one, mul_one]
  -- Step 3: Take minimal `k : ℕ` such that `∃ p ∈ OL[σ], C (i_OL_E (π ^ k)) * P - map i_OL_E p ∈ JE`.
  have hex_k : ∃ k : ℕ, ∃ p : MvPolynomial σ OL,
      C (i_OL_E (π ^ k)) * P - MvPolynomial.map i_OL_E p ∈ JE := by
    obtain ⟨k, p, hp⟩ := hclear_PL
    refine ⟨k, p, ?_⟩
    have h1 := congrArg (MvPolynomial.map i_L_E) hp
    rw [map_mul, map_C, MvPolynomial.map_map] at h1
    have h2 : C (i_OL_E (π ^ k)) * P - MvPolynomial.map i_OL_E p =
        C (i_OL_E (π ^ k)) * (P - MvPolynomial.map i_L_E PL) := by
      rw [mul_sub]; congr 1
      exact h1.symm
    rw [h2]
    exact JE.mul_mem_left _ hPL_mem
  let k_min := Nat.find hex_k
  obtain ⟨p, hp⟩ := Nat.find_spec hex_k
  by_cases hk0 : k_min = 0
  · refine ⟨p, ?_⟩
    rw [show Nat.find hex_k = 0 from hk0, pow_zero, map_one, C_1, one_mul] at hp
    exact hp
  · exfalso
    obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hclr_p : MvPolynomial.map (residue OL) (clr p) = 0 := by
      have hclrE_p : clrE (MvPolynomial.map i_OL_E p) =
          MvPolynomial.map i_OL_E (C (π ^ k_min) * R) := by
        have hdiff : clrE (C (i_OL_E (π ^ k_min)) * P - MvPolynomial.map i_OL_E p) = 0 :=
          hclrE_J _ hp
        have hsub := hclrE_add (C (i_OL_E (π ^ k_min)) * P - MvPolynomial.map i_OL_E p)
          (MvPolynomial.map i_OL_E p)
        rw [sub_add_cancel, hdiff, zero_add, hclrE_smul, hPR] at hsub
        rw [← hsub, map_mul, map_C]
      rw [hclrE_map] at hclrE_p
      have hEq : clr p = C (π ^ k_min) * R :=
        MvPolynomial.map_injective i_OL_E (hi_L_E.comp hi_OL_L) hclrE_p
      rw [hEq, map_mul, map_C, hk', pow_succ]
      have hπz : residue OL π = 0 := by
        change Ideal.Quotient.mk (maximalIdeal OL) π = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, hπ.maximalIdeal_eq, Ideal.mem_span_singleton]
      simp [map_mul, hπz]
    obtain ⟨r, q, hq, hrq⟩ := hker_k p hclr_p
    have hlt : ∃ p' : MvPolynomial σ OL,
        C (i_OL_E (π ^ k')) * P - MvPolynomial.map i_OL_E p' ∈ JE := by
      refine ⟨r, ?_⟩
      have hπ_mem : C (i_OL_E π) * (C (i_OL_E (π ^ k')) * P - MvPolynomial.map i_OL_E r) ∈ JE := by
        have heq : C (i_OL_E π) * (C (i_OL_E (π ^ k')) * P - MvPolynomial.map i_OL_E r) =
            (C (i_OL_E (π ^ k_min)) * P - MvPolynomial.map i_OL_E p) +
            MvPolynomial.map i_OL_E q := by
          have hpq : MvPolynomial.map i_OL_E p - MvPolynomial.map i_OL_E q =
              C (i_OL_E π) * MvPolynomial.map i_OL_E r := by
            simpa [map_sub, map_mul, map_C] using congrArg (MvPolynomial.map i_OL_E) hrq
          rw [hk', pow_succ', map_mul, map_mul, mul_sub]
          linear_combination hpq
        rw [heq]
        exact JE.add_mem hp (Ideal.mem_map_of_mem _ hq)
      -- Cancel `π` using `hker_E`!
      apply hker_E
      have h0 : clrE (C (i_OL_E π) * (C (i_OL_E (π ^ k')) * P - MvPolynomial.map i_OL_E r)) = 0 :=
        hclrE_J _ hπ_mem
      rw [hclrE_smul] at h0
      have hCπ_ne : C (i_OL_E π) ≠ (0 : MvPolynomial τ E) := by
        intro hc0
        exact hπ.ne_zero ((map_eq_zero_iff i_OL_E (hi_L_E.comp hi_OL_L)).mp
          (C_eq_zero.mp hc0))
      exact (mul_eq_zero.mp h0).resolve_left hCπ_ne
    exact Nat.find_min hex_k (by omega : k' < k_min) hlt

end CoefficientDescent

end
end V4UMPA
