import Lib.General.Algebra.AdicPolynomialApproximation
import Lib.General.Algebra.SmoothAlgebraicApproximation

/-! # Integral specialization into a number field inside a completed local field

The local approximation proof adapts CommonZeroEvaluation/AlgebraicApproximationValued
to its integral-coefficient consumer. The conclusion records membership in the
given valuation ring. -/
noncomputable section
namespace New.LocalModelApproximation

open Polynomial IsDedekindDomain IsLocalRing

/-- Algebraic specialization on a smooth chart preserves the integral values
of a prescribed finite set and avoids the zero locus of a given denominator. -/
theorem approx_integral {F K V R : Type} [Field F] [NumberField F] [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
    [Field K] [Algebra V K] [IsFractionRing V K] [Algebra F K] [CommRing R] [IsDomain R]
    [Algebra F R] [Algebra.Smooth F R] (hT : Finite (ResidueField V))
    (ψ : R →ₐ[F] K) (S : Finset R) (hS : ∀ x ∈ S, ψ x ∈ Set.range (algebraMap V K))
    (g : R) (hg : g ≠ 0) :
    ∃ φ : R →ₐ[F] K, (∀ x, IsAlgebraic F (φ x)) ∧
      (∀ x ∈ S, φ x ∈ Set.range (algebraMap V K)) ∧ φ g ≠ 0 := by
  classical
  set P := IsDiscreteValuationRing.maximalIdeal V with hP
  have hb : (1 : NNReal) < 2 := one_lt_two
  let nK : NormedField K := (P.adicAbv (K := K) hb).toNormedField
  have hnorm : ∀ x : K, ‖x‖ = (WithZeroMulInt.toNNReal (ne_zero_of_lt hb) (P.valuation K x) : ℝ) :=
    fun x => rfl
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective V K)
  have hint : ∀ a : V, ‖algebraMap V K a‖ ≤ 1 := by
    intro a
    rw [hnorm]
    exact_mod_cast (WithZeroMulInt.toNNReal_le_one_iff hb).mpr (P.valuation_le_one (K := K) a)
  have hintlt : ∀ a : V, ‖algebraMap V K a‖ < 1 ↔ a ∈ IsLocalRing.maximalIdeal V := by
    intro a
    rw [hnorm]
    have h := WithZeroMulInt.toNNReal_lt_one_iff (m := P.valuation K (algebraMap V K a)) hb
    rw [P.valuation_lt_one_iff_mem] at h
    exact_mod_cast h
  have hmem : ∀ x : K, ‖x‖ ≤ 1 → ∃ a : V, algebraMap V K a = x := by
    intro x hx
    have hv : P.valuation K x ≤ 1 := by
      rw [hnorm] at hx
      exact (WithZeroMulInt.toNNReal_le_one_iff hb).mp (by exact_mod_cast hx)
    have huniq : ∀ w : HeightOneSpectrum V, w = P := by
      intro w
      ext1
      exact IsLocalRing.eq_maximalIdeal w.isMaximal
    obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K x
      (fun w => by rw [huniq w]; exact hv)
    exact ⟨a, ha⟩
  have hev : ∀ (q : Polynomial V) (a : V),
      Polynomial.eval (algebraMap V K a) (q.map (algebraMap V K)) = algebraMap V K (Polynomial.eval a q) := by
    intro q a
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
  have hH : HenselN K := by
    intro h α hco hα hlt
    obtain ⟨f, rfl⟩ : ∃ f : Polynomial V, f.map (algebraMap V K) = h := by
      have hl : h ∈ Polynomial.lifts (algebraMap V K) :=
        (Polynomial.lifts_iff_coeff_lifts h).mpr (fun k => hmem _ (hco k))
      exact Polynomial.mem_lifts h |>.mp hl
    obtain ⟨a, rfl⟩ := hmem α hα
    rw [Polynomial.derivative_map, hev, hev] at hlt
    rw [Polynomial.derivative_map, hev, hev]
    set y := Polynomial.eval a f
    set d := Polynomial.eval a (Polynomial.derivative f)
    have hd : algebraMap V K d ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hlt
      have := norm_nonneg (algebraMap V K y)
      nlinarith
    have hdpos : 0 < ‖algebraMap V K d‖ ^ 2 := by positivity
    have hq : ‖algebraMap V K y / algebraMap V K d ^ 2‖ < 1 := by
      rwa [norm_div, norm_pow, div_lt_one hdpos]
    obtain ⟨e, he⟩ := hmem _ hq.le
    have hem : e ∈ IsLocalRing.maximalIdeal V := (hintlt e).mp (by rw [he]; exact hq)
    have hy : y = d ^ 2 * e := by
      apply IsFractionRing.injective V K
      rw [map_mul, map_pow, he]
      field_simp
    obtain ⟨β, hβ, c, hc⟩ := exists_root f a e hem hy
    refine ⟨algebraMap V K β, ?_, ?_⟩
    · rw [hev, hβ, map_zero]
    · rw [← map_sub, hc, map_mul, norm_mul, he, norm_div, norm_pow]
      calc ‖algebraMap V K y‖ / ‖algebraMap V K d‖ ^ 2 * ‖algebraMap V K c‖
          ≤ ‖algebraMap V K y‖ / ‖algebraMap V K d‖ ^ 2 * 1 := by
            gcongr
            exact hint c
        _ = _ := mul_one _
  obtain ⟨N, hN0, hNm, hNf⟩ : ∃ N : ℕ, N ≠ 0 ∧ (N : V) ∈ IsLocalRing.maximalIdeal V ∧
      Finite (V ⧸ Ideal.span {(N : V)}) := by
    have : CharP (IsLocalRing.ResidueField V) (ringChar (IsLocalRing.ResidueField V)) :=
      ringChar.charP _
    refine ⟨ringChar (IsLocalRing.ResidueField V),
      CharP.char_ne_zero_of_finite (IsLocalRing.ResidueField V) _, ?_, ?_⟩
    · rw [← IsLocalRing.residue_eq_zero_iff, map_natCast]
      exact ringChar.Nat.cast_ringChar
    · have hne : Ideal.span {((ringChar (IsLocalRing.ResidueField V) : ℕ) : V)} ≠ ⊥ := by
        rw [Ne, Ideal.span_singleton_eq_bot]
        exact Nat.cast_ne_zero.mpr (CharP.char_ne_zero_of_finite (IsLocalRing.ResidueField V) _)
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V
      obtain ⟨k, hk⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hne hϖ
      have : Finite (V ⧸ IsLocalRing.maximalIdeal V) := hT
      have hfin := Ideal.finite_quotient_pow (IsNoetherian.noetherian (IsLocalRing.maximalIdeal V)) k
      rwa [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, ← hk] at hfin
  have hNK : ‖(N : K)‖ < 1 := by
    have := (hintlt (N : V)).mpr hNm
    simpa using this
  have hNne : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  have hdense : Dense {x : K | IsAlgebraic ℤ x} := by
    refine dense_algebraic hH (fun z => ?_) N hN0 hNK (fun α hα => ?_)
    · simpa using hint (z : V)
    · have := hNf
      obtain ⟨m, hm⟩ := exists_monic (V := V) N
      refine ⟨m, fun δ hδ => ?_⟩
      obtain ⟨a, rfl⟩ := hmem α hα
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ hNK
      obtain ⟨Q, hQm, hQd, c, hc⟩ := hm a k
      refine ⟨Q, hQm, hQd, ?_⟩
      rw [Polynomial.aeval_algebraMap_apply, hc, map_mul, norm_mul, map_pow, norm_pow, map_natCast]
      calc ‖(N : K)‖ ^ k * ‖algebraMap V K c‖ ≤ ‖(N : K)‖ ^ k * 1 := by
            gcongr
            exact hint c
        _ < δ := by rw [mul_one]; exact hk
  have hdF : Dense {x : K | IsAlgebraic F x} :=
    hdense.mono (fun x hx => IsAlgebraic.extendScalars (algebraMap ℤ F).injective_int hx)
  obtain ⟨φ, alg, near, nz⟩ := approx_smooth hH hNne hNK hdF ψ S 1 one_pos g hg
  refine ⟨φ,alg,fun x hx ↦ ?_,nz⟩
  obtain ⟨v,hv⟩ := hS x hx
  obtain ⟨u,hu⟩ := hmem (φ x - ψ x) (near x hx).le
  exact ⟨u + v,by rw [map_add,hu,hv,sub_add_cancel]⟩

end New.LocalModelApproximation

namespace ERH.CMReduction

open IsLocalRing

/-- A finite-type domain embedded in a local field admits a specialization
over a number field inside that field. Coefficients integral at the chosen
place remain integral, and a specified generic denominator remains nonzero. -/
theorem exists_integral_local_specialization {F : Type} [Field F] [NumberField F]
    {V Ω : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [IsAdicComplete (maximalIdeal V) V] [CharZero V] [Field Ω] [Algebra V Ω] [IsFractionRing V Ω]
    (finiteResidue : Finite (ResidueField V)) [Algebra F Ω]
    {R : Type} [CommRing R] [IsDomain R] [Algebra F R] [Algebra.FiniteType F R]
    (ψ : R →ₐ[F] Ω) (inj : Function.Injective ψ) (s : Finset R)
    (integral : ∀ x ∈ s, ψ x ∈ Set.range (algebraMap V Ω)) {g : R} (hg : g ≠ 0) :
    ∃ (L : IntermediateField F Ω) (_ : FiniteDimensional F L) (φ : R →ₐ[F] L),
      φ g ≠ 0 ∧ ∀ x ∈ s, (φ x : Ω) ∈ Set.range (algebraMap V Ω) := by
  classical
  have : Algebra.FinitePresentation F R := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.IsSmoothAt F (⊥ : Ideal R) := by
    have : IsLocalization (⊥ : Ideal R).primeCompl (FractionRing R) := by
      rw [Ideal.primeCompl_bot]
      infer_instance
    let e := (IsLocalization.algEquiv (⊥ : Ideal R).primeCompl (FractionRing R)
      (Localization.AtPrime (⊥ : Ideal R))).restrictScalars F
    have : Algebra.EssFiniteType F (FractionRing R) := .comp F R _
    have : Algebra.FormallySmooth F (FractionRing R) := Algebra.FormallySmooth.of_perfectField
    exact Algebra.FormallySmooth.of_equiv e
  obtain ⟨d, hd, sm⟩ := Algebra.IsSmoothAt.exists_notMem_smooth F (⊥ : Ideal R)
  have hd₀ : d ≠ 0 := hd
  let T := Localization.Away d
  have : IsDomain T := Localization.Away.isDomain hd₀
  let i := algebraMap R T
  have unit : IsUnit (ψ d) := isUnit_iff_ne_zero.mpr (fun h ↦ hd₀ (inj (h.trans ψ.map_zero.symm)))
  let j : T →ₐ[F] Ω := IsLocalization.Away.liftAlgHom d unit
  have ji (x : R) : j (i x) = ψ x := IsLocalization.Away.lift_eq d unit x
  have nz : i g ≠ 0 := fun h ↦ hg (inj (by rw [← ji, h, map_zero, map_zero]))
  have integralT (y : T) (hy : y ∈ s.image i) : j y ∈ Set.range (algebraMap V Ω) := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    rw [ji]
    exact integral x hx
  obtain ⟨τ,alg,approx,nonzero⟩ := New.LocalModelApproximation.approx_integral (V := V)
    finiteResidue j (s.image i) integralT (i g) nz
  let f := τ.comp (IsScalarTower.toAlgHom F R T)
  obtain ⟨t, ht⟩ := Algebra.FiniteType.out (R := F) (A := R)
  let L := IntermediateField.adjoin F (f '' (t : Set R))
  have : Finite (f '' (t : Set R)) := (t.finite_toSet.image _).to_subtype
  have fin : FiniteDimensional F L := by
    apply IntermediateField.finiteDimensional_adjoin
    rintro _ ⟨x, _, rfl⟩
    exact (alg (i x)).isIntegral
  have lands (x : R) : f x ∈ L := by
    have h : x ∈ Algebra.adjoin F (t : Set R) := ht ▸ Algebra.mem_top
    induction h using Algebra.adjoin_induction with
    | mem y hy => exact IntermediateField.subset_adjoin F _ ⟨y, hy, rfl⟩
    | algebraMap r => rw [f.commutes]; exact L.algebraMap_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  refine ⟨L, fin, f.codRestrict L.toSubalgebra lands, fun h ↦ nonzero (congrArg Subtype.val h), fun x hx ↦ ?_⟩
  exact approx (i x) (Finset.mem_image_of_mem i hx)

end ERH.CMReduction
