import Lib.Shimura.WeakNeron.TorsionPolarization.PrincipalAffine
import Lib.Shimura.WeakNeron.TorsionPolarization.StalkGenerators

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace New.WeakNeron.TorsionPolarization

theorem locallyPrincipal_of_stalk {W : Scheme.{0}} [IsLocallyNoetherian W]
    (G : W.IdealSheafData)
    (hG : ∀ x : W, ∃ t ∈ nonZeroDivisors (W.presheaf.stalk x), stalkIdeal G x = Ideal.span {t}) :
    LocallyPrincipal G := by
  intro x
  obtain ⟨t, htnzd, ht⟩ := hG x
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    W.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let U' : W.affineOpens := ⟨U, hU⟩
  have hx : x ∈ U'.1 := hxU
  rw [stalkIdeal_eq_map G U' x hx] at ht
  have : IsNoetherianRing Γ(W, U) := IsLocallyNoetherian.component_noetherian U'
  let : Algebra Γ(W, U) (W.presheaf.stalk x) := W.presheaf.algebra_section_stalk ⟨x, hx⟩
  have := hU.isLocalization_stalk ⟨x, hx⟩
  have halg : algebraMap Γ(W, U) (W.presheaf.stalk x) = (W.presheaf.germ U x hx).hom := rfl
  rw [Ideal.map] at ht
  obtain ⟨y, ⟨a, haI, rfl⟩, c, hc⟩ := associated_generator_of_span _ t htnzd ht
  have hmap : (G.ideal U').map (algebraMap Γ(W, U) (W.presheaf.stalk x)) =
      Ideal.span {algebraMap Γ(W, U) (W.presheaf.stalk x) a} := by
    rw [halg, Ideal.map, ht, hc, Ideal.span_singleton_mul_left_unit c.isUnit]
  have hnzd : algebraMap Γ(W, U) (W.presheaf.stalk x) a ∈ nonZeroDivisors (W.presheaf.stalk x) := by
    rw [halg, hc]
    exact mul_mem (IsUnit.mem_nonZeroDivisors c.isUnit) htnzd
  obtain ⟨σ, hσP, hT⟩ := spread_generator (hU.primeIdealOf ⟨x, hx⟩).asIdeal (G.ideal U') a haI hmap hnzd
  have := hU.isLocalization_basicOpen σ
  obtain ⟨h1, h2⟩ := hT Γ(W, W.basicOpen σ)
  refine ⟨W.affineBasicOpen (U := U') σ, algebraMap Γ(W, U) Γ(W, W.basicOpen σ) a, ?_, h2, ?_⟩
  · show x ∈ W.basicOpen σ
    rw [W.mem_basicOpen σ x hx]
    exact (IsLocalization.AtPrime.isUnit_to_map_iff (W.presheaf.stalk x)
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal σ).2 hσP
  · rw [← G.map_ideal_basicOpen U' σ]
    exact h1

theorem exists_radical_span_singleton_eq {A : Type} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] {a : A} (ha : a ≠ 0) :
    ∃ t ∈ nonZeroDivisors A, (Ideal.span {a}).radical = Ideal.span {t} := by
  obtain ⟨y, n, hy, hya, hay⟩ := exists_squarefree_dvd_pow_of_ne_zero ha
  refine ⟨y, mem_nonZeroDivisors_of_ne_zero hy.ne_zero, le_antisymm ?_ ?_⟩
  · rw [← (isRadical_iff_span_singleton.1 hy.isRadical).radical]
    exact Ideal.radical_mono (Ideal.span_singleton_le_span_singleton.2 hya)
  · rw [Ideal.span_singleton_le_iff_mem]
    exact ⟨n, Ideal.mem_span_singleton.2 hay⟩

theorem stalkIdeal_vanishingIdeal_compl {X : Scheme.{0}} (U : X.Opens) (x : X)
    (a : X.presheaf.stalk x)
    (h : ∀ q : PrimeSpectrum (X.presheaf.stalk x), X.fromSpecStalk x q ∈ U ↔ a ∉ q.asIdeal) :
    stalkIdeal (Scheme.IdealSheafData.vanishingIdeal U.compl) x = (Ideal.span {a}).radical := by
  obtain ⟨_, ⟨W, hW, rfl⟩, hx, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  rw [stalkIdeal_eq_map _ ⟨W, hW⟩ x hx, Scheme.IdealSheafData.vanishingIdeal_ideal]
  let : Algebra Γ(X, W) (X.presheaf.stalk x) := X.presheaf.algebra_section_stalk ⟨x, hx⟩
  have := hW.isLocalization_stalk ⟨x, hx⟩
  have hcl : IsClosed (X := PrimeSpectrum Γ(X, W)) (hW.fromSpec ⁻¹' (U.compl : Set X)) :=
    U.compl.isClosed.preimage hW.fromSpec.continuous
  generalize hJ : PrimeSpectrum.vanishingIdeal (R := Γ(X, W)) (hW.fromSpec ⁻¹' (U.compl : Set X)) = J
  have hz : PrimeSpectrum.zeroLocus (J : Set Γ(X, W)) = hW.fromSpec ⁻¹' (U.compl : Set X) := by
    rw [← hJ, PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hcl.closure_eq]
    rfl
  have hr : J.radical = J := hJ ▸ (PrimeSpectrum.isRadical_vanishingIdeal _).radical
  change J.map (algebraMap Γ(X, W) (X.presheaf.stalk x)) = _
  rw [← hr, IsLocalization.map_radical (hW.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl,
    ← PrimeSpectrum.zeroLocus_eq_iff]
  ext q
  have e : X.fromSpecStalk x q =
      hW.fromSpec (PrimeSpectrum.comap (algebraMap Γ(X, W) (X.presheaf.stalk x)) q) := by
    rw [← hW.fromSpecStalk_eq_fromSpecStalk hx]
    rfl
  rw [PrimeSpectrum.mem_zeroLocus, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe,
    SetLike.coe_subset_coe, Ideal.map_le_iff_le_comap, Ideal.span_singleton_le_iff_mem,
    ← not_iff_not, ← h, e]
  have := Set.ext_iff.1 hz (PrimeSpectrum.comap (algebraMap Γ(X, W) (X.presheaf.stalk x)) q)
  exact (not_congr this).trans not_not

/-- The reduced closed complement of a nonempty affine open is an effective Cartier
divisor on an integral, separated, locally factorial, locally Noetherian scheme. -/
theorem locallyPrincipal_complement (X : Scheme.{0}) [IsIntegral X] [IsLocallyNoetherian X]
    [X.IsSeparated] (U : X.Opens) (hU : IsAffineOpen U) (hne : (U : Set X).Nonempty)
    (hufd : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)) :
    LocallyPrincipal (Scheme.IdealSheafData.vanishingIdeal U.compl) := by
  have hι : IsAffineHom U.ι :=
    have : IsAffine U := hU
    have : IsAffineHom (U.ι ≫ terminal.from X) := inferInstance
    IsAffineHom.of_comp _ (terminal.from X)
  refine locallyPrincipal_of_stalk _ fun x => ?_
  have := hufd x
  have hn : IsNoetherianRing (X.presheaf.stalk x) := inferInstance
  have hA : IsAffineOpen (X.fromSpecStalk x ⁻¹ᵁ U) := by
    have : IsAffineHom (X.fromSpecStalk x ⁻¹ᵁ U).ι :=
      MorphismProperty.of_isPullback (P := @IsAffineHom)
        (isPullback_morphismRestrict (X.fromSpecStalk x) U) hι
    exact isAffine_of_isAffineHom (X.fromSpecStalk x ⁻¹ᵁ U).ι
  have hg : genericPoint X ∈ Set.range (X.fromSpecStalk x) := by
    rw [Scheme.range_fromSpecStalk]
    exact (genericPoint_spec X).specializes trivial
  obtain ⟨q, hq⟩ := hg
  have hqU : q ∈ X.fromSpecStalk x ⁻¹ᵁ U := by
    change X.fromSpecStalk x q ∈ U
    rw [hq]
    exact ((genericPoint_spec X).mem_open_set_iff U.isOpen).2 (by simpa using hne)
  obtain ⟨a, ha⟩ := @exists_eq_basicOpen_of_isAffineOpen_of_uniqueFactorization (X.presheaf.stalk x) (X.presheaf.stalk x).commRing inferInstance hn (hufd x)
    (X.fromSpecStalk x ⁻¹ᵁ U) hA ⟨q, hqU⟩
  have h : ∀ q : PrimeSpectrum (X.presheaf.stalk x),
      X.fromSpecStalk x q ∈ U ↔ a ∉ q.asIdeal := fun q =>
    iff_of_eq (congrArg (fun V => q ∈ V) ha)
  have ha0 : a ≠ 0 := fun h0 => (h q).1 hqU (h0 ▸ zero_mem _)
  rw [stalkIdeal_vanishingIdeal_compl U x a h]
  exact exists_radical_span_singleton_eq ha0

end New.WeakNeron.TorsionPolarization
