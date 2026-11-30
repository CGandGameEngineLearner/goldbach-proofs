import New.Derivatives.Divisibility.CartierUnmarkedTorsion
import Lib.General.Geometry.PointsOfProperSchemes
import New.Derivatives.Vacuum.EtaleMatchedPoint

/-! # The local length of the special fibre of a marked group kernel -/

noncomputable section

open New AlgebraicGeometry CategoryTheory Module MvPowerSeries NumberField
open AddMonObj AddGrpObj
open scoped Classical

namespace ERH.CMCartierParameters

/-- Distinct translates of a local factor of a finite kernel have disjoint
support. The Chinese remainder theorem bounds their combined length by the
degree of the whole kernel. -/
theorem translated_local_lengths_le {k A B J : Type} [Field k]
    [CommRing A] [Algebra k A] [FiniteDimensional k A]
    [CommRing B] [Algebra k B] [IsLocalRing B] [Fintype J]
    (q : A →ₐ[k] B) (hq : Function.Surjective q) (t : J → A ≃ₐ[k] A)
    (hsep : Function.Injective fun j ↦ (IsLocalRing.maximalIdeal B).comap (q.comp (t j).toAlgHom).toRingHom) :
    FiniteDimensional k B ∧ Fintype.card J * finrank k B ≤ finrank k A := by
  let f (j : J) := q.comp (t j).toAlgHom
  have hs (j) : Function.Surjective (f j) := hq.comp (t j).surjective
  let K (j) := RingHom.ker (f j).toRingHom
  have hc : Pairwise (fun i j ↦ IsCoprime (K i) (K j)) := by
    intro i j hij
    apply Ideal.isCoprime_iff_sup_eq.mpr
    by_contra hn
    obtain ⟨m, hm, hmle⟩ := Ideal.exists_le_maximal _ hn
    have he (a : J) (hle : K a ≤ m) : (IsLocalRing.maximalIdeal B).comap (f a).toRingHom = m := by
      have h := Ideal.comap_map_of_surjective (f a).toRingHom (hs a) m
      rw [← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hle] at h
      have hproper : m.map (f a).toRingHom ≠ ⊤ := by
        intro htop
        rw [htop, Ideal.comap_top] at h
        exact hm.ne_top h.symm
      rwa [IsLocalRing.eq_maximalIdeal ((Ideal.map_eq_top_or_isMaximal_of_surjective
        (f a).toRingHom (hs a) hm).resolve_left hproper)] at h
    exact hij (hsep ((he i (le_sup_left.trans hmle)).trans (he j (le_sup_right.trans hmle)).symm))
  let l : A →ₗ[k] (J → B) := LinearMap.pi (fun j ↦ (f j).toLinearMap)
  have hl : Function.Surjective l := by
    intro x
    choose y hy using fun j ↦ hs j (x j)
    obtain ⟨a, ha⟩ := Ideal.exists_forall_sub_mem_ideal hc y
    refine ⟨a, funext fun j ↦ ?_⟩
    have h : (f j) (a - y j) = 0 := ha j
    change (f j) a = x j
    simpa only [map_sub, sub_eq_zero, hy] using h
  let : FiniteDimensional k B := Module.Finite.of_surjective q.toLinearMap hq
  refine ⟨inferInstance, ?_⟩
  simpa [Module.finrank_pi_fintype] using
    LinearMap.finrank_le_finrank_of_surjective (f := l) hl

variable {k : Type} [Field k] {A C : Over (Spec (.of k))} [AddObj A] [AddObj C]
    {f : A ⟶ C} [IsAdditive f] {S : CommAlgCat k} {ι : specOver k S ⟶ A}

private theorem translations_on_kernel (K : Variety.IsFiniteKernelRing f S ι)
    (z : specOver k k ⟶ A) (hz : z ≫ f = 0) :
    ∃ e : S ≃ₐ[k] S, specOver.map e.toAlgHom ≫ ι = ι + specOver.map (Algebra.ofId k S) ≫ z := by
  let : IsClosedImmersion ι.left := K.isClosedImmersion
  let : Mono ι := Over.mono_of_mono_left ι
  let π := specOver.map (Algebra.ofId k S)
  have lift (y : specOver k k ⟶ A) (hy : y ≫ f = 0) :
      ∃ a : S →ₐ[k] S, specOver.map a ≫ ι = ι + π ≫ y := by
    obtain ⟨v, hv⟩ := K.exists_comp_eq (ι + π ≫ y) (by simp [add_comp, hy, K.comp_eq_zero])
    obtain ⟨a, rfl⟩ := specOver.map_bijective.surjective v
    exact ⟨a, hv⟩
  obtain ⟨a, ha⟩ := lift z hz
  obtain ⟨b, hb⟩ := lift (-z) (by simp [neg_comp, hz])
  have overπ (g : S →ₐ[k] S) : specOver.map g ≫ π = π := by
    rw [show π = specOver.map (Algebra.ofId k S) from rfl, specOver.map_comp]
    congr 1
    exact Subsingleton.elim _ _
  have inv (a b : S →ₐ[k] S) (ha : specOver.map a ≫ ι = ι + π ≫ z)
      (hb : specOver.map b ≫ ι = ι - π ≫ z) : a.comp b = AlgHom.id k S ∧ b.comp a = AlgHom.id k S := by
    constructor <;> apply specOver.map_bijective.injective <;> apply (cancel_mono ι).mp
    · rw [← specOver.map_comp, specOver.map_id, Category.id_comp, Category.assoc, hb,
        comp_sub, ha, ← Category.assoc, overπ, add_sub_cancel_right]
    · rw [← specOver.map_comp, specOver.map_id, Category.id_comp, Category.assoc, ha,
        comp_add, hb, ← Category.assoc, overπ, sub_add_cancel]
  have hi := inv a b ha (by simpa [sub_eq_add_neg, comp_neg] using hb)
  exact ⟨AlgEquiv.ofAlgHom a b hi.1 hi.2, ha⟩

/-- At each distinct rational kernel point, translation produces a copy of
the same local algebra. The full kernel degree pays for every copy. -/
theorem local_length_le_of_kernel_points (K : Variety.IsFiniteKernelRing f S ι)
    {B J : Type} [CommRing B] [Algebra k B] [IsLocalRing B] [Fintype J]
    (q : S →ₐ[k] B) (hq : Function.Surjective q) (ε : B →ₐ[k] k)
    (y : J → (specOver k k ⟶ A)) (hy : Function.Injective y) (hk : ∀ j, y j ≫ f = 0) :
    FiniteDimensional k B ∧ Fintype.card J * finrank k B ≤ finrank k S := by
  let : FiniteDimensional k S := K.finite
  choose t ht using fun j ↦ translations_on_kernel K (y j) (hk j)
  apply translated_local_lengths_le q hq t
  intro i j hij
  let φ (j : J) := (ε.comp q).comp (t j).toAlgHom
  have heps : RingHom.ker ε.toRingHom = IsLocalRing.maximalIdeal B :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ (fun a ↦ ⟨algebraMap k B a, ε.commutes a⟩))
  have heq : RingHom.ker (φ i).toRingHom = RingHom.ker (φ j).toRingHom := by
    change (RingHom.ker ε.toRingHom).comap (q.comp (t i).toAlgHom).toRingHom =
      (RingHom.ker ε.toRingHom).comap (q.comp (t j).toAlgHom).toRingHom
    rwa [heps]
  have he : φ i = φ j := by
    ext a
    have h : a - algebraMap k S ((φ i) a) ∈ RingHom.ker (φ i).toRingHom := by simp [RingHom.mem_ker]
    rw [heq] at h
    exact (by simpa only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
      AlgHom.commutes, Algebra.algebraMap_self_apply, sub_eq_zero] using h : (φ j) a = (φ i) a).symm
  let b := ε.comp q
  have hπ : specOver.map b ≫ specOver.map (Algebra.ofId k S) = 𝟙 _ := by
    rw [specOver.map_comp, ← specOver.map_id]
    congr 1
    exact Subsingleton.elim _ _
  have hpoint (j) : specOver.map (φ j) ≫ ι = (specOver.map b ≫ ι) + y j := by
    rw [show φ j = b.comp (t j).toAlgHom from rfl, ← specOver.map_comp, Category.assoc, ht,
      comp_add, ← Category.assoc, hπ, Category.id_comp]
  apply hy
  apply add_left_cancel (a := specOver.map b ≫ ι)
  rw [← hpoint, ← hpoint, he]

private abbrev boxIndex {I : Type} [Fintype I] (n : I → ℕ) (u : (i : I) → Fin (n i)) : I →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i ↦ (u i).val)

/-- A ring map killing the coordinate powers factors, on elements, through
the finite box of surviving monomials. No continuity of the map is required. -/
private theorem map_eq_sum_box {I k B : Type} [Fintype I] [Field k] [CommRing B]
    (π : MvPowerSeries I k →+* B) (n : I → ℕ) (hn : ∀ i, π (X i) ^ n i = 0)
    (f : MvPowerSeries I k) : π f = ∑ u, π (monomial (boxIndex n u) (coeff (boxIndex n u) f)) := by
  classical
  let clip (s : Finset I) (f : MvPowerSeries I k) : MvPowerSeries I k :=
    fun d ↦ if ∀ i ∈ s, d i < n i then coeff d f else 0
  have hc (s : Finset I) (f : MvPowerSeries I k) (d : I →₀ ℕ) :
      coeff d (clip s f) = (if ∀ i ∈ s, d i < n i then coeff d f else 0) := rfl
  have hclip (s : Finset I) (f : MvPowerSeries I k) : π (clip s f) = π f := by
    induction s using Finset.induction_on with
    | empty => congr 1; ext d; simp [hc]
    | @insert i s hi ih =>
      have hdiv : X i ^ n i ∣ clip s f - clip (insert i s) f := by
        apply X_pow_dvd_iff.mpr
        intro d hd
        rw [map_sub, hc, hc]; simp [hd]
      obtain ⟨g, hg⟩ := hdiv
      have he := congrArg π hg
      rw [map_sub, map_mul, map_pow, hn, zero_mul, sub_eq_zero] at he
      exact he.symm.trans ih
  let D := (i : I) → Fin (n i)
  let e := boxIndex n
  have he : Function.Injective e := by
    intro u v huv
    funext i
    exact Fin.ext (congrArg (fun d : I →₀ ℕ ↦ d i) huv)
  have hbox : clip Finset.univ f = ∑ u : D, monomial (e u) (coeff (e u) f) := by
    ext d
    simp only [map_sum, coeff_monomial]
    by_cases h : ∀ i, d i < n i
    · let u : D := fun i ↦ ⟨d i, h i⟩
      have hu : e u = d := Finsupp.ext (fun _ ↦ rfl)
      rw [Finset.sum_eq_single u]
      · simp [hc, h, hu]
      · intro v _ hv
        exact ite_eq_right (fun hd ↦ hv (he (hd.symm.trans hu.symm)))
      · simp
    · have no (u : D) : d ≠ e u := fun h' ↦ h (h' ▸ fun i ↦ (u i).isLt)
      simp [hc, h, no]
  rw [← hclip Finset.univ, hbox, map_sum]

/-- A map from a finite algebra to a quotient of the formal chart is onto
as soon as its image contains the finitely many coordinate functions. -/
theorem surjective_of_chart_variables {I A : Type} [Fintype I] [CommRing A] [Algebra k A]
    [FiniteDimensional k A] (J : Ideal (MvPowerSeries I k)) (q : A →ₐ[k] (MvPowerSeries I k ⧸ J))
    (hx : ∀ i, Ideal.Quotient.mk J (X i) ∈ q.range) : Function.Surjective q := by
  classical
  let π := Ideal.Quotient.mk J
  have hn (i : I) : IsNilpotent (π (X i)) := by
    obtain ⟨a, ha⟩ := hx i
    let : IsArtinianRing A := isArtinian_of_tower k inferInstance
    obtain ⟨n, b, hb⟩ := IsArtinian.exists_pow_succ_smul_dvd a (1 : A)
    simp only [smul_eq_mul, mul_one, pow_succ, mul_assoc] at hb
    have he := congrArg q hb
    change q (a ^ n * (a * b)) = q (a ^ n) at he
    simp only [map_mul, map_pow] at he
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (q b)
    have hu : IsUnit (1 - π (X i) * q b) := by
      rw [← hg]
      simpa only [map_sub, map_one, map_mul] using
        (MvPowerSeries.isUnit_iff_constantCoeff.mpr (by simp) : IsUnit (1 - X i * g)).map π
    refine ⟨n, hu.mul_right_cancel ?_⟩
    rw [zero_mul, mul_sub, mul_one, sub_eq_zero]
    change q a = π (X i) at ha
    rw [← ha]
    exact he.symm
  choose n hn using hn
  intro y
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  change π f ∈ q.range
  rw [map_eq_sum_box π n hn f]
  apply Subalgebra.sum_mem
  intro u _
  rw [monomial_eq', map_mul, map_finsuppProd]
  apply q.range.mul_mem (q.range.algebraMap_mem _)
  exact Subalgebra.prod_mem _ (fun i _ ↦ by simpa only [map_pow] using q.range.pow_mem (hx i) (boxIndex n u i))

/-- A regular function evaluated on a local test ring through a finite
kernel algebra already has its value in the image of that algebra. -/
theorem regular_value_mem_range {S B : CommRingCat} [IsArtinianRing S] [IsLocalRing B]
    {Y : Scheme} {V : Y.Opens} (j : Spec S ⟶ Y) (q : S ⟶ B)
    (h : LandsIn (Spec.map q ≫ j) V) {g : PointFn Y} (hg : g.IsRegularOn V) :
    g _ (Spec.map q ≫ j) ∈ Set.range q.hom := by
  let W := j ⁻¹ᵁ V
  let x : PrimeSpectrum S := PrimeSpectrum.comap q.hom (IsLocalRing.closedPoint B)
  have hx : x ∈ W := landsIn_iff_mem.mp h
  obtain ⟨_, ⟨a, rfl⟩, ha, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx W.isOpen
  have hunit : IsUnit (q.hom a) := by
    change q.hom a ∉ IsLocalRing.maximalIdeal B at ha
    simpa [IsLocalRing.mem_maximalIdeal] using ha
  let T := Localization.Away a
  let ρ := algebraMap S T
  let ψ : T →+* B := IsLocalization.Away.lift a hunit
  have hρ : LandsIn (specMap ρ ≫ j) V := by
    intro w _
    apply hsub
    change ρ a ∉ w.asIdeal
    exact fun h ↦ w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h (IsLocalization.Away.algebraMap_isUnit a))
  have hcomp : Spec.map q ≫ j = specMap ψ ≫ specMap ρ ≫ j := by
    rw [← Category.assoc, ← Spec.map_comp]
    congr 2
    exact CommRingCat.hom_ext (IsLocalization.Away.lift_comp a hunit).symm
  rw [hcomp]
  let ψ' : CommRingCat.of T ⟶ B := CommRingCat.ofHom ψ
  rw [show g B (specMap ψ ≫ specMap ρ ≫ j) = ψ (g _ (specMap ρ ≫ j)) from hg ψ' _ hρ]
  obtain ⟨b, hb⟩ := IsArtinianRing.localization_surjective (Submonoid.powers a) T (g _ (specMap ρ ≫ j))
  exact ⟨b, by rw [← hb]; exact (IsLocalization.Away.lift_eq a hunit b).symm⟩

omit [AddObj A] [IsAdditive f] in
/-- A local formal section killed by the group map induces a surjection from
the finite kernel algebra if its centered regular coordinates are the
formal variables. This only uses the universal property of the kernel. -/
theorem exists_kernel_chart_quotient (K : Variety.IsFiniteKernelRing f S ι)
    {I : Type} [Fintype I] (J : Ideal (MvPowerSeries I k)) [IsLocalRing (MvPowerSeries I k ⧸ J)]
    (y : specOver k (MvPowerSeries I k ⧸ J) ⟶ A) (hy : y ≫ f = 0)
    {V : A.left.Opens} (hV : LandsIn y.left V) (g : I → PointFn A.left)
    (hg : ∀ i, (g i).IsRegularOn V) (c : I → k)
    (hcoord : ∀ i, g i _ y.left = algebraMap k _ (c i) + Ideal.Quotient.mk J (X i)) :
    ∃ q : S →ₐ[k] (MvPowerSeries I k ⧸ J), specOver.map q ≫ ι = y ∧ Function.Surjective q := by
  let : FiniteDimensional k S := K.finite
  let : IsArtinianRing S := isArtinian_of_tower k inferInstance
  obtain ⟨u, hu⟩ := K.exists_comp_eq y hy
  obtain ⟨q, rfl⟩ := specOver.map_bijective.surjective u
  refine ⟨q, hu, surjective_of_chart_variables J q (fun i ↦ ?_)⟩
  have h := congrArg CommaMorphism.left hu
  change specMap q.toRingHom ≫ ι.left = y.left at h
  have hr := regular_value_mem_range ι.left (CommRingCat.ofHom q.toRingHom) (h.symm ▸ hV) (hg i)
  change g i _ (specMap q.toRingHom ≫ ι.left) ∈ q.range at hr
  rw [h, hcoord] at hr
  simpa using q.range.sub_mem hr (q.range.algebraMap_mem (c i))

/-- Modulo its coordinate ideal, substitution by a centered formal map
is the constant point. -/
private theorem quotient_subst_of_generators {I : Type} [Fintype I] (F : I → MvPowerSeries I k)
    (hF : ∀ i, constantCoeff (F i) = 0) :
    let J := Ideal.span (Set.range F)
    let c : MvPowerSeries I k →ₐ[k] k := { toRingHom := constantCoeff, commutes' _ := rfl }
    (Ideal.Quotient.mkₐ k J).comp (substAlgHom (hasSubst_of_constantCoeff_zero hF)) =
      (Algebra.ofId k _).comp c := by
  classical
  let J := Ideal.span (Set.range F)
  let π := (Ideal.Quotient.mkₐ k J).comp (substAlgHom (hasSubst_of_constantCoeff_zero hF))
  have hx (i : I) : π (X i) = 0 := by
    rw [show π (X i) = (Ideal.Quotient.mk J) ((substAlgHom (hasSubst_of_constantCoeff_zero hF)) (X i)) from rfl, substAlgHom_apply, subst_X (hasSubst_of_constantCoeff_zero hF), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨i, rfl⟩
  ext1 f
  change π.toRingHom f = algebraMap k _ (constantCoeff f)
  rw [map_eq_sum_box π.toRingHom (fun _ ↦ 1) (fun i ↦ by simpa using hx i) f]
  have he (u : I → Fin 1) : boxIndex (fun _ ↦ 1) u = 0 := by
    ext i
    change (u i).val = 0
    exact congrArg Fin.val (Fin.eq_zero (u i))
  simp only [he, coeff_zero_eq_constantCoeff_apply]
  change ∑ _ : I → Fin 1, π (algebraMap k _ (constantCoeff f)) = _
  simp

/-- Evaluation of formal coordinates at the identity. -/
abbrev originMap (I k : Type) [Field k] : MvPowerSeries I k →ₐ[k] k :=
  { toRingHom := constantCoeff, commutes' _ := rfl }

private theorem subst_mem_coordinateIdeal {I : Type} [Fintype I] {F : I → MvPowerSeries I k}
    (hF : ∀ i, constantCoeff (F i) = 0) {g : MvPowerSeries I k} (hg : constantCoeff g = 0) :
    g.subst F ∈ Ideal.span (Set.range F) := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have h := DFunLike.congr_fun (quotient_subst_of_generators F hF) g
  simpa only [AlgHom.comp_apply, substAlgHom_apply, Ideal.Quotient.mkₐ_eq_mk, Algebra.ofId_apply,
    show (originMap I k) g = 0 from hg, map_zero] using h

/-- An invertible formal change of the coordinates in the target preserves
the ideal generated by a pointed map's coordinate series. -/
private theorem span_postcompose_eq {I : Type} [Fintype I]
    (F U V : I → MvPowerSeries I k)
    (hF : ∀ i, constantCoeff (F i) = 0) (hU : ∀ i, constantCoeff (U i) = 0)
    (hV : ∀ i, constantCoeff (V i) = 0) (hVU : ∀ i, (V i).subst U = X i) :
    Ideal.span (Set.range fun i ↦ (U i).subst F) = Ideal.span (Set.range F) := by
  apply le_antisymm
  · exact Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact subst_mem_coordinateIdeal hF (hU i))
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have he := subst_mem_coordinateIdeal (fun j ↦ (New.MarkedFrame.constantCoeff_subst_centered hF _).trans (hU j)) (hV i)
    rwa [← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hU) (hasSubst_of_constantCoeff_zero hF),
      hVU, subst_X (hasSubst_of_constantCoeff_zero hF)] at he

/-- The local kernel algebras in two formally isomorphic coordinate systems
are isomorphic. All four maps are over the residue field. -/
def kernelQuotientChange {I : Type} [Fintype I]
    (F G U V : I → MvPowerSeries I k)
    (hF : ∀ i, constantCoeff (F i) = 0) (hU : ∀ i, constantCoeff (U i) = 0)
    (hV : ∀ i, constantCoeff (V i) = 0) (hUV : ∀ i, (U i).subst V = X i)
    (hVU : ∀ i, (V i).subst U = X i)
    (comm : ∀ i, (U i).subst (fun j ↦ (F j).subst V) = G i) :
    (MvPowerSeries I k ⧸ Ideal.span (Set.range F)) ≃ₐ[k]
    (MvPowerSeries I k ⧸ Ideal.span (Set.range G)) := by
  let sub (T : I → MvPowerSeries I k) (hT : ∀ i, constantCoeff (T i) = 0) :
      MvPowerSeries I k →ₐ[k] MvPowerSeries I k :=
    substAlgHom (hasSubst_of_constantCoeff_zero hT)
  have inv {T W : I → MvPowerSeries I k} (hT : ∀ i, constantCoeff (T i) = 0)
      (hW : ∀ i, constantCoeff (W i) = 0) (eq : ∀ i, (T i).subst W = X i) :
      (sub W hW).comp (sub T hT) = AlgHom.id k _ := by
    ext1 g
    simp only [sub, AlgHom.comp_apply, AlgHom.id_apply, substAlgHom_apply]
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hT) (hasSubst_of_constantCoeff_zero hW),
      funext eq, subst_self, id_eq]
  let e := AlgEquiv.ofAlgHom (sub V hV) (sub U hU) (inv hU hV hUV) (inv hV hU hVU)
  apply Ideal.quotientEquivAlg _ _ e
  rw [Ideal.map_span, ← Set.range_comp, ← funext comm]
  have eff (i : I) : e (F i) = (F i).subst V :=
    substAlgHom_apply (hasSubst_of_constantCoeff_zero hV) _
  change Ideal.span _ = Ideal.span (Set.range fun i ↦ e (F i))
  simp only [eff]
  exact span_postcompose_eq _ U V (fun j ↦ (New.MarkedFrame.constantCoeff_subst_centered hV _).trans (hF j)) hU hV hVU

/-- On a smooth special fibre the quotient by the formal group-map equations
is a quotient of the finite kernel algebra. The proof constructs the
kernel-valued point from the universal étale point and its actual coordinates. -/
theorem quotient_of_etale_kernel_law {I : Type} [Fintype I] {A : Over (Spec (.of k))} [AddObj A]
    (f : A ⟶ A) [IsAdditive f] {S : CommAlgCat k} {ι : specOver k S ⟶ A}
    (K : Variety.IsFiniteKernelRing f S ι) {V : A.left.Opens} (hV : IsAffineOpen V)
    {z : I → Γ(A.left, V)} (hz : IsEtaleChart A.hom V z)
    (y : specOver k (MvPowerSeries I k) ⟶ A) (hyV : LandsIn y.left V)
    (hy0 : specOver.map (originMap I k) ≫ y = 0)
    (c : I → k) (hy : ∀ i, PointFn.ofSection (z i) _ y.left = MvPowerSeries.C (c i) + X i)
    (F : I → MvPowerSeries I k) (hF : ∀ i, constantCoeff (F i) = 0)
    (hfy : ∀ i, PointFn.ofSection (z i) _ (y ≫ f).left = MvPowerSeries.C (c i) + F i) :
    ∃ q : S →ₐ[k] (MvPowerSeries I k ⧸ Ideal.span (Set.range F)), Function.Surjective q := by
  let J := Ideal.span (Set.range F)
  let π := Ideal.Quotient.mkₐ k J
  let ε := originMap I k
  let T : MvPowerSeries I k →ₐ[k] MvPowerSeries I k := substAlgHom (hasSubst_of_constantCoeff_zero hF)
  have hcT : ε.comp T = ε := by
    ext1 g
    change constantCoeff ((substAlgHom (hasSubst_of_constantCoeff_zero hF)) g) = constantCoeff g
    rw [substAlgHom_apply, New.MarkedFrame.constantCoeff_subst_centered hF]
  have base (u : specOver k (MvPowerSeries I k) ⟶ A) : u.left ≫ A.hom = specMap MvPowerSeries.C := u.w
  have hzero : specMap ε.toRingHom ≫ (y ≫ f).left = (0 : specOver k k ⟶ A).left := by
    change (specOver.map ε ≫ y ≫ f).left = _
    rw [← Category.assoc, hy0, zero_comp]
  have hfV : LandsIn (y ≫ f).left V := New.MarkedFrame.landsIn_of_constantCoeff (hzero ▸
    (show LandsIn (0 : specOver k k ⟶ A).left V by
      rw [← hy0]; exact hyV.comp _))
  have h₀V : LandsIn (0 : specOver k k ⟶ A).left V := hy0 ▸ hyV.comp (specOver.map ε).left
  have hconst (i : I) : constantCoeff (MvPowerSeries.C (c i) + F i) =
      PointFn.ofSection (z i) _ (0 : specOver k k ⟶ A).left := by
    rw [← hfy, ← hzero]
    exact (PointFn.isRegularOn_ofSection (z i) (CommRingCat.ofHom ε.toRingHom) _ hfV).symm
  obtain ⟨_, _, huniq⟩ := existsUnique_formalPoint_of_coords hV hz (b := 𝟙 (CommRingCat.of k))
    (show (0 : specOver k k ⟶ A).left ≫ A.hom = Spec.map (𝟙 _) by simp)
    h₀V _ hconst
  have hcomp : specOver.map T ≫ y = y ≫ f := by
    apply Over.OverMorphism.ext
    apply (huniq _ ⟨by simpa using base (specOver.map T ≫ y), hyV.comp _, ?_, ?_⟩).trans
      (huniq _ ⟨by simpa using base (y ≫ f), hfV, hfy, hzero⟩).symm
    · intro i
      change PointFn.ofSection (z i) _ (specMap T.toRingHom ≫ y.left) = _
      rw [PointFn.isRegularOn_ofSection (z i) (CommRingCat.ofHom T.toRingHom) _ hyV, hy]
      change T (MvPowerSeries.C (c i) + X i) = _
      simp only [map_add, T, substAlgHom_apply, subst_C, subst_X (hasSubst_of_constantCoeff_zero hF)]
    · change (specOver.map ε ≫ specOver.map T ≫ y).left = _
      rw [← Category.assoc, specOver.map_comp, hcT, hy0]
  let b := specOver.map π ≫ y
  have hb : b ≫ f = 0 := by
    rw [show b = specOver.map π ≫ y from rfl, Category.assoc, ← hcomp,
      ← Category.assoc, specOver.map_comp, quotient_subst_of_generators F hF,
      ← specOver.map_comp, Category.assoc, hy0, comp_zero]
  let ev : (MvPowerSeries I k ⧸ J) →ₐ[k] k := Ideal.Quotient.liftₐ J ε (by
    change J ≤ RingHom.ker ε.toRingHom
    exact Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hF i))
  let : Nontrivial (MvPowerSeries I k ⧸ J) := ev.toRingHom.domain_nontrivial
  let : IsLocalRing (MvPowerSeries I k ⧸ J) := IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  obtain ⟨q, _, hq⟩ := exists_kernel_chart_quotient K J b hb (hyV.comp _)
    (fun i ↦ PointFn.ofSection (z i)) (fun i ↦ PointFn.isRegularOn_ofSection _) c (by
      intro i
      change PointFn.ofSection (z i) _ (specMap π.toRingHom ≫ y.left) = _
      rw [PointFn.isRegularOn_ofSection (z i) (CommRingCat.ofHom π.toRingHom) _ hyV, hy]
      exact map_add π _ _)
  exact ⟨q, hq⟩

section MarkedPrime

variable {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] {E : Type} [Field E] [CMType E]

local notation "κ" => IsLocalRing.ResidueField (valRingCp p)

variable {I : Type}

/-- The length of the connected marked chart is bounded using the total
special-fibre degree and its geometric étale points. The coordinate equations
are read on the unique formal point of the actual special fibre. -/
theorem formalKernelDegree_of_specialFibre [Fintype I]
    {A₀ : Over (Spec (.of κ))} [AddObj A₀]
    {S₀ : CommAlgCat κ} {i₀ : specOver κ S₀ ⟶ A₀}
    (K : Variety.IsFiniteKernelRing (p • 𝟙 A₀) S₀ i₀)
    {V : A₀.left.Opens} (hV : IsAffineOpen V) {z : I → Γ(A₀.left, V)}
    (hz : IsEtaleChart A₀.hom V z) (h₀ : LandsIn (0 : specOver κ κ ⟶ A₀).left V)
    (L : I → MvPowerSeries I (valRingCp p))
    (hread : ∀ v : specOver κ (MvPowerSeries I κ) ⟶ A₀, specOver.map (originMap I κ) ≫ v = 0 →
      LandsIn v.left V → (∀ i, PointFn.ofSection (z i) _ v.left =
        MvPowerSeries.C (PointFn.ofSection (z i) _ (0 : specOver κ κ ⟶ A₀).left) + X i) →
      ∀ i, PointFn.ofSection (z i) _ (p • v).left =
        MvPowerSeries.C (PointFn.ofSection (z i) _ (0 : specOver κ κ ⟶ A₀).left) + (L i).map (IsLocalRing.residue _))
    (hdegree : finrank κ S₀ ≤ p ^ finrank ℚ E)
    {J : Type} [Fintype J] (y : J → (specOver κ κ ⟶ A₀))
    (hy : Function.Injective y) (hkill : ∀ j, y j ≫ (p • 𝟙 A₀) = 0)
    (hcard : p ^ (finrank ℚ E - markedOrbitHeight E p) ≤ Fintype.card J) :
    let H := Ideal.span (Set.range fun i ↦ (L i).map (IsLocalRing.residue (valRingCp p)))
    FiniteDimensional κ (MvPowerSeries I κ ⧸ H) ∧
      finrank κ (MvPowerSeries I κ ⧸ H) ≤ p ^ markedOrbitHeight E p := by
  let Z := (0 : specOver κ κ ⟶ A₀).left
  let c (i : I) := PointFn.ofSection (z i) _ Z
  let F (i : I) := (L i).map (IsLocalRing.residue _)
  obtain ⟨v, ⟨hbase, hvV, hcoord, hzero⟩, -⟩ := existsUnique_formalPoint hV hz
    (b := 𝟙 (CommRingCat.of κ)) (show Z ≫ A₀.hom = Spec.map (𝟙 _) by simp [Z]) h₀
  let x : specOver κ (MvPowerSeries I κ) ⟶ A₀ := Over.homMk v (by
    rw [hbase, Category.id_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl)))
  let ε := originMap I κ
  have hx0 : specOver.map ε ≫ x = 0 := Over.OverMorphism.ext hzero
  let f := p • 𝟙 A₀
  have : IsAdditive f := isAdditive_of_universal (by simp [f, comp_nsmul])
  have hfx : x ≫ f = p • x := by simp [f, comp_nsmul]
  have hr := hread x hx0 hvV hcoord
  have hreg : LandsIn (x ≫ f).left V := by
    apply New.MarkedFrame.landsIn_of_constantCoeff
    change LandsIn (specOver.map ε ≫ x ≫ f).left V
    rwa [← Category.assoc, hx0, zero_comp]
  have hF (i) : constantCoeff (F i) = 0 := by
    have h := PointFn.isRegularOn_ofSection (z i) (CommRingCat.ofHom ε.toRingHom) (x ≫ f).left hreg
    change PointFn.ofSection (z i) _ (specOver.map ε ≫ x ≫ f).left =
      constantCoeff (PointFn.ofSection (z i) _ (x ≫ f).left) at h
    rw [← Category.assoc, hx0, zero_comp, hfx, hr, map_add, constantCoeff_C] at h
    exact (add_eq_left.mp h.symm)
  obtain ⟨q, hq⟩ := quotient_of_etale_kernel_law f K hV hz x hvV hx0 c hcoord F hF (hfx.symm ▸ hr)
  let H := Ideal.span (Set.range F)
  let aug : (MvPowerSeries I κ ⧸ H) →ₐ[κ] κ := Ideal.Quotient.liftₐ H ε (by
    change H ≤ RingHom.ker ε.toRingHom
    exact Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hF i))
  let : Nontrivial (MvPowerSeries I κ ⧸ H) := aug.toRingHom.domain_nontrivial
  let : IsLocalRing (MvPowerSeries I κ ⧸ H) := IsLocalRing.of_surjective' (Ideal.Quotient.mk H) Ideal.Quotient.mk_surjective
  obtain ⟨hf, he⟩ := local_length_le_of_kernel_points (f := f) K q hq aug y hy hkill
  refine ⟨hf, Nat.le_of_mul_le_mul_left (c := p ^ (finrank ℚ E - markedOrbitHeight E p)) ?_ (pow_pos hp.out.pos _)⟩
  rw [← pow_add, Nat.sub_add_cancel (markedOrbitHeight_le E p)]
  exact (Nat.mul_le_mul_right _ hcard).trans (he.trans hdegree)

end MarkedPrime

end ERH.CMCartierParameters
