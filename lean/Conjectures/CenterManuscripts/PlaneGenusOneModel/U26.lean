import Conjectures.CenterManuscripts.PlaneGenusOneModel.U27

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs (commit b9e3e81b17),
original module: Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent_Descent.
-/
noncomputable section

namespace Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent

open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField
open Conjectures.CenterManuscripts.PlaneHighAux
open scoped Polynomial.Bivariate nonZeroDivisors

section GenusOneOverK

lemma poly_eq_sparse (l : Code) : poly l = sparse l := rfl

lemma aeval_map_int_eq {M : Type*} [CommRing M] [Algebra ℤ M] [Algebra K M]
    (w : Fin 2 → M) (l : Code) :
    MvPolynomial.aeval w (MvPolynomial.map (Int.castRingHom K) (poly l)) =
      MvPolynomial.aeval w (poly l) := by
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.eval₂Hom_map_hom, MvPolynomial.aeval_eq_eval₂Hom,
    Subsingleton.elim ((algebraMap K M).comp (Int.castRingHom K)) (algebraMap ℤ M)]

theorem exists_elliptic_iso_over_K {l : Code} (h1 : one l) :
    let p : PlaneRing K := MvPolynomial.map (Int.castRingHom K) (poly l)
    let I : Ideal (PlaneRing K) := Ideal.span {p}
    ∃ (a₀ b₀ : K), (shortCurve a₀ b₀).IsElliptic ∧
      Nonempty (FractionRing (PlaneRing K ⧸ I) ≃ₐ[K] (shortCurve a₀ b₀).toAffine.FunctionField) := by
  let p : PlaneRing K := MvPolynomial.map (Int.castRingHom K) (poly l)
  have hp : Irreducible p := h1.1
  let I : Ideal (PlaneRing K) := Ideal.span {p}
  have hIp : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime
  have hI0 : I ≠ ⊥ := fun h => hp.ne_zero (Ideal.span_singleton_eq_bot.mp h)
  let A := PlaneRing K ⧸ I
  let F_K := FractionRing A
  have hn : ¬ obstructionCert K F_K := by
    intro hc
    apply h1.2.1
    refine ⟨hp, ?_⟩
    have hpos : PlaneHighAux.positive l := ⟨I, hIp, hI0, rfl, hc⟩
    exact positive_sound hpos
  let g : PlaneRing K →ₐ[K] F_K :=
    (IsScalarTower.toAlgHom K A F_K).comp (Ideal.Quotient.mkₐ K I)
  let v : Fin 2 → F_K := fun i => g (MvPolynomial.X i)
  have hv : MvPolynomial.aeval v = g := by ext i; simp [v]
  have hker : RingHom.ker (MvPolynomial.aeval (R := K) v) = Ideal.span {p} := by
    rw [hv]
    ext a
    rw [RingHom.mem_ker]
    change algebraMap A F_K (Ideal.Quotient.mk I a) = 0 ↔ a ∈ I
    rw [map_eq_zero_iff _ (IsFractionRing.injective A F_K), Ideal.Quotient.eq_zero_iff_mem]
  have hgen : ∀ L : IntermediateField K F_K, (∀ i, v i ∈ L) → L = ⊤ := by
    intro L hl
    have ha (a : A) : algebraMap A F_K a ∈ L := by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
      change g r ∈ L
      induction r using MvPolynomial.induction_on with
      | C c =>
        rw [← hv, MvPolynomial.aeval_C]
        exact L.algebraMap_mem c
      | add r₁ r₂ h₁ h₂ => rw [map_add]; exact L.add_mem h₁ h₂
      | mul_X r i h => rw [map_mul]; exact L.mul_mem h (hl i)
    apply top_unique
    intro x _
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective A x
    exact L.div_mem (ha a) (ha b)
  obtain ⟨i, hi⟩ := variable_transcendental p hp v hker
  have hpv : MvPolynomial.aeval v p = 0 := by
    change p ∈ RingHom.ker (MvPolynomial.aeval (R := K) v)
    rw [hker]
    exact Ideal.subset_span rfl
  have hdep : ¬ AlgebraicIndependent K v := fun h =>
    hp.ne_zero ((algebraicIndependent_iff_injective_aeval.mp h) (hpv.trans (map_zero _).symm))
  have hfin : FiniteDimensional K⟮v i⟯ F_K := finite_of_generators v hdep hgen i hi
  have hd : dimensionOne K F_K := dim_of_finite hi
  obtain ⟨P⟩ := pole_exists hd hi
  have hg : ¬ ∃ x : F_K, P.leading 0 x := by
    rintro ⟨x, hx⟩
    have ht := P.generates_one hd hx K⟮x⟯ (mem_adjoin_simple_self K x)
    let e : RatFunc K ≃ₐ[K] F_K :=
      (RatFunc.algEquivOfTranscendental x (P.leading_transcendental hx)).trans
        ((IntermediateField.equivOfEq ht).trans IntermediateField.topEquiv)
    apply h1.2.2
    refine ⟨e.symm (v 0), e.symm (v 1), ?_, ?_⟩
    · apply e.injective
      rw [map_zero, ← aeval_map_int_eq]
      have hvec : (fun j : Fin 2 => e (![e.symm (v 0), e.symm (v 1)] j)) = v := by
        funext j
        fin_cases j <;> simp
      have hcomp : MvPolynomial.aeval (R := K) (fun j : Fin 2 => e (![e.symm (v 0), e.symm (v 1)] j)) =
          e.toAlgHom.comp (MvPolynomial.aeval ![e.symm (v 0), e.symm (v 1)]) := by
        ext j; simp
      change e.toAlgHom (MvPolynomial.aeval ![e.symm (v 0), e.symm (v 1)] p) = 0
      rw [← AlgHom.comp_apply, ← hcomp, hvec]
      exact hpv
    · rintro ⟨h0, h1'⟩
      have htr : Transcendental K (e.symm (v i)) := fun ha =>
        hi ((isAlgebraic_algHom_iff e.symm.toAlgHom e.symm.injective).mp ha)
      fin_cases i
      · exact htr h0
      · exact htr h1'
  obtain ⟨x, y, hx, hy⟩ := (P.pole_cases hn).resolve_left hg
  obtain ⟨u, w, a₀, b₀, hu, hw, he⟩ := P.short_model hg hx hy
  have hell : (shortCurve a₀ b₀).IsElliptic := P.smooth hg hu hw he
  have hgen2 := P.generates_two hd hg hu hw
  let E₀ := (shortCurve a₀ b₀).toAffine
  have he2 : E₀.polynomial.eval₂ (aeval (R := K) u).toRingHom w = 0 :=
    shortCurve_eval₂_eq_zero a₀ b₀ he
  let f0 : E₀.CoordinateRing →ₐ[K] F_K := AdjoinRoot.liftAlgHom E₀.polynomial (aeval u) w he2
  have hpoly0 (r : K[X]) : f0 (algebraMap K[X] E₀.CoordinateRing r) = aeval u r :=
    AdjoinRoot.liftAlgHom_of _ _ _ _ _
  have hfi : Function.Injective f0 := by
    apply (injective_iff_map_eq_zero f0).mpr
    intro b hb
    by_contra hbn
    obtain ⟨d, hdn, r, hr⟩ := clear_denom E₀ b hbn
    exact P.leading_transcendental hu ⟨d, hdn, by rw [← hpoly0, hr, map_mul, hb, zero_mul]⟩
  let f : E₀.FunctionField →ₐ[K] F_K := IsFractionRing.liftAlgHom hfi
  have hfa (a : E₀.CoordinateRing) : f (algebraMap E₀.CoordinateRing E₀.FunctionField a) = f0 a :=
    IsFractionRing.lift_algebraMap (g := f0.toRingHom) hfi a
  have htop : f.fieldRange = ⊤ := by
    apply hgen2
    · exact ⟨_, (hfa (algebraMap K[X] E₀.CoordinateRing X)).trans
        ((hpoly0 X).trans (aeval_X _))⟩
    · exact ⟨_, (hfa (AdjoinRoot.root E₀.polynomial)).trans (AdjoinRoot.liftAlgHom_root _ _ _ _)⟩
  let e : E₀.FunctionField ≃ₐ[K] F_K :=
    AlgEquiv.ofBijective f ⟨f.injective, AlgHom.fieldRange_eq_top.mp htop⟩
  exact ⟨a₀, b₀, hell, ⟨e.symm⟩⟩

theorem exists_elliptic_chart_over_K {l : Code} (h1 : one l) :
    ∃ (a₀ b₀ : K), (shortCurve a₀ b₀).IsElliptic ∧
      ∃ v : Fin 2 → (shortCurve a₀ b₀).toAffine.FunctionField,
        MvPolynomial.aeval v (poly l) = 0 ∧
        IntermediateField.adjoin K (Set.range v) = ⊤ ∧
        ∃ i, Transcendental K (v i) := by
  let p : PlaneRing K := MvPolynomial.map (Int.castRingHom K) (poly l)
  have hp : Irreducible p := h1.1
  let I : Ideal (PlaneRing K) := Ideal.span {p}
  have hIp : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime
  obtain ⟨a₀, b₀, hell, ⟨ι⟩⟩ := exists_elliptic_iso_over_K h1
  let A := PlaneRing K ⧸ I
  let F_K := FractionRing A
  let g : PlaneRing K →ₐ[K] F_K :=
    (IsScalarTower.toAlgHom K A F_K).comp (Ideal.Quotient.mkₐ K I)
  let v0 : Fin 2 → F_K := fun i => g (MvPolynomial.X i)
  have hv0 : MvPolynomial.aeval v0 = g := by ext i; simp [v0]
  have hker0 : RingHom.ker (MvPolynomial.aeval (R := K) v0) = Ideal.span {p} := by
    rw [hv0]
    ext a
    rw [RingHom.mem_ker]
    change algebraMap A F_K (Ideal.Quotient.mk I a) = 0 ↔ a ∈ I
    rw [map_eq_zero_iff _ (IsFractionRing.injective A F_K), Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨i, hi⟩ := variable_transcendental p hp v0 hker0
  let v : Fin 2 → (shortCurve a₀ b₀).toAffine.FunctionField := fun j => ι (v0 j)
  refine ⟨a₀, b₀, hell, v, ?_, ?_, i, ?_⟩
  · rw [← aeval_map_int_eq]
    have hcomp : MvPolynomial.aeval (R := K) v = ι.toAlgHom.comp (MvPolynomial.aeval v0) := by
      ext j; simp [v]
    rw [hcomp, AlgHom.comp_apply, hv0]
    have hp0 : g p = 0 := by
      change algebraMap A F_K (Ideal.Quotient.mk I p) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), map_zero]
    rw [hp0, map_zero]
  · apply top_unique
    intro z _
    have hmem : ∀ a : A, ι (algebraMap A F_K a) ∈ IntermediateField.adjoin K (Set.range v) := by
      intro a
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
      change ι (g r) ∈ _
      induction r using MvPolynomial.induction_on with
      | C c =>
        rw [← hv0, MvPolynomial.aeval_C, AlgEquiv.commutes]
        exact IntermediateField.algebraMap_mem _ c
      | add r₁ r₂ h₁ h₂ => rw [map_add, map_add]; exact add_mem h₁ h₂
      | mul_X r j h =>
        rw [map_mul, map_mul]
        exact mul_mem h (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)
    obtain ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective A (ι.symm z)
    have hz : z = ι (algebraMap A F_K a) / ι (algebraMap A F_K b) := by
      rw [← map_div₀, hab, ι.apply_symm_apply]
    rw [hz]
    exact div_mem (hmem a) (hmem b)
  · intro ha
    exact hi ((isAlgebraic_algHom_iff ι.toAlgHom ι.injective).mp ha)

end GenusOneOverK

section GeneralGaloisDescent

variable {M : Type} [Field M] [Algebra K M] [Algebra ℚ M]

abbrev coords (v : Fin 2 → M) : IntermediateField ℚ M :=
  IntermediateField.adjoin ℚ (Set.range v)

def full (v : Fin 2 → M) : Prop :=
  IntermediateField.adjoin K (Set.range v) = ⊤

abbrev GalGroup (v : Fin 2 → M) := M ≃ₐ[coords v] M

lemma constant_image_general (σ : M ≃+* M) (c : K) :
    ∃ b : K, σ (algebraMap K M c) = algebraMap K M b := by
  have hc : IsAlgebraic ℚ c := Algebra.IsAlgebraic.isAlgebraic c
  have h1 : IsAlgebraic ℚ (σ (algebraMap K M c)) :=
    hc.ringHom_of_comp_eq (RingHom.id ℚ) (σ.toRingHom.comp (algebraMap K M))
      Function.injective_id (Subsingleton.elim _ _)
  have h2 : IsAlgebraic K (σ (algebraMap K M c)) :=
    h1.tower_top K
  have hm := mem_algebraicClosure_iff.mpr h2
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K M)] at hm
  obtain ⟨b, hb⟩ := IntermediateField.mem_bot.mp hm
  exact ⟨b, hb.symm⟩

def galK {v : Fin 2 → M} (σ : GalGroup v) : K ≃ₐ[ℚ] K := by
  have hmap : ∀ c : K, ∃ b : K, σ (algebraMap K M c) = algebraMap K M b :=
    constant_image_general σ.toRingEquiv
  have hinv : ∀ c : K, ∃ b : K, σ.symm (algebraMap K M c) = algebraMap K M b :=
    constant_image_general σ.symm.toRingEquiv
  let f : K → K := fun c => (hmap c).choose
  let g : K → K := fun c => (hinv c).choose
  have hf : ∀ c, algebraMap K M (f c) = σ (algebraMap K M c) := fun c => (hmap c).choose_spec.symm
  have hg : ∀ c, algebraMap K M (g c) = σ.symm (algebraMap K M c) := fun c => (hinv c).choose_spec.symm
  have hinj := (algebraMap K M).injective
  refine
    { toFun := f
      invFun := g
      left_inv := fun c => hinj (by rw [hg, hf, σ.symm_apply_apply])
      right_inv := fun c => hinj (by rw [hf, hg, σ.apply_symm_apply])
      map_mul' := fun x y => hinj (by rw [map_mul, hf, hf, hf, map_mul, map_mul])
      map_add' := fun x y => hinj (by rw [map_add, hf, hf, hf, map_add, map_add])
      commutes' := fun r => hinj (by
        have hQK : algebraMap K M (algebraMap ℚ K r) = algebraMap ℚ M r :=
          RingHom.congr_fun (Subsingleton.elim ((algebraMap K M).comp (algebraMap ℚ K))
            (algebraMap ℚ M)) r
        rw [hf, hQK, IsScalarTower.algebraMap_apply ℚ (coords v) M, AlgEquiv.commutes,
          ← IsScalarTower.algebraMap_apply ℚ (coords v) M, ← hQK]) }

lemma galK_spec {v : Fin 2 → M} (σ : GalGroup v) (c : K) :
    σ (algebraMap K M c) = algebraMap K M (galK σ c) := by
  unfold galK
  exact (constant_image_general σ.toRingEquiv c).choose_spec

lemma galK_symm {v : Fin 2 → M} (σ : GalGroup v) (c : K) :
    σ.symm (algebraMap K M c) = algebraMap K M ((galK σ).symm c) := by
  have h := congrArg σ.symm (galK_spec σ ((galK σ).symm c))
  simpa only [AlgEquiv.symm_apply_apply, AlgEquiv.apply_symm_apply] using h.symm

lemma galK_trans {v : Fin 2 → M} (σ τ : GalGroup v) :
    galK (τ.trans σ) = (galK τ).trans (galK σ) := by
  ext c
  apply (algebraMap K M).injective
  rw [← galK_spec, AlgEquiv.trans_apply, AlgEquiv.trans_apply, ← galK_spec, ← galK_spec]

lemma generated_general {v : Fin 2 → M} (hv : full v) :
    IntermediateField.adjoin (coords v) (Set.range (algebraMap K M)) = ⊤ := by
  apply top_unique
  intro z _
  have h : z ∈ IntermediateField.adjoin K (Set.range v) := by rw [full] at hv; rw [hv]; trivial
  refine ((IntermediateField.adjoin_subset_adjoin_iff K).mpr ?_ :
    (IntermediateField.adjoin K (Set.range v) : Set M) ⊆
      IntermediateField.adjoin (coords v) (Set.range (algebraMap K M))) h
  refine ⟨IntermediateField.subset_adjoin _ _, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact IntermediateField.algebraMap_mem _ (⟨v i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : coords v)

lemma normal_constants_general (F : IntermediateField ℚ M)
    (h : IntermediateField.adjoin F (Set.range (algebraMap K M)) = ⊤) :
    Normal F M := by
  have split (y : M) (hy : y ∈ Set.range (algebraMap K M)) :
      IsIntegral F y ∧ ((minpoly F y).map (algebraMap F M)).Splits := by
    obtain ⟨c, rfl⟩ := hy
    have hc := Algebra.IsIntegral.isIntegral (R := ℚ) c
    have hb : IsIntegral ℚ (algebraMap K M c) := (hc.isAlgebraic.ringHom_of_comp_eq
      (RingHom.id ℚ) (algebraMap K M) Function.injective_id (Subsingleton.elim _ _)).isIntegral
    have hm : ((minpoly ℚ (algebraMap K M c)).map (algebraMap ℚ M)).Splits := by
      have hQK : algebraMap ℚ M = (algebraMap K M).comp (algebraMap ℚ K) := Subsingleton.elim _ _
      rw [hQK, ← Polynomial.map_map]
      exact IsAlgClosed.splits_domain _
    rw [IsScalarTower.algebraMap_eq ℚ F M, ← Polynomial.map_map] at hm
    exact ⟨hb.tower_top, hm.of_dvd (Polynomial.map_ne_zero
      (Polynomial.map_ne_zero (minpoly.ne_zero hb)))
      ((Polynomial.map_dvd_map' _).mpr (minpoly.dvd_map_of_isScalarTower ℚ F _))⟩
  have halg := IntermediateField.isAlgebraic_adjoin (K := F) (S := Set.range (algebraMap K M))
    (fun x hx => (split x hx).1)
  rw [h] at halg
  apply normal_iff.mpr
  intro x
  have ha : IsAlgebraic F (⟨x, mem_top⟩ : (⊤ : IntermediateField F M)) :=
    Algebra.IsAlgebraic.isAlgebraic _
  refine ⟨(ha.algHom (⊤ : IntermediateField F M).val).isIntegral, ?_⟩
  exact IntermediateField.splits_of_mem_adjoin F M split (by rw [h]; trivial)

lemma fixed_iff_general {v : Fin 2 → M} (hv : full v) (x : M) :
    x ∈ coords v ↔ ∀ σ : GalGroup v, σ x = x := by
  have hn := normal_constants_general _ (generated_general hv)
  have hg : IsGalois (coords v) M := isGalois_iff.mpr ⟨inferInstance, hn⟩
  rw [← InfiniteGalois.mem_range_algebraMap_iff_fixed]
  exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.property⟩

lemma constants_eq_general [Algebra ℤ M] {l : Code} {v : Fin 2 → M} (ha : absq l)
    (h : MvPolynomial.aeval v (poly l) = 0) (ht : ∃ i, Transcendental K (v i)) :
    ∀ c : K, algebraMap K M c ∈ coords v → c ∈ Set.range (algebraMap ℚ K) := by
  intro c hc
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed c).mpr
  intro σ
  obtain ⟨r, s, he⟩ := (IntermediateField.mem_adjoin_range_iff ℚ v _).mp hc
  by_cases hs : MvPolynomial.aeval v s = 0
  · rw [hs, div_zero] at he
    have h0 := (algebraMap K M).injective (he.trans (map_zero _).symm)
    rw [h0, map_zero]
  let P := MvPolynomial.map (Int.castRingHom K) (poly l)
  let f := MvPolynomial.map (σ := Fin 2) (algebraMap ℚ K)
  have fixed (q0 : MvPolynomial (Fin 2) ℚ) : MvPolynomial.map σ.toRingEquiv.toRingHom (f q0) = f q0 := by
    unfold f
    rw [MvPolynomial.map_map, show σ.toRingEquiv.toRingHom.comp (algebraMap ℚ K) = algebraMap ℚ K
      from RingHom.ext (fun x => σ.commutes x)]
  have compat (q0 : MvPolynomial (Fin 2) ℚ) : MvPolynomial.aeval v (f q0) = MvPolynomial.aeval v q0 := by
    unfold f
    rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.eval₂Hom_map_hom,
      show (algebraMap K M).comp (algebraMap ℚ K) = algebraMap ℚ M from Subsingleton.elim _ _,
      MvPolynomial.aeval_eq_eval₂Hom]
  have ph : MvPolynomial.aeval v P = 0 := (aeval_map_int_eq v l).trans h
  have hd : P ∣ f r - MvPolynomial.C c * f s := by
    apply PlaneG0.plane_kernel _ _ ha ph ht
    rw [map_sub, map_mul, MvPolynomial.aeval_C, compat, compat, ← (eq_div_iff hs).mp he, sub_self]
  have hd' := map_dvd (MvPolynomial.map (σ := Fin 2) σ.toRingEquiv.toRingHom) hd
  have ip : MvPolynomial.map σ.toRingEquiv.toRingHom P = P := by
    unfold P
    rw [MvPolynomial.map_map, show σ.toRingEquiv.toRingHom.comp (Int.castRingHom K) =
      Int.castRingHom K by ext; simp]
  rw [ip, map_sub, map_mul, MvPolynomial.map_C, fixed, fixed] at hd'
  obtain ⟨q0, hq0⟩ := hd'
  have hh := congrArg (MvPolynomial.aeval v) hq0
  rw [map_sub, map_mul, MvPolynomial.aeval_C, compat, compat, map_mul, ph, zero_mul,
    sub_eq_zero] at hh
  apply (algebraMap K M).injective
  apply mul_right_cancel₀ hs
  exact hh.symm.trans ((eq_div_iff hs).mp he).symm

lemma scalar_span_general (F : IntermediateField ℚ M)
    (hg : IntermediateField.adjoin F (Set.range (algebraMap K M)) = ⊤) (x : M) :
    x ∈ Submodule.span K (F : Set M) := by
  let S := Set.range (algebraMap K M)
  have halg_const : ∀ c : K, IsAlgebraic ℚ (algebraMap K M c) := fun c =>
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).ringHom_of_comp_eq
      (RingHom.id ℚ) (algebraMap K M) Function.injective_id (Subsingleton.elim _ _)
  have eq : Algebra.adjoin F S = ⊤ := by
    apply (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic (F := F) (S := S) ?_).mp
    · exact hg
    · rintro _ ⟨c, rfl⟩
      exact (halg_const c).tower_top F
  have hx : x ∈ (Algebra.adjoin F S).toSubmodule := by rw [eq]; trivial
  rw [Algebra.adjoin_eq_span] at hx
  have sub : (Submonoid.closure S : Set M) ⊆ S :=
    show Submonoid.closure S ≤ (algebraMap K M).range.toSubmonoid from Submonoid.closure_le.mpr
      (fun _ h => h)
  let W := Submodule.span K (F : Set M)
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨c, rfl⟩ := sub hy
    simpa only [Algebra.smul_def, mul_one] using
      W.smul_mem c (Submodule.subset_span (show (1 : M) ∈ (F : Set M) from F.one_mem))
  | zero => exact W.zero_mem
  | add a b _ _ ha hb => exact W.add_mem ha hb
  | smul a b hmem hb =>
    clear hmem
    change (a : M) * b ∈ W
    induction hb using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span (F.mul_mem a.property hy)
    | zero => rw [mul_zero]; exact W.zero_mem
    | add y z _ _ ih ik => rw [mul_add]; exact W.add_mem ih ik
    | smul c y _ ih => rw [mul_smul_comm]; exact W.smul_mem _ ih

lemma finite_conjugates_general {v : Fin 2 → M} (hv : full v) (x : M) :
    (Set.range (fun σ : GalGroup v => σ x)).Finite := by
  have hn := normal_constants_general _ (generated_general hv)
  apply (Polynomial.rootSet_finite (minpoly (coords v) x) M).subset
  rintro _ ⟨σ, rfl⟩
  exact Polynomial.mem_rootSet.mpr ⟨minpoly.ne_zero (hn.isIntegral x), by
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]⟩

def Stable (v : Fin 2 → M) (W : Submodule K M) : Prop :=
  ∀ σ : GalGroup v, ∀ x ∈ W, σ x ∈ W

lemma average_general {v : Fin 2 → M} (hv : full v) (W U : Submodule K M)
    (hw : Stable v W) (hu : ∀ z ∈ W, z ∈ coords v → z ∈ U)
    (x : M) (hx : x ∈ W) (hd : ∀ σ : GalGroup v, σ x - x ∈ U) : x ∈ U := by
  classical
  let s := (finite_conjugates_general hv x).toFinset
  have mem (y : M) : y ∈ s ↔ ∃ σ : GalGroup v, σ x = y :=
    (finite_conjugates_general hv x).mem_toFinset
  have hsum : ∑ y ∈ s, y ∈ W := by
    refine W.sum_mem fun y hy => ?_
    obtain ⟨σ, rfl⟩ := (mem y).mp hy
    exact hw σ x hx
  have fix : ∑ y ∈ s, y ∈ coords v := by
    apply (fixed_iff_general hv _).mpr
    intro σ
    rw [map_sum]
    refine Finset.sum_bij (fun y _ => σ y) ?_ (fun _ _ _ _ h => σ.injective h) ?_
      (fun _ _ => rfl)
    · intro y hy
      obtain ⟨τ, rfl⟩ := (mem y).mp hy
      exact (mem _).mpr ⟨τ.trans σ, rfl⟩
    · intro y hy
      obtain ⟨τ, rfl⟩ := (mem y).mp hy
      exact ⟨σ.symm (τ x), (mem _).mpr ⟨τ.trans σ.symm, rfl⟩, σ.apply_symm_apply _⟩
  have hdiff : ∑ y ∈ s, (y - x) ∈ U := by
    refine U.sum_mem fun y hy => ?_
    obtain ⟨σ, rfl⟩ := (mem y).mp hy
    exact hd σ
  rw [Finset.sum_sub_distrib, Finset.sum_const] at hdiff
  have hm : s.card • x ∈ U := by simpa using U.sub_mem (hu _ hsum fix) hdiff
  have hs : s.Nonempty := ⟨x, (mem x).mpr ⟨AlgEquiv.refl, rfl⟩⟩
  have hn : (s.card : K) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  rw [← Nat.cast_smul_eq_nsmul K] at hm
  simpa [smul_smul, hn] using U.smul_mem (s.card : K)⁻¹ hm

theorem stable_span_general {v : Fin 2 → M} (hv : full v) {W U : Submodule K M}
    (hw : Stable v W) (hu : ∀ z ∈ W, z ∈ coords v → z ∈ U) : W ≤ U := by
  classical
  have aux (s : Finset M) : (s : Set M) ⊆ coords v →
      ∀ x ∈ Submodule.span K (s : Set M), x ∈ W → x ∈ U := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s _ ih =>
      simp only [Finset.coe_insert, Set.insert_subset_iff]
      rintro ⟨ha, hs⟩ x hx hW
      obtain ⟨c, z, hz, rfl⟩ := Submodule.mem_span_insert.mp hx
      by_cases hc : c = 0
      · subst c
        simp only [zero_smul, zero_add] at hW ⊢
        exact ih hs z hz hW
      let y := c⁻¹ • z
      have hy : y ∈ Submodule.span K (s : Set M) := Submodule.smul_mem _ _ hz
      have hwy : a + y ∈ W := by
        simpa only [smul_add, inv_smul_smul₀ hc] using W.smul_mem c⁻¹ hW
      have hmem : a + y ∈ U := by
        apply average_general hv W U hw hu _ hwy
        intro σ
        refine ih hs _ ?_ (W.sub_mem (hw σ _ hwy) hwy)
        rw [map_add, (fixed_iff_general hv _).mp ha σ, add_sub_add_left_eq_sub]
        apply Submodule.sub_mem _ _ hy
        have preserve (b : M) (hb : b ∈ Submodule.span K (s : Set M)) :
            σ b ∈ Submodule.span K (s : Set M) := by
          induction hb using Submodule.span_induction with
          | mem t ht => rw [(fixed_iff_general hv _).mp (hs ht) σ]; exact Submodule.subset_span ht
          | zero => rw [map_zero]; exact zero_mem _
          | add t u _ _ ht' hu' => rw [map_add]; exact add_mem ht' hu'
          | smul r t _ ht' =>
            rw [Algebra.smul_def, map_mul, galK_spec]
            simpa only [Algebra.smul_def] using (Submodule.span K (s : Set M)).smul_mem (galK σ r) ht'
        exact preserve y hy
      simpa only [y, smul_add, smul_inv_smul₀ hc] using U.smul_mem c hmem
  intro x hx
  obtain ⟨s, hs, hm⟩ := Submodule.mem_span_finite_of_mem_span
    (scalar_span_general _ (generated_general hv) x)
  exact aux s hs x hm hx

lemma conj_span_general {v : Fin 2 → M} (hv : full v) {s : Set M} (hs : s ⊆ coords v)
    (σ : GalGroup v) {y : M} (hy : y ∈ Submodule.span K s) : σ y ∈ Submodule.span K s := by
  induction hy using Submodule.span_induction with
  | mem t ht => rw [(fixed_iff_general hv _).mp (hs ht) σ]; exact Submodule.subset_span ht
  | zero => rw [map_zero]; exact zero_mem _
  | add t u _ _ ht hu => rw [map_add]; exact add_mem ht hu
  | smul r t _ ht =>
    rw [Algebra.smul_def, map_mul, galK_spec]
    simpa only [Algebra.smul_def] using (Submodule.span K s).smul_mem (galK σ r) ht

theorem recover_general {v : Fin 2 → M} (hv : full v)
    (hc : ∀ c : K, algebraMap K M c ∈ coords v → c ∈ Set.range (algebraMap ℚ K))
    (J : IntermediateField ℚ M) (hj : J ≤ coords v)
    (hg : IntermediateField.adjoin J (Set.range (algebraMap K M)) = ⊤) :
    coords v = J := by
  classical
  have step (s : Finset M) : (s : Set M) ⊆ J →
      ∀ x ∈ Submodule.span K (s : Set M), x ∈ coords v → x ∈ J := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert y s _ ih =>
      simp only [Finset.coe_insert, Set.insert_subset_iff]
      rintro ⟨hy, hs⟩ x hx hF
      let W := Submodule.span K (s : Set M)
      obtain ⟨c, z, hz, he⟩ := Submodule.mem_span_insert.mp hx
      rw [Algebra.smul_def] at he
      by_cases hm : y ∈ W
      · refine ih hs x ?_ hF
        rw [he, ← Algebra.smul_def]
        exact W.add_mem (W.smul_mem c hm) hz
      have hfix : algebraMap K M c ∈ coords v := by
        apply (fixed_iff_general hv _).mpr
        intro σ
        have hconj := congrArg σ he
        rw [(fixed_iff_general hv _).mp hF σ, map_add, map_mul,
          (fixed_iff_general hv _).mp (hj hy) σ, galK_spec] at hconj
        rw [galK_spec]
        by_contra hn
        have hd' : galK σ c - c ≠ 0 :=
          sub_ne_zero.mpr (fun e => hn (congrArg (algebraMap K M) e))
        have key : (galK σ c - c) • y ∈ W := by
          have hsub := W.sub_mem hz (conj_span_general hv (fun _ ht => hj (hs ht)) σ hz)
          rw [Algebra.smul_def, map_sub]
          convert hsub using 1
          linear_combination he - hconj
        exact hm (by simpa only [inv_smul_smul₀ hd'] using W.smul_mem (galK σ c - c)⁻¹ key)
      obtain ⟨r, hr⟩ := hc c hfix
      have hrat : algebraMap K M c ∈ J := by
        have hQK : algebraMap K M (algebraMap ℚ K r) = algebraMap ℚ M r :=
          RingHom.congr_fun (Subsingleton.elim ((algebraMap K M).comp (algebraMap ℚ K))
            (algebraMap ℚ M)) r
        rw [← hr, hQK]
        exact IntermediateField.algebraMap_mem _ _
      have hp := J.mul_mem hrat hy
      have hzF : z ∈ coords v := by
        rw [he] at hF
        exact (add_mem_cancel_left (hj hp)).mp hF
      exact he.symm ▸ J.add_mem hp (ih hs z hz hzF)
  refine le_antisymm (fun x hx => ?_) hj
  obtain ⟨s, hs, hx'⟩ := Submodule.mem_span_finite_of_mem_span (scalar_span_general _ hg x)
  exact step s hs x hx' hx

end GeneralGaloisDescent

section JacobianDescentMain

open Classical

lemma ellFunc_ringHom_ext {F : Type*} [Field F] {E : Affine F} {M : Type*} [Field M]
    (f g : E.FunctionField →+* M)
    (hF : ∀ c : F, f (algebraMap F E.FunctionField c) = g (algebraMap F E.FunctionField c))
    (hU : f (U E) = g (U E)) (hV : f (V E) = g (V E)) :
    f = g := by
  ext z
  obtain ⟨p, q, d, _, rfl⟩ := represent E z
  have haeval (r : F[X]) : f (aeval (U E) r) = g (aeval (U E) r) := by
    induction r using Polynomial.induction_on' with
    | add r₁ r₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | monomial n c => simp only [aeval_monomial, map_mul, map_pow, hF, hU]
  simp only [map_div₀, map_add, map_mul, haeval, hV]

def pointMapFix {R : Type*} [Field R] [CharZero R] [DecidableEq R]
    (f : R →+* R) {a b : R} [(shortCurve a b).IsElliptic]
    (ha : f a = a) (hb : f b = b) :
    (shortCurve a b).toAffine.Point →+ (shortCurve a b).toAffine.Point where
  toFun
    | .zero => .zero
    | .some x y h =>
      .some (f x) (f y) ((shortCurve_nonsingular_iff (f x) (f y)).mpr (by
        have he := (shortCurve_nonsingular_iff x y).mp h
        have h1 := congrArg f he
        simp only [map_pow, map_add, map_mul, ha, hb] at h1
        exact h1))
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    · rfl
    · rfl
    · rfl
    · by_cases hxy : x₁ = x₂ ∧ y₁ = (shortCurve a b).toAffine.negY x₂ y₂
      · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2]
        have hfx : f x₁ = f x₂ := congrArg f hxy.1
        have hfy : f y₁ = (shortCurve a b).toAffine.negY (f x₂) (f y₂) := by
          rw [shortCurve_negY] at hxy ⊢
          rw [hxy.2, map_neg]
        exact (WeierstrassCurve.Affine.Point.add_of_Y_eq hfx hfy).symm
      · have hfxy : ¬(f x₁ = f x₂ ∧ f y₁ = (shortCurve a b).toAffine.negY (f x₂) (f y₂)) := by
          rintro ⟨hx, hy⟩
          apply hxy
          refine ⟨f.injective hx, ?_⟩
          rw [shortCurve_negY] at hy ⊢
          exact f.injective (by rw [hy, map_neg])
        rw [WeierstrassCurve.Affine.Point.add_some hxy, WeierstrassCurve.Affine.Point.add_some hfxy]
        have hslope : f ((shortCurve a b).toAffine.slope x₁ x₂ y₁ y₂) =
            (shortCurve a b).toAffine.slope (f x₁) (f x₂) (f y₁) (f y₂) := by
          by_cases hx : x₁ = x₂
          · have hy : y₁ ≠ -y₂ := fun h => hxy ⟨hx, by rw [shortCurve_negY]; exact h⟩
            have hfy : f y₁ ≠ -(f y₂) := fun h => hy (f.injective (by rw [h, map_neg]))
            rw [shortCurve_slope_of_Y_ne a b hx hy,
              shortCurve_slope_of_Y_ne a b (congrArg f hx) hfy]
            simp only [map_div₀, map_add, map_mul, map_pow, map_ofNat, ha]
          · have hfx : f x₁ ≠ f x₂ := fun h => hx (f.injective h)
            rw [shortCurve_slope_of_X_ne a b hx, shortCurve_slope_of_X_ne a b hfx]
            simp only [map_div₀, map_sub]
        have haddX : f ((shortCurve a b).toAffine.addX x₁ x₂
            ((shortCurve a b).toAffine.slope x₁ x₂ y₁ y₂)) =
            (shortCurve a b).toAffine.addX (f x₁) (f x₂)
              ((shortCurve a b).toAffine.slope (f x₁) (f x₂) (f y₁) (f y₂)) := by
          rw [shortCurve_addX, shortCurve_addX, ← hslope]
          simp only [map_sub, map_pow]
        have haddY : f ((shortCurve a b).toAffine.addY x₁ x₂ y₁
            ((shortCurve a b).toAffine.slope x₁ x₂ y₁ y₂)) =
            (shortCurve a b).toAffine.addY (f x₁) (f x₂) (f y₁)
              ((shortCurve a b).toAffine.slope (f x₁) (f x₂) (f y₁) (f y₂)) := by
          rw [shortCurve_addY, shortCurve_addY, ← hslope]
          simp only [map_neg, map_add, map_mul, map_sub, map_pow]
        simp only [WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨haddX, haddY⟩

lemma pointMapFix_some {R : Type*} [Field R] [CharZero R] [DecidableEq R]
    (f : R →+* R) {a b : R} [(shortCurve a b).IsElliptic]
    (ha : f a = a) (hb : f b = b)
    {x y : R} (h : (shortCurve a b).toAffine.Nonsingular x y) :
    pointMapFix f ha hb (.some x y h) = .some (f x) (f y) ((shortCurve_nonsingular_iff (f x) (f y)).mpr (by
      have he := (shortCurve_nonsingular_iff x y).mp h
      have h1 := congrArg f he
      simp only [map_pow, map_add, map_mul, ha, hb] at h1
      exact h1)) := rfl

lemma pointMapFix_comp {R : Type*} [Field R] [CharZero R] [DecidableEq R]
    (f g : R →+* R) {a b : R} [(shortCurve a b).IsElliptic]
    (ha₁ : f a = a) (hb₁ : f b = b) (ha₂ : g a = a) (hb₂ : g b = b)
    (P : (shortCurve a b).toAffine.Point) :
    pointMapFix g ha₂ hb₂ (pointMapFix f ha₁ hb₁ P) =
      pointMapFix (g.comp f) (by simp [ha₁, ha₂]) (by simp [hb₁, hb₂]) P := by
  cases P <;> rfl

lemma pointMapFix_id {R : Type*} [Field R] [CharZero R] [DecidableEq R]
    {a b : R} [(shortCurve a b).IsElliptic]
    (P : (shortCurve a b).toAffine.Point) :
    pointMapFix (RingHom.id R) rfl rfl P = P := by
  cases P <;> rfl

lemma sigma_elliptic_action {a₀ b₀ : K} [(shortCurve a₀ b₀).IsElliptic]
    {v : Fin 2 → (shortCurve a₀ b₀).toAffine.FunctionField}
    [DecidableEq K] [DecidableEq (shortCurve a₀ b₀).toAffine.FunctionField]
    (σ : GalGroup v) :
    let E₀ := (shortCurve a₀ b₀).toAffine
    ∃ (u : K) (t : E₀.Point), u ≠ 0 ∧
      galK σ a₀ = u ^ 4 * a₀ ∧ galK σ b₀ = u ^ 6 * b₀ ∧
      σ (U E₀) = algebraMap K _ (u ^ 2) * translateAut a₀ b₀ t (U E₀) ∧
      σ (V E₀) = algebraMap K _ (u ^ 3) * translateAut a₀ b₀ t (V E₀) ∧
      ∀ z : E₀.FunctionField, invDeriv a₀ b₀ (σ z) =
        algebraMap K _ u⁻¹ * σ (invDeriv a₀ b₀ z) := by
  let E₀ := (shortCurve a₀ b₀).toAffine
  let M₀ := E₀.FunctionField
  let aσ := galK σ a₀
  let bσ := galK σ b₀
  have hEσ : (shortCurve aσ bσ).IsElliptic := isElliptic_map_shortCurve (galK σ).toRingHom
  let Eσ := (shortCurve aσ bσ).toAffine
  have hmap_symm (p : K[X]) :
      σ (aeval (U E₀) (p.map (galK σ).symm.toRingHom)) = aeval (σ (U E₀)) p := by
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => simp only [Polynomial.map_add, map_add, h₁, h₂]
    | monomial n c =>
      simp only [Polynomial.map_monomial, aeval_monomial, map_mul, map_pow]
      rw [galK_spec]
      change algebraMap K M₀ (galK σ ((galK σ).symm c)) * σ (U E₀) ^ n = _
      rw [AlgEquiv.apply_symm_apply]
  have htr : Transcendental K (σ (U E₀)) := by
    rintro ⟨p, hp0, hpe⟩
    refine trU E₀ ⟨p.map (galK σ).symm.toRingHom, ?_, ?_⟩
    · intro hm0
      exact hp0 (Polynomial.map_injective _ (galK σ).symm.injective
        (hm0.trans (Polynomial.map_zero _).symm))
    · apply σ.injective
      rw [map_zero, hmap_symm, hpe]
  have hrel : σ (V E₀) ^ 2 = σ (U E₀) ^ 3 + algebraMap K M₀ aσ * σ (U E₀) + algebraMap K M₀ bσ := by
    have h := congrArg σ (shortCurve_V_sq a₀ b₀)
    simpa only [map_pow, map_add, map_mul, galK_spec] using h
  have he2 := shortCurve_eval₂_eq_zero aσ bσ hrel
  let f : Eσ.FunctionField →ₐ[K] M₀ := shortCurveHom (E₁ := Eσ) (E₂ := E₀) (σ (U E₀)) (σ (V E₀)) htr he2
  have hfU : f (U Eσ) = σ (U E₀) := shortCurveHom_U _ _ _ _
  have hfV : f (V Eσ) = σ (V E₀) := shortCurveHom_V _ _ _ _
  have hsurj : Function.Surjective f := by
    intro z
    obtain ⟨p, q, d, hd, hrep⟩ := represent E₀ (σ.symm z)
    have hmap_aeval (r : K[X]) : σ (aeval (U E₀) r) = f (aeval (U Eσ) (r.map (galK σ).toRingHom)) := by
      induction r using Polynomial.induction_on' with
      | add r₁ r₂ h₁ h₂ => simp only [Polynomial.map_add, map_add, h₁, h₂]
      | monomial n c =>
        simp only [Polynomial.map_monomial, aeval_monomial, map_mul, map_pow, AlgHom.commutes, hfU]
        rw [galK_spec]
        rfl
    have hdσ : d.map (galK σ).toRingHom ≠ 0 := fun h =>
      hd (Polynomial.map_injective _ (galK σ).injective (h.trans (Polynomial.map_zero _).symm))
    refine ⟨(aeval (U Eσ) (p.map (galK σ).toRingHom) +
        aeval (U Eσ) (q.map (galK σ).toRingHom) * V Eσ) /
        aeval (U Eσ) (d.map (galK σ).toRingHom), ?_⟩
    rw [map_div₀, map_add, map_mul, ← hmap_aeval p, ← hmap_aeval q, ← hmap_aeval d, hfV,
      ← map_mul, ← map_add, ← map_div₀, ← hrep, σ.apply_symm_apply]
  let α : Eσ.FunctionField ≃ₐ[K] M₀ := AlgEquiv.ofBijective f ⟨f.injective, hsurj⟩
  obtain ⟨u, t, hu, ha, hb, hU, hV⟩ := algEquiv_classification α
  have hσU : σ (U E₀) = algebraMap K M₀ (u ^ 2) * translateAut a₀ b₀ t (U E₀) := hfU ▸ hU
  have hσV : σ (V E₀) = algebraMap K M₀ (u ^ 3) * translateAut a₀ b₀ t (V E₀) := hfV ▸ hV
  refine ⟨u, t, hu, ha, hb, hσU, hσV, ?_⟩
  let D₁ : FieldDeriv K M₀ :=
    { toFun := fun z => σ.symm (algebraMap K M₀ u * invDeriv a₀ b₀ (σ z))
      map_add' := fun x y => by rw [map_add σ, invDeriv_add, mul_add, map_add]
      map_mul' := fun x y => by
        rw [map_mul σ, invDeriv_mul, mul_add, map_add]
        simp only [map_mul, σ.symm_apply_apply]
        ring
      map_const' := fun c => by rw [galK_spec, invDeriv_algebraMap, mul_zero, map_zero] }
  have hDU : D₁.toFun (U E₀) = (invFieldDeriv a₀ b₀).toFun (U E₀) := by
    change σ.symm (algebraMap K M₀ u * invDeriv a₀ b₀ (σ (U E₀))) = invDeriv a₀ b₀ (U E₀)
    apply σ.injective
    rw [σ.apply_symm_apply, hσU, invDeriv_mul, invDeriv_algebraMap, zero_mul, add_zero,
      translateAut_invDeriv, invDeriv_U, map_mul, map_ofNat, map_mul, map_ofNat, hσV]
    simp only [map_pow]
    ring
  have hDV : D₁.toFun (V E₀) = (invFieldDeriv a₀ b₀).toFun (V E₀) := by
    change σ.symm (algebraMap K M₀ u * invDeriv a₀ b₀ (σ (V E₀))) = invDeriv a₀ b₀ (V E₀)
    apply σ.injective
    rw [σ.apply_symm_apply, hσV, invDeriv_mul, invDeriv_algebraMap, zero_mul, add_zero,
      translateAut_invDeriv, invDeriv_V]
    have hσU' : σ (U (shortCurve a₀ b₀).toAffine) =
        algebraMap K M₀ (u ^ 2) * translateAut a₀ b₀ t (U (shortCurve a₀ b₀).toAffine) := hσU
    have ha' : galK σ a₀ = u ^ 4 * a₀ := ha
    simp only [map_add, map_mul, map_pow, map_ofNat, AlgEquiv.commutes, galK_spec, hσU', ha']
    ring
  intro z
  have hz := FieldDeriv.eq_of_ellFunc D₁ (invFieldDeriv a₀ b₀) hDU hDV z
  have hz2 := congrArg σ hz
  dsimp only [D₁, invFieldDeriv] at hz2
  rw [σ.apply_symm_apply] at hz2
  have huM : algebraMap K M₀ u ≠ 0 := (map_ne_zero_iff _ (algebraMap K M₀).injective).mpr hu
  apply mul_left_cancel₀ huM
  rw [hz2, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hu, map_one, one_mul]

def scaleCurveEquiv {a₀ b₀ c : K} (hc : c ≠ 0) :
    (shortCurve a₀ b₀).toAffine.FunctionField ≃ₐ[K]
      (shortCurve (c ^ 4 * a₀) (c ^ 6 * b₀)).toAffine.FunctionField := by
  let E₀ := (shortCurve a₀ b₀).toAffine
  let E₁ := (shortCurve (c ^ 4 * a₀) (c ^ 6 * b₀)).toAffine
  have htr1 : Transcendental K (algebraMap K E₁.FunctionField (c⁻¹ ^ 2) * U E₁) := by
    intro ha
    have hmul : IsAlgebraic K (algebraMap K E₁.FunctionField (c ^ 2) *
        (algebraMap K E₁.FunctionField (c⁻¹ ^ 2) * U E₁)) :=
      (isAlgebraic_algebraMap (c ^ 2)).mul ha
    rw [← mul_assoc, ← map_mul, ← mul_pow, mul_inv_cancel₀ hc, one_pow, map_one, one_mul] at hmul
    exact trU E₁ hmul
  have htr2 : Transcendental K (algebraMap K E₀.FunctionField (c ^ 2) * U E₀) := by
    intro ha
    have hmul : IsAlgebraic K (algebraMap K E₀.FunctionField (c⁻¹ ^ 2) *
        (algebraMap K E₀.FunctionField (c ^ 2) * U E₀)) :=
      (isAlgebraic_algebraMap (c⁻¹ ^ 2)).mul ha
    rw [← mul_assoc, ← map_mul, ← mul_pow, inv_mul_cancel₀ hc, one_pow, map_one, one_mul] at hmul
    exact trU E₀ hmul
  have he1 : E₀.polynomial.eval₂
      (aeval (R := K) (algebraMap K E₁.FunctionField (c⁻¹ ^ 2) * U E₁)).toRingHom
      (algebraMap K E₁.FunctionField (c⁻¹ ^ 3) * V E₁) = 0 := by
    apply shortCurve_eval₂_eq_zero a₀ b₀
    have hv := shortCurve_V_sq (c ^ 4 * a₀) (c ^ 6 * b₀)
    have hc6 : algebraMap K E₁.FunctionField (c⁻¹ ^ 3) ^ 2 *
        algebraMap K E₁.FunctionField (c ^ 6) = 1 := by
      rw [← map_pow, ← map_mul, show (c⁻¹ ^ 3) ^ 2 * c ^ 6 = (c⁻¹ * c) ^ 6 by ring,
        inv_mul_cancel₀ hc, one_pow, map_one]
    have hc4 : algebraMap K E₁.FunctionField (c⁻¹ ^ 3) ^ 2 *
        algebraMap K E₁.FunctionField (c ^ 4) = algebraMap K E₁.FunctionField (c⁻¹ ^ 2) := by
      rw [← map_pow, ← map_mul]
      congr 1
      field_simp [hc]
    calc
      (algebraMap K E₁.FunctionField (c⁻¹ ^ 3) * V E₁) ^ 2
          = algebraMap K E₁.FunctionField (c⁻¹ ^ 3) ^ 2 * V E₁ ^ 2 := by ring
      _ = algebraMap K E₁.FunctionField (c⁻¹ ^ 3) ^ 2 *
            (U E₁ ^ 3 + algebraMap K E₁.FunctionField (c ^ 4 * a₀) * U E₁ +
              algebraMap K E₁.FunctionField (c ^ 6 * b₀)) := by rw [hv]
      _ = (algebraMap K E₁.FunctionField (c⁻¹ ^ 2) * U E₁) ^ 3 +
            algebraMap K E₁.FunctionField a₀ * (algebraMap K E₁.FunctionField (c⁻¹ ^ 2) * U E₁) +
            algebraMap K E₁.FunctionField b₀ := by
          simp only [map_mul]
          have h1 : algebraMap K E₁.FunctionField (c⁻¹ ^ 3) ^ 2 =
              algebraMap K E₁.FunctionField (c⁻¹ ^ 2) ^ 3 := by
            rw [← map_pow, ← map_pow]; congr 1; ring
          linear_combination U E₁ ^ 3 * h1 + algebraMap K E₁.FunctionField a₀ * U E₁ * hc4 +
            algebraMap K E₁.FunctionField b₀ * hc6
  have he2 : E₁.polynomial.eval₂
      (aeval (R := K) (algebraMap K E₀.FunctionField (c ^ 2) * U E₀)).toRingHom
      (algebraMap K E₀.FunctionField (c ^ 3) * V E₀) = 0 := by
    apply shortCurve_eval₂_eq_zero (c ^ 4 * a₀) (c ^ 6 * b₀)
    have hv := shortCurve_V_sq a₀ b₀
    simp only [map_mul, map_pow]
    linear_combination algebraMap K E₀.FunctionField c ^ 6 * hv
  let f : E₀.FunctionField →ₐ[K] E₁.FunctionField :=
    shortCurveHom (E₁ := E₀) (E₂ := E₁)
      (algebraMap K _ (c⁻¹ ^ 2) * U E₁) (algebraMap K _ (c⁻¹ ^ 3) * V E₁) htr1 he1
  let g : E₁.FunctionField →ₐ[K] E₀.FunctionField :=
    shortCurveHom (E₁ := E₁) (E₂ := E₀)
      (algebraMap K _ (c ^ 2) * U E₀) (algebraMap K _ (c ^ 3) * V E₀) htr2 he2
  have hfU : f (U E₀) = algebraMap K E₁.FunctionField (c⁻¹ ^ 2) * U E₁ := shortCurveHom_U _ _ htr1 he1
  have hfV : f (V E₀) = algebraMap K E₁.FunctionField (c⁻¹ ^ 3) * V E₁ := shortCurveHom_V _ _ htr1 he1
  have hgU : g (U E₁) = algebraMap K E₀.FunctionField (c ^ 2) * U E₀ := shortCurveHom_U _ _ htr2 he2
  have hgV : g (V E₁) = algebraMap K E₀.FunctionField (c ^ 3) * V E₀ := shortCurveHom_V _ _ htr2 he2
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply ellFunc_algHom_ext
    · change f (g (U E₁)) = U E₁
      rw [hgU, map_mul, AlgHom.commutes, hfU, ← mul_assoc, ← map_mul, ← mul_pow,
        mul_inv_cancel₀ hc, one_pow, map_one, one_mul]
    · change f (g (V E₁)) = V E₁
      rw [hgV, map_mul, AlgHom.commutes, hfV, ← mul_assoc, ← map_mul, ← mul_pow,
        mul_inv_cancel₀ hc, one_pow, map_one, one_mul]
  · apply ellFunc_algHom_ext
    · change g (f (U E₀)) = U E₀
      rw [hfU, map_mul, AlgHom.commutes, hgU, ← mul_assoc, ← map_mul, ← mul_pow,
        inv_mul_cancel₀ hc, one_pow, map_one, one_mul]
    · change g (f (V E₀)) = V E₀
      rw [hfV, map_mul, AlgHom.commutes, hgV, ← mul_assoc, ← map_mul, ← mul_pow,
        inv_mul_cancel₀ hc, one_pow, map_one, one_mul]

lemma scaleCurveEquiv_U {a₀ b₀ c : K} (hc : c ≠ 0) :
    scaleCurveEquiv (a₀ := a₀) (b₀ := b₀) hc (U (shortCurve a₀ b₀).toAffine) =
      algebraMap K _ (c⁻¹ ^ 2) * U (shortCurve (c ^ 4 * a₀) (c ^ 6 * b₀)).toAffine := by
  simp only [scaleCurveEquiv, AlgEquiv.ofAlgHom_apply]
  exact shortCurveHom_U _ _ _ _

lemma scaleCurveEquiv_V {a₀ b₀ c : K} (hc : c ≠ 0) :
    scaleCurveEquiv (a₀ := a₀) (b₀ := b₀) hc (V (shortCurve a₀ b₀).toAffine) =
      algebraMap K _ (c⁻¹ ^ 3) * V (shortCurve (c ^ 4 * a₀) (c ^ 6 * b₀)).toAffine := by
  simp only [scaleCurveEquiv, AlgEquiv.ofAlgHom_apply]
  exact shortCurveHom_V _ _ _ _

lemma scaleCurveEquiv_invDeriv {a₀ b₀ c : K} (hc : c ≠ 0)
    (z : (shortCurve a₀ b₀).toAffine.FunctionField) :
    invDeriv (c ^ 4 * a₀) (c ^ 6 * b₀) (scaleCurveEquiv hc z) =
      algebraMap K _ c * scaleCurveEquiv hc (invDeriv a₀ b₀ z) := by
  let E₀ := (shortCurve a₀ b₀).toAffine
  let E₁ := (shortCurve (c ^ 4 * a₀) (c ^ 6 * b₀)).toAffine
  let e := scaleCurveEquiv (a₀ := a₀) (b₀ := b₀) hc
  let D₁ : FieldDeriv K E₀.FunctionField :=
    { toFun := fun x => e.symm (algebraMap K E₁.FunctionField c⁻¹ * invDeriv (c ^ 4 * a₀) (c ^ 6 * b₀) (e x))
      map_add' := fun x y => by rw [map_add e, invDeriv_add, mul_add, map_add]
      map_mul' := fun x y => by
        rw [map_mul e, invDeriv_mul, mul_add, map_add]
        simp only [map_mul, e.symm_apply_apply]
        ring
      map_const' := fun r => by rw [AlgEquiv.commutes, invDeriv_algebraMap, mul_zero, map_zero] }
  have hDU : D₁.toFun (U E₀) = (invFieldDeriv a₀ b₀).toFun (U E₀) := by
    change e.symm (algebraMap K _ c⁻¹ * invDeriv _ _ (e (U E₀))) = invDeriv a₀ b₀ (U E₀)
    apply e.injective
    rw [e.apply_symm_apply, scaleCurveEquiv_U, invDeriv_mul, invDeriv_algebraMap, zero_mul, add_zero,
      invDeriv_U, invDeriv_U, map_mul, map_ofNat, scaleCurveEquiv_V]
    simp only [map_pow]
    ring
  have hDV : D₁.toFun (V E₀) = (invFieldDeriv a₀ b₀).toFun (V E₀) := by
    change e.symm (algebraMap K _ c⁻¹ * invDeriv _ _ (e (V E₀))) = invDeriv a₀ b₀ (V E₀)
    apply e.injective
    rw [e.apply_symm_apply, scaleCurveEquiv_V, invDeriv_mul, invDeriv_algebraMap, zero_mul, add_zero,
      invDeriv_V, invDeriv_V, map_add e, map_mul e, map_pow e, map_ofNat,
      AlgEquiv.commutes, scaleCurveEquiv_U]
    have h4 : algebraMap K E₁.FunctionField c⁻¹ * algebraMap K E₁.FunctionField c⁻¹ ^ 3 *
        algebraMap K E₁.FunctionField c ^ 4 = 1 := by
      rw [← map_pow, ← map_pow, ← map_mul, ← map_mul,
        show c⁻¹ * c⁻¹ ^ 3 * c ^ 4 = (c⁻¹ * c) ^ 4 by ring, inv_mul_cancel₀ hc, one_pow, map_one]
    simp only [map_mul, map_pow]
    linear_combination algebraMap K E₁.FunctionField a₀ * h4
  have hz := FieldDeriv.eq_of_ellFunc D₁ (invFieldDeriv a₀ b₀) hDU hDV z
  have hz2 := congrArg e hz
  dsimp only [D₁, invFieldDeriv] at hz2
  rw [e.apply_symm_apply] at hz2
  have hcM : algebraMap K E₁.FunctionField c⁻¹ ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K E₁.FunctionField).injective).mpr (inv_ne_zero hc)
  apply mul_left_cancel₀ hcM
  rw [hz2, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]

def scaleCurveEquivTo {a₀ b₀ a₁ b₁ c : K} (hc : c ≠ 0)
    (ha : a₁ = c ^ 4 * a₀) (hb : b₁ = c ^ 6 * b₀) :
    (shortCurve a₀ b₀).toAffine.FunctionField ≃ₐ[K]
      (shortCurve a₁ b₁).toAffine.FunctionField := by
  subst ha hb
  exact scaleCurveEquiv hc

lemma scaleCurveEquivTo_invDeriv {a₀ b₀ a₁ b₁ c : K} (hc : c ≠ 0)
    (ha : a₁ = c ^ 4 * a₀) (hb : b₁ = c ^ 6 * b₀)
    (z : (shortCurve a₀ b₀).toAffine.FunctionField) :
    invDeriv a₁ b₁ (scaleCurveEquivTo hc ha hb z) =
      algebraMap K _ c * scaleCurveEquivTo hc ha hb (invDeriv a₀ b₀ z) := by
  subst ha hb
  exact scaleCurveEquiv_invDeriv hc z

abbrev jacTranslateAut {A B : ℚ} (h : (shortCurve A B).IsElliptic)
    (t : (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine.Point) :
    (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine.FunctionField ≃ₐ[K]
      (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine.FunctionField :=
  @translateAut K _ _ (algebraMap ℚ K A) (algebraMap ℚ K B)
    (@isElliptic_map_shortCurve _ _ _ _ _ _ (algebraMap ℚ K) A B h) _ _ t

abbrev jacGalPoint {A B : ℚ} (h : (shortCurve A B).IsElliptic) (σ : K ≃ₐ[ℚ] K) :
    (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine.Point →+
      (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine.Point :=
  @pointMapAlg ℚ K K _ _ _ _ _ _ _ _ _ _ σ.toAlgHom A B h

def jacPhiPoint {A B : ℚ} (h : (shortCurve A B).IsElliptic)
    (D : Finset (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine.Point) :
    let MK := (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine.FunctionField
    (shortCurve (algebraMap K MK (algebraMap ℚ K A))
      (algebraMap K MK (algebraMap ℚ K B))).toAffine.Point :=
  have : (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).IsElliptic :=
    @isElliptic_map_shortCurve _ _ _ _ _ _ (algebraMap ℚ K) A B h
  let MK := (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine.FunctionField
  have : CharZero MK := charZero_of_injective_algebraMap (algebraMap K MK).injective
  have : (shortCurve (algebraMap K MK (algebraMap ℚ K A))
      (algebraMap K MK (algebraMap ℚ K B))).IsElliptic :=
    isElliptic_map_shortCurve (algebraMap K MK)
  D.card • genPoint (algebraMap ℚ K A) (algebraMap ℚ K B) -
    constPoint (algebraMap ℚ K A) (algebraMap ℚ K B) (∑ P ∈ D, P)

structure JacobianData (l : Code) where
  A : ℚ
  B : ℚ
  isElliptic : (shortCurve A B).IsElliptic
  M : Type
  instField : Field M
  instAlgK : Algebra K M
  instAlgQ : Algebra ℚ M
  iso : M ≃ₐ[K] (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine.FunctionField
  v : Fin 2 → M
  aeval_zero : MvPolynomial.aeval v (poly l) = 0
  full_v : full v
  exists_trans : ∃ i, Transcendental K (v i)
  constants : ∀ c : K, algebraMap K M c ∈ coords v → c ∈ Set.range (algebraMap ℚ K)
  cocycle : GalGroup v → (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine.Point
  gal_U : ∀ σ : GalGroup v,
    iso (σ (iso.symm (U (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine))) =
      jacTranslateAut isElliptic (cocycle σ)
        (U (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine)
  gal_V : ∀ σ : GalGroup v,
    iso (σ (iso.symm (V (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine))) =
      jacTranslateAut isElliptic (cocycle σ)
        (V (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine)
  D : Finset (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine.Point
  D_card : 3 ≤ D.card
  D_inv : ∀ σ : GalGroup v, ∀ P ∈ D,
    jacGalPoint isElliptic (galK σ) P - cocycle σ ∈ D
  phiX : M
  phiY : M
  phiX_mem : phiX ∈ coords v
  phiY_mem : phiY ∈ coords v
  phi_eqn : phiY ^ 2 = phiX ^ 3 +
    algebraMap K M (algebraMap ℚ K A) * phiX +
    algebraMap K M (algebraMap ℚ K B)
  phiX_trans : Transcendental K phiX
  phi_pt : ∃ hns, jacPhiPoint isElliptic D = .some (iso phiX) (iso phiY) hns

lemma shortCurve_points_infinite (a b : K) [(shortCurve a b).IsElliptic] :
    Infinite (shortCurve a b).toAffine.Point := by
  have hKinf : Infinite K := CharZero.infinite K
  have hsurj : ∀ x : K, ∃ y : K, y ^ 2 = x ^ 3 + a * x + b := by
    intro x
    have hdeg : (X ^ 2 - C (x ^ 3 + a * x + b) : K[X]).degree ≠ 0 := by
      have hd : (X ^ 2 - C (x ^ 3 + a * x + b) : K[X]).natDegree = 2 := by
        rw [sub_eq_add_neg, ← C_neg, natDegree_add_C, natDegree_X_pow]
      rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0, natDegree_zero] at hd; omega), hd]
      decide
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root _ hdeg
    rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hy
    exact ⟨y, hy⟩
  choose yOf hyOf using hsurj
  refine Infinite.of_injective (fun x : K => (WeierstrassCurve.Affine.Point.some x (yOf x)
    ((shortCurve_nonsingular_iff x (yOf x)).mpr (hyOf x)) : (shortCurve a b).toAffine.Point)) ?_
  intro x₁ x₂ h
  exact (WeierstrassCurve.Affine.Point.some.injEq .. |>.mp h).1

structure DescendedCurve (l : Code) where
  A : ℚ
  B : ℚ
  isElliptic : (shortCurve A B).IsElliptic
  M : Type
  instField : Field M
  instAlgK : Algebra K M
  instAlgQ : Algebra ℚ M
  iso : M ≃ₐ[K] (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine.FunctionField
  v : Fin 2 → M
  aeval_zero : MvPolynomial.aeval v (poly l) = 0
  full_v : full v
  exists_trans : ∃ i, Transcendental K (v i)
  constants : ∀ c : K, algebraMap K M c ∈ coords v → c ∈ Set.range (algebraMap ℚ K)
  cocycle : GalGroup v → (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine.Point
  gal_U : ∀ σ : GalGroup v,
    iso (σ (iso.symm (U (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine))) =
      jacTranslateAut isElliptic (cocycle σ)
        (U (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine)
  gal_V : ∀ σ : GalGroup v,
    iso (σ (iso.symm (V (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine))) =
      jacTranslateAut isElliptic (cocycle σ)
        (V (shortCurve (algebraMap ℚ K A) (algebraMap ℚ K B)).toAffine)

set_option maxHeartbeats 600000 in
lemma exists_descended_curve {l : Code} (h1 : one l) : Nonempty (DescendedCurve l) := by
  obtain ⟨a₀, b₀, hE₀, v₀, hv₀_zero, hv₀_full, hv₀_tr⟩ := exists_elliptic_chart_over_K h1
  let E₀ := (shortCurve a₀ b₀).toAffine
  let M₀ := E₀.FunctionField
  have hderiv_some : ∃ i : Fin 2, invDeriv a₀ b₀ (v₀ i) ≠ 0 := by
    by_contra h0
    push Not at h0
    let S : IntermediateField K M₀ :=
      { carrier := {z | invDeriv a₀ b₀ z = 0}, add_mem' := fun {x y} hx hy => by
          change invDeriv a₀ b₀ (x + y) = 0
          rw [invDeriv_add, hx, hy, add_zero]
        mul_mem' := fun {x y} hx hy => by
          change invDeriv a₀ b₀ (x * y) = 0
          rw [invDeriv_mul, hx, hy, mul_zero, zero_mul, add_zero]
        one_mem' := by
          change invDeriv a₀ b₀ 1 = 0
          have h := invDeriv_algebraMap a₀ b₀ 1
          rwa [map_one] at h
        zero_mem' := by
          change invDeriv a₀ b₀ 0 = 0
          have h := invDeriv_algebraMap a₀ b₀ 0
          rwa [map_zero] at h
        algebraMap_mem' := fun c => invDeriv_algebraMap a₀ b₀ c
        inv_mem' := fun {x} hx => by
          by_cases hx0 : x = 0
          · subst hx0; rw [inv_zero]; exact hx
          · change invDeriv a₀ b₀ x⁻¹ = 0
            have h := (invFieldDeriv a₀ b₀).map_inv hx0
            change invDeriv a₀ b₀ x⁻¹ = -invDeriv a₀ b₀ x / x ^ 2 at h
            rw [h, hx, neg_zero, zero_div] }
    have htop : S = ⊤ := top_unique (hv₀_full ▸ IntermediateField.adjoin_le_iff.mpr (by
      rintro _ ⟨i, rfl⟩; exact h0 i))
    have hU0 : invDeriv a₀ b₀ (U E₀) = 0 := by
      have : U E₀ ∈ S := by rw [htop]; trivial
      exact this
    rw [invDeriv_U] at hU0
    have htwo : (2 : M₀) ≠ 0 := by
      rw [(map_ofNat (algebraMap K M₀) 2).symm]
      exact (map_ne_zero_iff _ (algebraMap K M₀).injective).mpr two_ne_zero
    have hV0 : V E₀ = 0 := (mul_eq_zero.mp hU0).resolve_left htwo
    have hsq := shortCurve_V_sq a₀ b₀
    rw [hV0, zero_pow (by decide : 2 ≠ 0)] at hsq
    refine trU E₀ ⟨X ^ 3 + C a₀ * X + C b₀, ?_, ?_⟩
    · intro hpoly0
      have hdeg := congrArg (fun r : K[X] => r.coeff 3) hpoly0
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at hdeg
      norm_num at hdeg
    · simp only [map_add, map_mul, map_pow, aeval_X, aeval_C]
      exact hsq.symm
  obtain ⟨i₀, hi₀⟩ := hderiv_some
  let h := invDeriv a₀ b₀ (v₀ i₀)
  have hsigma : ∀ σ : GalGroup v₀, ∃ u : K, u ≠ 0 ∧
      galK σ a₀ = u ^ 4 * a₀ ∧ galK σ b₀ = u ^ 6 * b₀ ∧
      σ h = algebraMap K M₀ u * h := by
    intro σ
    obtain ⟨u, _, hu, ha, hb, _, _, hD⟩ := sigma_elliptic_action σ
    have hfix : σ (v₀ i₀) = v₀ i₀ :=
      (fixed_iff_general hv₀_full (v₀ i₀)).mp (IntermediateField.subset_adjoin _ _ ⟨i₀, rfl⟩) σ
    have h1 := hD (v₀ i₀)
    rw [hfix] at h1
    refine ⟨u, hu, ha, hb, ?_⟩
    have h2 := congrArg (algebraMap K M₀ u * ·) h1
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hu, map_one, one_mul] at h2
    exact h2.symm
  let W : Submodule K M₀ := Submodule.span K {h}
  have hW_stable : Stable v₀ W := by
    intro σ x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨u, _, _, _, hσh⟩ := hsigma σ
    rw [Algebra.smul_def, map_mul, galK_spec, hσh, ← mul_assoc, ← map_mul]
    exact Submodule.mem_span_singleton.mpr ⟨galK σ c * u, by rw [Algebra.smul_def]⟩
  have hnonz : ∃ h₀ ∈ W, h₀ ∈ coords v₀ ∧ h₀ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hle : W ≤ ⊥ := stable_span_general hv₀_full hW_stable (fun z hz hF => by
      simp only [Submodule.mem_bot]
      exact hnone z hz hF)
    have hbot : h ∈ (⊥ : Submodule K M₀) := hle (Submodule.subset_span rfl)
    simp only [Submodule.mem_bot] at hbot
    exact hi₀ hbot
  obtain ⟨h₀, hh₀W, hh₀F, hh₀_ne⟩ := hnonz
  obtain ⟨c, hc_eq⟩ := Submodule.mem_span_singleton.mp hh₀W
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, zero_smul] at hc_eq
    exact hh₀_ne hc_eq.symm
  have hu_eq : ∀ σ : GalGroup v₀, ∀ u : K, σ h = algebraMap K M₀ u * h →
      galK σ c * u = c := by
    intro σ u hσh
    have hfix : σ h₀ = h₀ := (fixed_iff_general hv₀_full h₀).mp hh₀F σ
    rw [← hc_eq, Algebra.smul_def, map_mul, galK_spec, hσh, ← mul_assoc, ← map_mul] at hfix
    exact (algebraMap K M₀).injective (mul_right_cancel₀ hi₀ hfix)
  let aK : K := c ^ 4 * a₀
  let bK : K := c ^ 6 * b₀
  have haK_fix : algebraMap K M₀ aK ∈ coords v₀ := by
    apply (fixed_iff_general hv₀_full _).mpr
    intro σ
    obtain ⟨u, _, ha, _, hσh⟩ := hsigma σ
    have hcu := hu_eq σ u hσh
    rw [galK_spec]
    congr 1
    dsimp only [aK]
    rw [map_mul, map_pow, ha, ← mul_assoc, ← mul_pow, hcu]
  have hbK_fix : algebraMap K M₀ bK ∈ coords v₀ := by
    apply (fixed_iff_general hv₀_full _).mpr
    intro σ
    obtain ⟨u, _, _, hb, hσh⟩ := hsigma σ
    have hcu := hu_eq σ u hσh
    rw [galK_spec]
    congr 1
    dsimp only [bK]
    rw [map_mul, map_pow, hb, ← mul_assoc, ← mul_pow, hcu]
  have hconst₀ := constants_eq_general h1.1 hv₀_zero hv₀_tr
  obtain ⟨A, hA⟩ := hconst₀ aK haK_fix
  obtain ⟨B, hB⟩ := hconst₀ bK hbK_fix
  have hE_K_ell : (shortCurve aK bK).IsElliptic := by
    rw [isElliptic_shortCurve_iff]
    have h0 := (isElliptic_shortCurve_iff a₀ b₀).mp hE₀
    have heq : 4 * aK ^ 3 + 27 * bK ^ 2 = c ^ 12 * (4 * a₀ ^ 3 + 27 * b₀ ^ 2) := by
      dsimp only [aK, bK]; ring
    rw [heq]
    exact mul_ne_zero (pow_ne_zero 12 hc_ne) h0
  have hE_Q_ell : (shortCurve A B).IsElliptic := by
    rw [isElliptic_shortCurve_iff]
    have hK := (isElliptic_shortCurve_iff aK bK).mp hE_K_ell
    intro hz
    apply hK
    rw [← hA, ← hB]
    simpa only [map_add, map_mul, map_pow, map_ofNat, map_zero] using congrArg (algebraMap ℚ K) hz
  let AK := algebraMap ℚ K A
  let BK := algebraMap ℚ K B
  let sc : M₀ ≃ₐ[K] (shortCurve AK BK).toAffine.FunctionField :=
    scaleCurveEquivTo hc_ne hA hB
  have hEK_ell : (shortCurve AK BK).IsElliptic := isElliptic_map_shortCurve (algebraMap ℚ K)
  let EK := (shortCurve AK BK).toAffine
  let MK := EK.FunctionField
  let v : Fin 2 → MK := fun j => sc (v₀ j)
  have hv_zero : MvPolynomial.aeval v (poly l) = 0 := by
    rw [← aeval_map_int_eq]
    have hcomp : MvPolynomial.aeval (R := K) v = sc.toAlgHom.comp (MvPolynomial.aeval v₀) := by
      ext j; simp [v]
    rw [hcomp, AlgHom.comp_apply, aeval_map_int_eq, hv₀_zero, map_zero]
  have hv_full : full v := by
    apply top_unique
    intro z _
    have hz0 : sc.symm z ∈ IntermediateField.adjoin K (Set.range v₀) := by rw [hv₀_full]; trivial
    have hmem : ∀ w ∈ IntermediateField.adjoin K (Set.range v₀),
        sc w ∈ IntermediateField.adjoin K (Set.range v) := by
      intro w hw
      induction hw using IntermediateField.adjoin_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        exact IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
      | algebraMap r =>
        rw [AlgEquiv.commutes]
        exact IntermediateField.algebraMap_mem _ r
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
      | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
    simpa only [sc.apply_symm_apply] using hmem _ hz0
  have hv_tr : ∃ i, Transcendental K (v i) := by
    obtain ⟨i, hi⟩ := hv₀_tr
    exact ⟨i, fun ha => hi ((isAlgebraic_algHom_iff sc.toAlgHom sc.injective).mp ha)⟩
  have hv_const := constants_eq_general h1.1 hv_zero hv_tr
  have hsc_coords : ∀ w ∈ coords v₀, sc w ∈ coords v := by
    intro w hw
    induction hw using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
    | algebraMap r =>
      have hQK₀ : algebraMap ℚ M₀ r = algebraMap K M₀ (algebraMap ℚ K r) :=
        RingHom.congr_fun (Subsingleton.elim (algebraMap ℚ M₀)
          ((algebraMap K M₀).comp (algebraMap ℚ K))) r
      have hQK : algebraMap ℚ MK r = algebraMap K MK (algebraMap ℚ K r) :=
        RingHom.congr_fun (Subsingleton.elim (algebraMap ℚ MK)
          ((algebraMap K MK).comp (algebraMap ℚ K))) r
      have hcomm : sc (algebraMap ℚ M₀ r) = algebraMap ℚ MK r := by
        rw [hQK₀, AlgEquiv.commutes, ← hQK]
      rw [hcomm]
      exact IntermediateField.algebraMap_mem _ r
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
    | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
  have hinv_eq : invDeriv AK BK (v i₀) = sc h₀ := by
    have hsc_inv := scaleCurveEquivTo_invDeriv hc_ne hA hB (v₀ i₀)
    change invDeriv AK BK (sc (v₀ i₀)) = sc h₀
    rw [hsc_inv, ← hc_eq, Algebra.smul_def, map_mul, AlgEquiv.commutes]
  have hinv_mem : invDeriv AK BK (v i₀) ∈ coords v := hinv_eq ▸ hsc_coords h₀ hh₀F
  have hinv_ne : invDeriv AK BK (v i₀) ≠ 0 := by
    rw [hinv_eq]
    exact (map_ne_zero sc).mpr hh₀_ne
  have hpure : ∀ σ : GalGroup v, ∃ t : EK.Point,
      σ (U EK) = translateAut AK BK t (U EK) ∧ σ (V EK) = translateAut AK BK t (V EK) := by
    intro σ
    obtain ⟨u, t, hu, _, _, hU, hV, hD⟩ := sigma_elliptic_action σ
    have hfix_v : σ (v i₀) = v i₀ :=
      (fixed_iff_general hv_full (v i₀)).mp (IntermediateField.subset_adjoin _ _ ⟨i₀, rfl⟩) σ
    have hfix_d : σ (invDeriv AK BK (v i₀)) = invDeriv AK BK (v i₀) :=
      (fixed_iff_general hv_full _).mp hinv_mem σ
    have h1' := hD (v i₀)
    rw [hfix_v, hfix_d] at h1'
    have hu1 : u = 1 := by
      have hmul : algebraMap K MK u⁻¹ * invDeriv AK BK (v i₀) =
          algebraMap K MK 1 * invDeriv AK BK (v i₀) := by
        rw [map_one, one_mul]; exact h1'.symm
      have hinv1 := (algebraMap K MK).injective (mul_right_cancel₀ hinv_ne hmul)
      simpa using congrArg Inv.inv hinv1
    rw [hu1, one_pow, map_one, one_mul] at hU hV
    exact ⟨t, hU, hV⟩
  choose cocycle hcocycle using hpure
  have hv_zero' : @MvPolynomial.aeval ℤ MK (Fin 2) _ _ (Ring.toIntAlgebra MK) v (poly l) = 0 :=
    (@aeval_map_int_eq MK _ (Ring.toIntAlgebra MK) _ v l).symm.trans
      ((aeval_map_int_eq v l).trans hv_zero)
  exact ⟨{
    A := A
    B := B
    isElliptic := hE_Q_ell
    M := MK
    instField := inferInstance
    instAlgK := inferInstance
    instAlgQ := inferInstance
    iso := AlgEquiv.refl
    v := v
    aeval_zero := hv_zero'
    full_v := hv_full
    exists_trans := hv_tr
    constants := hv_const
    cocycle := cocycle
    gal_U := fun σ => (hcocycle σ).1
    gal_V := fun σ => (hcocycle σ).2
  }⟩

set_option maxHeartbeats 600000 in
theorem exists_jacobian_data {l : Code} (h1 : one l) : Nonempty (JacobianData l) := by
  obtain ⟨dc⟩ := exists_descended_curve h1
  let _ : Field dc.M := dc.instField
  let _ : Algebra K dc.M := dc.instAlgK
  let _ : Algebra ℚ dc.M := dc.instAlgQ
  let A := dc.A
  let B := dc.B
  have hE_Q_ell : (shortCurve A B).IsElliptic := dc.isElliptic
  let AK := algebraMap ℚ K A
  let BK := algebraMap ℚ K B
  have hEK_ell : (shortCurve AK BK).IsElliptic := isElliptic_map_shortCurve (algebraMap ℚ K)
  let EK := (shortCurve AK BK).toAffine
  let MK := EK.FunctionField
  let G := GalGroup dc.v
  let σK (ρ : G) : MK ≃+* MK :=
    dc.iso.symm.toRingEquiv.trans (ρ.toRingEquiv.trans dc.iso.toRingEquiv)
  let gK (ρ : G) : K ≃ₐ[ℚ] K := galK ρ
  have hσK_const (ρ : G) (c : K) : σK ρ (algebraMap K MK c) = algebraMap K MK (gK ρ c) := by
    change dc.iso (ρ (dc.iso.symm (algebraMap K MK c))) = algebraMap K MK (galK ρ c)
    rw [AlgEquiv.commutes, galK_spec, AlgEquiv.commutes]
  have hfixA (ρ : G) : (σK ρ).toRingHom (algebraMap K MK AK) = algebraMap K MK AK := by
    change σK ρ (algebraMap K MK (algebraMap ℚ K A)) = algebraMap K MK (algebraMap ℚ K A)
    rw [hσK_const, AlgEquiv.commutes]
  have hfixB (ρ : G) : (σK ρ).toRingHom (algebraMap K MK BK) = algebraMap K MK BK := by
    change σK ρ (algebraMap K MK (algebraMap ℚ K B)) = algebraMap K MK (algebraMap ℚ K B)
    rw [hσK_const, AlgEquiv.commutes]
  have hσK_U (ρ : G) : σK ρ (U EK) = translateAut AK BK (dc.cocycle ρ) (U EK) := dc.gal_U ρ
  have hσK_V (ρ : G) : σK ρ (V EK) = translateAut AK BK (dc.cocycle ρ) (V EK) := dc.gal_V ρ
  have hσK_trans (σ τ : G) : (σK σ).toRingHom.comp (σK τ).toRingHom = (σK (τ.trans σ)).toRingHom := by
    ext z
    change dc.iso (σ (dc.iso.symm (dc.iso (τ (dc.iso.symm z))))) =
      dc.iso (σ (τ (dc.iso.symm z)))
    rw [dc.iso.symm_apply_apply]
  have hcocycle_mul (σ τ : G) :
      dc.cocycle (τ.trans σ) = dc.cocycle σ + pointMapAlg (gK σ).toAlgHom A B (dc.cocycle τ) := by
    have : CharZero MK := charZero_of_injective_algebraMap (algebraMap K MK).injective
    have : (shortCurve (algebraMap K MK AK) (algebraMap K MK BK)).IsElliptic :=
      isElliptic_map_shortCurve (algebraMap K MK)
    let gMap (ρ : G) := pointMapFix (σK ρ).toRingHom (hfixA ρ) (hfixB ρ)
    have hgMap_const (ρ : G) (P : EK.Point) :
        gMap ρ (constPoint AK BK P) = constPoint AK BK (pointMapAlg (gK ρ).toAlgHom A B P) := by
      cases P with
      | zero => rfl
      | some x y h =>
        dsimp only [gMap, constPoint]
        rw [pointMap_some, pointMapFix_some, pointMapAlg_some, pointMap_some]
        exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr
          ⟨hσK_const ρ x, hσK_const ρ y⟩
    have hgMap_gen (ρ : G) :
        gMap ρ (genPoint AK BK) = genPoint AK BK + constPoint AK BK (dc.cocycle ρ) := by
      rw [← translateAut_gen AK BK (dc.cocycle ρ)]
      dsimp only [gMap, genPoint]
      rw [pointMapFix_some, pointMapAlg_some]
      exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨hσK_U ρ, hσK_V ρ⟩
    have h1' : gMap σ (gMap τ (genPoint AK BK)) = gMap (τ.trans σ) (genPoint AK BK) := by
      rw [pointMapFix_comp]
      dsimp only [gMap]
      cases hgp : genPoint AK BK with
      | zero => rfl
      | some x y h =>
        rw [pointMapFix_some, pointMapFix_some]
        exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr
          ⟨RingHom.congr_fun (hσK_trans σ τ) x, RingHom.congr_fun (hσK_trans σ τ) y⟩
    rw [hgMap_gen τ, map_add, hgMap_gen σ, hgMap_const σ, hgMap_gen (τ.trans σ), add_assoc,
      ← map_add] at h1'
    exact (pointMap_injective (algebraMap K MK) AK BK (add_left_cancel h1')).symm
  let reflG : G := AlgEquiv.refl
  have hcocycle_refl : dc.cocycle reflG = 0 := by
    have : CharZero MK := charZero_of_injective_algebraMap (algebraMap K MK).injective
    have : (shortCurve (algebraMap K MK AK) (algebraMap K MK BK)).IsElliptic :=
      isElliptic_map_shortCurve (algebraMap K MK)
    have hU0 : translateAut AK BK (dc.cocycle reflG) (U EK) = U EK := by
      rw [← hσK_U reflG]
      change dc.iso (dc.iso.symm (U EK)) = U EK
      exact dc.iso.apply_symm_apply _
    have hV0 : translateAut AK BK (dc.cocycle reflG) (V EK) = V EK := by
      rw [← hσK_V reflG]
      change dc.iso (dc.iso.symm (V EK)) = V EK
      exact dc.iso.apply_symm_apply _
    have h1' : pointMapAlg (translateAut AK BK (dc.cocycle reflG)).toAlgHom AK BK
        (genPoint AK BK) = genPoint AK BK := by
      unfold genPoint
      rw [pointMapAlg_some]
      exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨hU0, hV0⟩
    rw [translateAut_gen] at h1'
    have h0 : constPoint AK BK (dc.cocycle reflG) = constPoint AK BK 0 := by
      rw [map_zero]
      exact add_left_cancel (by rw [add_zero]; exact h1')
    exact pointMap_injective (algebraMap K MK) AK BK h0
  let galAct (σ : G) (P : EK.Point) : EK.Point :=
    pointMapAlg (gK σ).toAlgHom A B P - dc.cocycle σ
  have hgalAct_refl (P : EK.Point) : galAct reflG P = P := by
    dsimp only [galAct]
    rw [hcocycle_refl, sub_zero]
    have hK : (gK reflG).toAlgHom = AlgHom.id ℚ K := by
      ext c
      apply (algebraMap K dc.M).injective
      change algebraMap K dc.M (galK (v := dc.v) AlgEquiv.refl c) = algebraMap K dc.M c
      rw [← galK_spec]
      rfl
    rw [hK, pointMapAlg_id]
  have hgalAct_trans (σ τ : G) (P : EK.Point) :
      galAct σ (galAct τ P) = galAct (τ.trans σ) P := by
    dsimp only [galAct]
    rw [map_sub, pointMapAlg_comp, hcocycle_mul σ τ]
    have hK : (gK σ).toAlgHom.comp (gK τ).toAlgHom = (gK (τ.trans σ)).toAlgHom := by
      ext c
      exact (DFunLike.congr_fun (galK_trans σ τ) c).symm
    rw [hK]
    abel
  have hcocycle_fin : (Set.range dc.cocycle).Finite := by
    have hUV_fin : (Set.range (fun σ : G => σK σ (U EK)) ×ˢ
        Set.range (fun σ : G => σK σ (V EK))).Finite := by
      have hU_fin : (Set.range (fun σ : G => σK σ (U EK))).Finite :=
        ((finite_conjugates_general dc.full_v (dc.iso.symm (U EK))).image dc.iso).subset
          (by rintro _ ⟨σ, rfl⟩; exact ⟨_, ⟨σ, rfl⟩, rfl⟩)
      have hV_fin : (Set.range (fun σ : G => σK σ (V EK))).Finite :=
        ((finite_conjugates_general dc.full_v (dc.iso.symm (V EK))).image dc.iso).subset
          (by rintro _ ⟨σ, rfl⟩; exact ⟨_, ⟨σ, rfl⟩, rfl⟩)
      exact hU_fin.prod hV_fin
    let φ : EK.Point → MK × MK := fun t => (translateAut AK BK t (U EK), translateAut AK BK t (V EK))
    have hφ_inj : Function.Injective φ := by
      intro t₁ t₂ h
      have hU := (Prod.mk.inj h).1
      have hV := (Prod.mk.inj h).2
      apply translateAut_injective AK BK
      ext z
      exact DFunLike.congr_fun
        (ellFunc_algHom_ext (translateAut AK BK t₁).toAlgHom (translateAut AK BK t₂).toAlgHom hU hV) z
    refine Set.Finite.of_finite_image (f := φ) ?_ (Set.injOn_of_injective hφ_inj)
    apply hUV_fin.subset
    rintro _ ⟨_, ⟨σ, rfl⟩, rfl⟩
    exact ⟨⟨σ, hσK_U σ⟩, ⟨σ, hσK_V σ⟩⟩
  have hgalPt_fin (P : EK.Point) : (Set.range (fun σ : G =>
      pointMapAlg (gK σ).toAlgHom A B P)).Finite := by
    cases P with
    | zero =>
      apply (Set.finite_singleton (0 : EK.Point)).subset
      rintro _ ⟨σ, rfl⟩
      exact rfl
    | some x y h =>
      let coordsPt : EK.Point → Option (K × K)
        | .zero => none
        | .some a b _ => some (a, b)
      have hcoords_inj : Function.Injective coordsPt := by
        rintro (_ | ⟨a₁, b₁, h₁⟩) (_ | ⟨a₂, b₂, h₂⟩) heq
        · rfl
        · simp [coordsPt] at heq
        · simp [coordsPt] at heq
        · simp only [coordsPt, Option.some.injEq, Prod.mk.injEq] at heq
          exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr heq
      have hroots : ((minpoly ℚ x).rootSet K ×ˢ (minpoly ℚ y).rootSet K).Finite :=
        (Polynomial.rootSet_finite (minpoly ℚ x) K).prod (Polynomial.rootSet_finite (minpoly ℚ y) K)
      refine Set.Finite.of_finite_image (f := coordsPt) ?_ (Set.injOn_of_injective hcoords_inj)
      apply (hroots.image Option.some).subset
      rintro _ ⟨_, ⟨σ, rfl⟩, rfl⟩
      dsimp only
      rw [pointMapAlg_some]
      refine ⟨(gK σ x, gK σ y), ⟨?_, ?_⟩, rfl⟩
      · exact Polynomial.mem_rootSet.mpr ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral x), by
          rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]⟩
      · exact Polynomial.mem_rootSet.mpr ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral y), by
          rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]⟩
  have horb_fin (P : EK.Point) : (Set.range (fun σ : G => galAct σ P)).Finite := by
    apply ((hgalPt_fin P).prod hcocycle_fin |>.image (fun pq : EK.Point × EK.Point => pq.1 - pq.2)).subset
    rintro _ ⟨σ, rfl⟩
    exact ⟨(pointMapAlg (gK σ).toAlgHom A B P, dc.cocycle σ), ⟨⟨σ, rfl⟩, ⟨σ, rfl⟩⟩, rfl⟩
  let orbit (P : EK.Point) : Finset EK.Point := (horb_fin P).toFinset
  have horb_self (P : EK.Point) : P ∈ orbit P :=
    (horb_fin P).mem_toFinset.mpr ⟨reflG, hgalAct_refl P⟩
  have horb_inv (P : EK.Point) (σ : G) (Q : EK.Point) (hQ : Q ∈ orbit P) :
      galAct σ Q ∈ orbit P := by
    obtain ⟨τ, rfl⟩ := (horb_fin P).mem_toFinset.mp hQ
    exact (horb_fin P).mem_toFinset.mpr ⟨τ.trans σ, (hgalAct_trans σ τ P).symm⟩
  have hEK_inf : Infinite EK.Point := shortCurve_points_infinite AK BK
  let D₁ : Finset EK.Point := orbit 0
  have hD₁_card : 1 ≤ D₁.card := Finset.card_pos.mpr ⟨0, horb_self 0⟩
  obtain ⟨P₂, hP₂⟩ := Infinite.exists_notMem_finset D₁
  let D₂ : Finset EK.Point := D₁ ∪ orbit P₂
  have hD₂_card : 2 ≤ D₂.card := by
    have hsub : insert P₂ D₁ ⊆ D₂ := Finset.insert_subset (Finset.mem_union_right _ (horb_self P₂))
      Finset.subset_union_left
    have h1' := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hP₂] at h1'
    omega
  obtain ⟨P₃, hP₃⟩ := Infinite.exists_notMem_finset D₂
  let D : Finset EK.Point := D₂ ∪ orbit P₃
  have hD_card : 3 ≤ D.card := by
    have hsub : insert P₃ D₂ ⊆ D := Finset.insert_subset (Finset.mem_union_right _ (horb_self P₃))
      Finset.subset_union_left
    have h1' := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hP₃] at h1'
    omega
  have hD_inv (σ : G) (P : EK.Point) (hP : P ∈ D) : galAct σ P ∈ D := by
    rcases Finset.mem_union.mp hP with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1' | h2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (horb_inv 0 σ P h1'))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (horb_inv P₂ σ P h2))
    · exact Finset.mem_union_right _ (horb_inv P₃ σ P h3)
  let Q_D : EK.Point := ∑ P ∈ D, P
  have hphi_exists : ∃ (phiX phiY : MK),
      phiY ^ 2 = phiX ^ 3 + algebraMap K MK AK * phiX + algebraMap K MK BK ∧
      Transcendental K phiX ∧
      (∃ hns, jacPhiPoint hE_Q_ell D = .some phiX phiY hns) ∧
      (∀ σ : G, σK σ phiX = phiX ∧ σK σ phiY = phiY) := by
    have : CharZero MK := charZero_of_injective_algebraMap (algebraMap K MK).injective
    have : (shortCurve (algebraMap K MK AK) (algebraMap K MK BK)).IsElliptic :=
      isElliptic_map_shortCurve (algebraMap K MK)
    let PhiPt : (shortCurve (algebraMap K MK AK) (algebraMap K MK BK)).toAffine.Point :=
      D.card • genPoint AK BK - constPoint AK BK Q_D
    have hPhi_deriv : HasDeriv (a := AK) (b := BK) (invFieldDeriv AK BK) (D.card : K) PhiPt := by
      have h1' := hasDeriv_nsmul (invFieldDeriv AK BK) (hasDeriv_gen (a := AK) (b := BK)) D.card
      have h2' := hasDeriv_neg (invFieldDeriv AK BK) (hasDeriv_const (invFieldDeriv AK BK) Q_D)
      have h3' := hasDeriv_add (invFieldDeriv AK BK) h1' h2'
      dsimp only [PhiPt, constPoint]
      rw [sub_eq_add_neg]
      simpa only [mul_one, neg_zero, add_zero] using h3'
    have hm_ne : (D.card : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    obtain ⟨phiX, phiY, hphi_ns, hphi_eq, hphiX_tr⟩ :=
      hasDeriv_ne_zero_is_some (invFieldDeriv AK BK) hm_ne hPhi_deriv
    have hphi_eqn : phiY ^ 2 = phiX ^ 3 + algebraMap K MK AK * phiX + algebraMap K MK BK :=
      (shortCurve_nonsingular_iff phiX phiY).mp hphi_ns
    refine ⟨phiX, phiY, hphi_eqn, hphiX_tr, ⟨hphi_ns, hphi_eq⟩, ?_⟩
    intro σ
    let gMap := pointMapFix (σK σ).toRingHom (hfixA σ) (hfixB σ)
    have hgMap_const (P : EK.Point) :
        gMap (constPoint AK BK P) = constPoint AK BK (pointMapAlg (gK σ).toAlgHom A B P) := by
      cases P with
      | zero => rfl
      | some x y h =>
        dsimp only [gMap, constPoint]
        rw [pointMap_some, pointMapFix_some, pointMapAlg_some, pointMap_some]
        exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨hσK_const σ x, hσK_const σ y⟩
    have hgMap_gen :
        gMap (genPoint AK BK) = genPoint AK BK + constPoint AK BK (dc.cocycle σ) := by
      rw [← translateAut_gen AK BK (dc.cocycle σ)]
      dsimp only [gMap, genPoint]
      rw [pointMapFix_some, pointMapAlg_some]
      exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨hσK_U σ, hσK_V σ⟩
    have hPhi_fix : gMap PhiPt = PhiPt := by
      dsimp only [PhiPt]
      rw [map_sub, map_nsmul, hgMap_gen, hgMap_const, smul_add, add_sub_assoc,
        sub_eq_add_neg (D.card • genPoint AK BK)]
      congr 1
      rw [← map_nsmul, ← map_sub, ← map_neg]
      congr 1
      have hsum_gal : pointMapAlg (gK σ).toAlgHom A B Q_D =
          ∑ P ∈ D, pointMapAlg (gK σ).toAlgHom A B P := map_sum _ _ _
      have hsum_act : ∑ P ∈ D, galAct σ P = Q_D := by
        refine Finset.sum_bij (fun P _ => galAct σ P) (fun P hP => hD_inv σ P hP) ?_ ?_
          (fun _ _ => rfl)
        · intro P₁ _ P₂ _ heq
          have h' := congrArg (galAct σ.symm) heq
          rw [hgalAct_trans, hgalAct_trans, AlgEquiv.self_trans_symm, hgalAct_refl, hgalAct_refl] at h'
          exact h'
        · intro Q hQ
          refine ⟨galAct σ.symm Q, hD_inv σ.symm Q hQ, ?_⟩
          rw [hgalAct_trans, AlgEquiv.symm_trans_self, hgalAct_refl]
      have hsub_sum : ∑ P ∈ D, galAct σ P =
          (∑ P ∈ D, pointMapAlg (gK σ).toAlgHom A B P) - D.card • dc.cocycle σ := by
        dsimp only [galAct]
        rw [Finset.sum_sub_distrib, Finset.sum_const]
      have hcomb : Q_D = (∑ P ∈ D, pointMapAlg (gK σ).toAlgHom A B P) - D.card • dc.cocycle σ :=
        hsum_act.symm.trans hsub_sum
      rw [hsum_gal, hcomb]
      abel
    rw [hphi_eq] at hPhi_fix
    dsimp only [gMap] at hPhi_fix
    rw [pointMapFix_some, WeierstrassCurve.Affine.Point.some.injEq] at hPhi_fix
    exact hPhi_fix
  obtain ⟨phiX, phiY, hphi_eqn, hphiX_tr, hphi_eq, hphi_fix⟩ := hphi_exists
  let phiXM : dc.M := dc.iso.symm phiX
  let phiYM : dc.M := dc.iso.symm phiY
  have hphiX_mem : phiXM ∈ coords dc.v := by
    apply (fixed_iff_general dc.full_v _).mpr
    intro σ
    apply dc.iso.injective
    have h1' := (hphi_fix σ).1
    simpa only [phiXM, σK, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv,
      dc.iso.apply_symm_apply] using h1'
  have hphiY_mem : phiYM ∈ coords dc.v := by
    apply (fixed_iff_general dc.full_v _).mpr
    intro σ
    apply dc.iso.injective
    have h1' := (hphi_fix σ).2
    simpa only [phiYM, σK, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv,
      dc.iso.apply_symm_apply] using h1'
  have hphi_eqnM : phiYM ^ 2 = phiXM ^ 3 + algebraMap K dc.M AK * phiXM + algebraMap K dc.M BK := by
    apply dc.iso.injective
    simpa only [phiXM, phiYM, map_pow, map_add, map_mul, AlgEquiv.commutes,
      dc.iso.apply_symm_apply] using hphi_eqn
  have hphiX_trM : Transcendental K phiXM := by
    intro ha
    have h1' : IsAlgebraic K (dc.iso phiXM) :=
      (isAlgebraic_algHom_iff dc.iso.toAlgHom dc.iso.injective).mpr ha
    rw [show dc.iso phiXM = phiX from dc.iso.apply_symm_apply phiX] at h1'
    exact hphiX_tr h1'
  have hphi_ptM : ∃ hns, jacPhiPoint hE_Q_ell D = .some (dc.iso phiXM) (dc.iso phiYM) hns := by
    obtain ⟨hns, hpt⟩ := hphi_eq
    refine ⟨by simpa only [phiXM, phiYM, dc.iso.apply_symm_apply] using hns, ?_⟩
    simpa only [phiXM, phiYM, dc.iso.apply_symm_apply] using hpt
  exact ⟨{
    A := A
    B := B
    isElliptic := hE_Q_ell
    M := dc.M
    instField := dc.instField
    instAlgK := dc.instAlgK
    instAlgQ := dc.instAlgQ
    iso := dc.iso
    v := dc.v
    aeval_zero := dc.aeval_zero
    full_v := dc.full_v
    exists_trans := dc.exists_trans
    constants := dc.constants
    cocycle := dc.cocycle
    gal_U := dc.gal_U
    gal_V := dc.gal_V
    D := D
    D_card := hD_card
    D_inv := hD_inv
    phiX := phiXM
    phiY := phiYM
    phiX_mem := hphiX_mem
    phiY_mem := hphiY_mem
    phi_eqn := hphi_eqnM
    phiX_trans := hphiX_trM
    phi_pt := hphi_ptM
  }⟩

lemma translateAut_comm_gal {l : Code} (data : JacobianData l)
    (T : (shortCurve data.A data.B).toAffine.Point)
    (σ : @GalGroup data.M data.instField data.instAlgQ data.v) :
    let _ : Field data.M := data.instField
    let _ : Algebra K data.M := data.instAlgK
    let _ : Algebra ℚ data.M := data.instAlgQ
    have : (shortCurve data.A data.B).IsElliptic := data.isElliptic
    have : (shortCurve (algebraMap ℚ K data.A) (algebraMap ℚ K data.B)).IsElliptic :=
      isElliptic_map_shortCurve (algebraMap ℚ K)
    let TK := pointMap (algebraMap ℚ K) data.A data.B T
    ∀ z : data.M, σ (data.iso.symm (jacTranslateAut data.isElliptic TK (data.iso z))) =
      data.iso.symm (jacTranslateAut data.isElliptic TK (data.iso (σ z))) := by
  let _ : Field data.M := data.instField
  let _ : Algebra K data.M := data.instAlgK
  let _ : Algebra ℚ data.M := data.instAlgQ
  have : (shortCurve data.A data.B).IsElliptic := data.isElliptic
  let AK := algebraMap ℚ K data.A
  let BK := algebraMap ℚ K data.B
  have : (shortCurve AK BK).IsElliptic := isElliptic_map_shortCurve (algebraMap ℚ K)
  let EK := (shortCurve AK BK).toAffine
  let MK := EK.FunctionField
  let σK : MK ≃+* MK := data.iso.symm.toRingEquiv.trans (σ.toRingEquiv.trans data.iso.toRingEquiv)
  let gK : K ≃ₐ[ℚ] K := galK σ
  have hσK_const (c : K) : σK (algebraMap K MK c) = algebraMap K MK (gK c) := by
    change data.iso (σ (data.iso.symm (algebraMap K MK c))) = algebraMap K MK (galK σ c)
    rw [AlgEquiv.commutes, galK_spec, AlgEquiv.commutes]
  have hfixA : σK.toRingHom (algebraMap K MK AK) = algebraMap K MK AK := by
    change σK (algebraMap K MK (algebraMap ℚ K data.A)) = algebraMap K MK (algebraMap ℚ K data.A)
    rw [hσK_const, AlgEquiv.commutes]
  have hfixB : σK.toRingHom (algebraMap K MK BK) = algebraMap K MK BK := by
    change σK (algebraMap K MK (algebraMap ℚ K data.B)) = algebraMap K MK (algebraMap ℚ K data.B)
    rw [hσK_const, AlgEquiv.commutes]
  have : CharZero MK := charZero_of_injective_algebraMap (algebraMap K MK).injective
  have : (shortCurve (algebraMap K MK AK) (algebraMap K MK BK)).IsElliptic :=
    isElliptic_map_shortCurve (algebraMap K MK)
  let TK := pointMap (algebraMap ℚ K) data.A data.B T
  let τ := translateAut AK BK TK
  have hgen_eq :
      pointMapFix σK.toRingHom hfixA hfixB
        (pointMapAlg τ.toAlgHom AK BK (genPoint AK BK)) =
      pointMapAlg τ.toAlgHom AK BK
        (pointMapFix σK.toRingHom hfixA hfixB (genPoint AK BK)) := by
    have hg_gen : pointMapFix σK.toRingHom hfixA hfixB (genPoint AK BK) =
        genPoint AK BK + constPoint AK BK (data.cocycle σ) := by
      rw [← translateAut_gen AK BK (data.cocycle σ)]
      unfold genPoint
      rw [pointMapFix_some, pointMapAlg_some]
      exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨data.gal_U σ, data.gal_V σ⟩
    have hg_const : pointMapFix σK.toRingHom hfixA hfixB (constPoint AK BK TK) =
        constPoint AK BK TK := by
      have hTK_fix : pointMapAlg gK.toAlgHom data.A data.B TK = TK :=
        pointMapAlg_const gK.toAlgHom data.A data.B T
      cases hT : TK with
      | zero => rfl
      | some x y h =>
        have hx : gK x = x ∧ gK y = y := by
          rw [hT, pointMapAlg_some, WeierstrassCurve.Affine.Point.some.injEq] at hTK_fix
          exact hTK_fix
        dsimp only [constPoint]
        rw [pointMap_some, pointMapFix_some]
        refine (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨?_, ?_⟩
        · change σK (algebraMap K MK x) = algebraMap K MK x
          rw [hσK_const, hx.1]
        · change σK (algebraMap K MK y) = algebraMap K MK y
          rw [hσK_const, hx.2]
    have hτ_const : pointMapAlg τ.toAlgHom AK BK (constPoint AK BK (data.cocycle σ)) =
        constPoint AK BK (data.cocycle σ) :=
      pointMapAlg_const τ.toAlgHom AK BK (data.cocycle σ)
    rw [translateAut_gen, map_add, hg_gen, hg_const, map_add, translateAut_gen, hτ_const]
    abel
  unfold genPoint at hgen_eq
  rw [pointMapAlg_some, pointMapFix_some, pointMapFix_some, pointMapAlg_some,
    WeierstrassCurve.Affine.Point.some.injEq] at hgen_eq
  have hring : σK.toRingHom.comp τ.toRingEquiv.toRingHom =
      τ.toRingEquiv.toRingHom.comp σK.toRingHom := by
    apply ellFunc_ringHom_ext
    · intro c
      change σK (τ (algebraMap K MK c)) = τ (σK (algebraMap K MK c))
      rw [AlgEquiv.commutes, hσK_const, AlgEquiv.commutes]
    · exact hgen_eq.1
    · exact hgen_eq.2
  dsimp only
  intro z
  apply data.iso.injective
  have h1' : data.iso (σ (data.iso.symm (τ (data.iso z)))) =
      τ (data.iso (σ (data.iso.symm (data.iso z)))) := RingHom.congr_fun hring (data.iso z)
  rw [data.iso.symm_apply_apply] at h1'
  rw [data.iso.apply_symm_apply]
  exact h1'

def actAut {l : Code} (data : JacobianData l)
    (T : (shortCurve data.A data.B).toAffine.Point) :
    letI : Field data.M := data.instField
    letI : Algebra ℚ data.M := data.instAlgQ
    coords data.v ≃ₐ[ℚ] coords data.v := by
  letI : Field data.M := data.instField
  letI : Algebra K data.M := data.instAlgK
  letI : Algebra ℚ data.M := data.instAlgQ
  have : (shortCurve data.A data.B).IsElliptic := data.isElliptic
  let AK := algebraMap ℚ K data.A
  let BK := algebraMap ℚ K data.B
  have : (shortCurve AK BK).IsElliptic := isElliptic_map_shortCurve (algebraMap ℚ K)
  let EK := (shortCurve AK BK).toAffine
  let MK := EK.FunctionField
  let TK := pointMap (algebraMap ℚ K) data.A data.B T
  let actM (S : (shortCurve data.A data.B).toAffine.Point) : data.M ≃ₐ[K] data.M :=
    data.iso.trans ((jacTranslateAut data.isElliptic (pointMap (algebraMap ℚ K) data.A data.B S)).trans
      data.iso.symm)
  have hmem (S : (shortCurve data.A data.B).toAffine.Point) (z : coords data.v) :
      actM S (z : data.M) ∈ coords data.v := by
    apply (fixed_iff_general data.full_v _).mpr
    intro σ
    exact (translateAut_comm_gal data S σ z).trans (congrArg (actM S)
      ((fixed_iff_general data.full_v _).mp z.property σ))
  refine
    { toFun := fun z => ⟨actM T z, hmem T z⟩
      invFun := fun z => ⟨actM (-T) z, hmem (-T) z⟩
      left_inv := fun z => Subtype.ext (by
        change data.iso.symm (translateAut AK BK _ (data.iso (data.iso.symm (translateAut AK BK TK (data.iso z))))) = z
        rw [data.iso.apply_symm_apply, translateAut_apply_apply, ← map_add, add_neg_cancel,
          map_zero, translateAut_zero]
        exact data.iso.symm_apply_apply z)
      right_inv := fun z => Subtype.ext (by
        change data.iso.symm (translateAut AK BK TK (data.iso (data.iso.symm (translateAut AK BK _ (data.iso z))))) = z
        rw [data.iso.apply_symm_apply, translateAut_apply_apply, ← map_add, neg_add_cancel,
          map_zero, translateAut_zero]
        exact data.iso.symm_apply_apply z)
      map_mul' := fun x y => Subtype.ext (map_mul _ _ _)
      map_add' := fun x y => Subtype.ext (map_add _ _ _)
      commutes' := fun r => Subtype.ext (by
        dsimp only
        have hcoe : ((algebraMap ℚ (coords data.v) r : coords data.v) : data.M) =
            algebraMap ℚ data.M r :=
          (IsScalarTower.algebraMap_apply ℚ (coords data.v) data.M r).symm
        rw [hcoe]
        have hQK : algebraMap ℚ data.M r = algebraMap K data.M (algebraMap ℚ K r) :=
          RingHom.congr_fun (Subsingleton.elim (algebraMap ℚ data.M)
            ((algebraMap K data.M).comp (algebraMap ℚ K))) r
        rw [hQK, AlgEquiv.commutes]) }

set_option maxHeartbeats 400000 in
lemma actAut_phi_eq {l : Code} (data : JacobianData l)
    (T : (shortCurve data.A data.B).toAffine.Point) :
    have : (shortCurve data.A data.B).IsElliptic := data.isElliptic
    let AK := algebraMap ℚ K data.A
    let BK := algebraMap ℚ K data.B
    have : (shortCurve AK BK).IsElliptic := isElliptic_map_shortCurve (algebraMap ℚ K)
    let EK := (shortCurve AK BK).toAffine
    let MK := EK.FunctionField
    have : CharZero MK := charZero_of_injective_algebraMap (algebraMap K MK).injective
    have : (shortCurve (algebraMap K MK AK) (algebraMap K MK BK)).IsElliptic :=
      isElliptic_map_shortCurve (algebraMap K MK)
    let TK := pointMap (algebraMap ℚ K) data.A data.B T
    have hphi_eq : data.iso data.phiY ^ 2 = data.iso data.phiX ^ 3 +
        algebraMap K MK AK * data.iso data.phiX + algebraMap K MK BK := by
      let _ : Field data.M := data.instField
      let _ : Algebra K data.M := data.instAlgK
      have h1' := congrArg data.iso data.phi_eqn
      simpa only [map_pow, map_add, map_mul, AlgEquiv.commutes] using h1'
    let phiPt : (shortCurve (algebraMap K MK AK) (algebraMap K MK BK)).toAffine.Point :=
      .some (data.iso data.phiX) (data.iso data.phiY)
        ((shortCurve_nonsingular_iff (data.iso data.phiX) (data.iso data.phiY)).mpr hphi_eq)
    pointMapAlg (translateAut AK BK TK).toAlgHom AK BK phiPt =
      phiPt + constPoint AK BK (data.D.card • TK) := by
  dsimp only
  have : (shortCurve data.A data.B).IsElliptic := data.isElliptic
  let AK := algebraMap ℚ K data.A
  let BK := algebraMap ℚ K data.B
  have : (shortCurve AK BK).IsElliptic := isElliptic_map_shortCurve (algebraMap ℚ K)
  let EK := (shortCurve AK BK).toAffine
  let MK := EK.FunctionField
  have : CharZero MK := charZero_of_injective_algebraMap (algebraMap K MK).injective
  have : (shortCurve (algebraMap K MK AK) (algebraMap K MK BK)).IsElliptic :=
    isElliptic_map_shortCurve (algebraMap K MK)
  let TK := pointMap (algebraMap ℚ K) data.A data.B T
  obtain ⟨hns, hpt⟩ := data.phi_pt
  have hpt' : (WeierstrassCurve.Affine.Point.some (data.iso data.phiX) (data.iso data.phiY) hns :
      (shortCurve (algebraMap K MK AK) (algebraMap K MK BK)).toAffine.Point) =
      data.D.card • genPoint AK BK - constPoint AK BK (∑ P ∈ data.D, P) := hpt.symm
  have hτ_const : pointMapAlg (translateAut AK BK TK).toAlgHom AK BK
      (constPoint AK BK (∑ P ∈ data.D, P)) = constPoint AK BK (∑ P ∈ data.D, P) :=
    pointMapAlg_const (translateAut AK BK TK).toAlgHom AK BK (∑ P ∈ data.D, P)
  rw [hpt', map_sub, map_nsmul, translateAut_gen AK BK TK, hτ_const, smul_add, map_nsmul]
  abel

end JacobianDescentMain

end Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent
