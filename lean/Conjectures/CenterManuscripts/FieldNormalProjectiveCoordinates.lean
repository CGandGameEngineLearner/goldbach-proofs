import Mathlib

noncomputable section
namespace Coord

def GoodParam (K : Type) {F : Type} [Field K] [Field F] [Algebra K F] (t : F) :=
  Transcendental K t ∧ FiniteDimensional (IntermediateField.adjoin K ({t} : Set F)) F

/- The fractional ideal argument below generalizes the argument of
   @weixu-cestbon in goldbach-proofs FieldIntegralClosure, 47ea167b4c
   (Apache-2.0), from rings of integers to arbitrary Dedekind domains. -/
lemma overRingAux {K F O : Type} [Field K] [Field F] [Algebra K F] [CommRing O]
    [IsDedekindDomain O] [Algebra O F] [IsFractionRing O F]
    (R : Subalgebra K F) (hO : ∀ o : O, algebraMap O F o ∈ R) (x : F)
    (hx : IsIntegral R x) : x ∈ R := by
  classical

  let M := Algebra.adjoin R ({x} : Set F)
  have xm : x ∈ M := Algebra.subset_adjoin (Set.mem_singleton x)
  obtain ⟨t, ht⟩ := hx.fg_adjoin_singleton
  change Submodule.span R (↑t : Set F) = M.toSubmodule at ht
  let U := insert (1 : F) t
  let S := nonZeroDivisors O
  let J : FractionalIdeal S F :=
    ⟨Submodule.span O (↑U : Set F), FractionalIdeal.isFractional_of_fg (S := S) ⟨U, rfl⟩⟩
  have j1 : (1 : F) ∈ J := Submodule.subset_span
    (show (1 : F) ∈ (↑U : Set F) from Finset.mem_insert_self _ _)
  have j0 : J ≠ 0 := fun h => one_ne_zero (FractionalIdeal.eq_zero_iff.mp h _ j1)
  have e : J * J⁻¹ = 1 := mul_inv_cancel₀ j0
  have ee : (1 : F) ∈ J * J⁻¹ := by rw [e]; exact FractionalIdeal.one_mem_one S
  suffices x * (1 : F) ∈ R by simpa using this
  refine FractionalIdeal.mul_induction_on (C := fun z : F => x*z ∈ R) ee ?_ ?_
  · intro j hj k hk
    change j ∈ Submodule.span O (↑U : Set F) at hj
    refine Submodule.span_induction (p := fun y _ => x*(y*k) ∈ R) ?_ (by simp) ?_ ?_ hj
    · intro u hu
      have um : u ∈ M := by
        rcases Finset.mem_insert.mp (show u ∈ insert (1 : F) t from hu) with rfl|hu
        · exact M.one_mem
        · change u ∈ M.toSubmodule
          rw [← ht]
          exact Submodule.subset_span hu
      have hxu : x*u ∈ Submodule.span R (↑t : Set F) := by rw [ht]; exact M.mul_mem xm um
      rw [← mul_assoc]
      refine Submodule.span_induction (p := fun y _ => y*k ∈ R) ?_ (by simp) ?_ ?_ hxu
      · intro v hv
        have vj : v ∈ J := Submodule.subset_span (show v ∈ (↑U : Set F) from Finset.mem_insert_of_mem hv)
        have vk := FractionalIdeal.mul_mem_mul vj hk
        rw [e] at vk
        obtain ⟨o, ho⟩ := (FractionalIdeal.mem_one_iff S).mp vk
        exact ho ▸ hO o
      · intro a b _ _ ha hb; rw [add_mul]; exact R.add_mem ha hb
      · intro a b _ hb; rw [Algebra.smul_def, mul_assoc]; exact R.mul_mem a.property hb
    · intro a b _ _ ha hb; rw [add_mul, mul_add]; exact R.add_mem ha hb
    · intro a b _ hb; rw [Algebra.smul_def, mul_assoc, mul_left_comm x]; exact R.mul_mem (hO a) hb
  · intro a b ha hb; rw [mul_add]; exact R.add_mem ha hb

lemma box {K F : Type} [Field K] [Field F] [Algebra K F] (S : Finset F) :
    ∃ T : Finset F, 1 ∈ T ∧ ∀ j ∈ T, j ≠ 0 → ∀ R : Subalgebra K F,
      (∀ y ∈ T, y / j ∈ R) → ∀ x ∈ S, x ∈ R ∨ x⁻¹ ∈ R := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨{1},by simp,by simp⟩
  | @insert a S _ ih =>
    obtain ⟨T,ht,h⟩ := ih
    refine ⟨T ∪ T.image (a * ·), Finset.mem_union_left _ ht, ?_⟩
    intro j hj hj0 R hr
    rcases Finset.mem_union.mp hj with h1|h2
    · have H := h j h1 hj0 R (fun y hy => hr y (Finset.mem_union_left _ hy))
      rw [Finset.forall_mem_insert]
      exact ⟨Or.inl (by simpa [hj0] using hr (a*j) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h1))),H⟩
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h2
    obtain ⟨ha,hb0⟩ := mul_ne_zero_iff.mp hj0
    rw [Finset.forall_mem_insert]
    refine ⟨Or.inr ?_, h b hb hb0 R ?_⟩
    · have he : b / (a*b) = a⁻¹ := by rw [div_mul_cancel_right₀ hb0]
      exact he ▸ hr b (Finset.mem_union_left _ hb)
    · intro y hy
      simpa only [mul_div_mul_left _ _ ha] using
        hr (a*y) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy))





open MvPolynomial
section
lemma mem_of_integral_inv {K F : Type} [Field K] [Field F] [Algebra K F]
    (R : Subalgebra K F) (x : F) (hx : IsIntegral R x) (hi : x⁻¹ ∈ R) : x ∈ R := by
  by_cases h : x = 0
  · rw [h]
    exact R.zero_mem
  let B := integralClosure R F
  let a : R := ⟨x⁻¹, hi⟩
  have inj : Function.Injective (algebraMap R B) := by
    intro u v huv
    exact Subtype.ext (congrArg (fun b : B => (b : F)) huv)
  haveI : IsLocalHom (algebraMap R B) :=
    (algebraMap_isIntegral_iff.mpr inferInstance).isLocalHom inj
  have hu : IsUnit a := by
    apply IsUnit.of_map (algebraMap R B)
    exact IsUnit.of_mul_eq_one (⟨x, hx⟩ : B) (Subtype.ext (inv_mul_cancel₀ h))
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp hu
  have e : x⁻¹ * (b : F) = 1 := congrArg (fun y : R => (y : F)) hb
  have eb : (b : F) = x := mul_left_cancel₀ (inv_ne_zero h) (e.trans (inv_mul_cancel₀ h).symm)
  exact eb ▸ b.property

-- The normalization and spanning argument adapts FieldPolePrincipalParts.lean, affine, by @carl-joseph-lee (745483129f, Apache-2.0).
open scoped IntermediateField.algebraAdjoinAdjoin in
lemma cover {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]
    (t : F) (h : GoodParam K t) :
    ∃ S : Finset F, ∀ R : Subalgebra K F, t ∈ R →
      (∀ x ∈ S, x ∈ R ∨ x⁻¹ ∈ R) →
      (∀ x : F, IsIntegral R x → x ∈ R) ∧
      (∀ E : IntermediateField K F, R ≤ E.toSubalgebra → E = ⊤) := by
  classical
  let A := Algebra.adjoin K ({t} : Set F)
  let L := IntermediateField.adjoin K ({t} : Set F)
  haveI : FiniteDimensional L F := h.2
  haveI : IsPrincipalIdealRing A := by
    unfold A
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact IsPrincipalIdealRing.of_surjective _ (Polynomial.aeval (R := K) t).rangeRestrict_surjective
  haveI : IsFractionRing A L := inferInstance
  haveI : IsScalarTower A L F := inferInstance
  let O := integralClosure A F
  haveI : IsDedekindDomain O := IsIntegralClosure.isDedekindDomain A L F O
  haveI : IsFractionRing O F := IsIntegralClosure.isFractionRing_of_finite_extension A L F O
  haveI : Module.Finite A O := IsIntegralClosure.finite A L F O
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := O)
  refine ⟨s.image (algebraMap O F), ?_⟩
  intro R ht hsR
  have le : A ≤ R := Algebra.adjoin_le (Set.singleton_subset_iff.mpr ht)
  have hO (c : O) : algebraMap O F c ∈ R := by
    have hc : c ∈ Submodule.span A (↑s : Set O) := by rw [hs]; trivial
    induction hc using Submodule.span_induction with
    | mem y hy =>
      rcases hsR _ (Finset.mem_image_of_mem (algebraMap O F) hy) with hm | hi
      · exact hm
      letI : Algebra A R := (Subalgebra.inclusion le).toAlgebra
      haveI : IsScalarTower A R F := IsScalarTower.of_algebraMap_eq fun _ => rfl
      exact mem_of_integral_inv R _ (IsIntegral.tower_top (R := A) y.property) hi
    | zero => rw [map_zero]; exact R.zero_mem
    | add x y _ _ hx hy => exact R.add_mem hx hy
    | smul r x _ hx =>
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply A O F]
      exact R.mul_mem (le r.property) hx
  refine ⟨overRingAux (O := O) R hO, ?_⟩
  intro E hE
  apply top_unique
  intro x _
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := O) x
  exact E.div_mem (hE (hO a)) (hE (hO b))



end

open MvPolynomial
section
/- Adapted from @rrnadesuwa, goldbach-proofs 9cf5ec83735a (Apache-2.0),
   lean/Conjectures/CenterManuscripts/FieldPlaceAffineModel.lean.
   Work directly with the given generic point and retain its parameter field. -/
namespace ParamAux
open MvPolynomial
variable {K : Type} [Field K]

private lemma irr (p : (MvPolynomial (Fin 2) K)) (h : Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) p)) :
    Irreducible p := by
  let f := algebraMap K (AlgebraicClosure K)
  have reflect (q : (MvPolynomial (Fin 2) K)) (u : IsUnit (MvPolynomial.map f q)) : IsUnit q := by
    obtain ⟨r,hu,eq⟩ := isUnit_iff_eq_C_of_isReduced.mp u
    have er : f (q.coeff 0) = r := by
      simpa [coeff_map] using congrArg (fun a : MvPolynomial (Fin 2) (AlgebraicClosure K) => a.coeff 0) eq
    refine isUnit_iff_eq_C_of_isReduced.mpr ⟨q.coeff 0,isUnit_iff_ne_zero.mpr ?_,?_⟩
    · intro e
      rw [e,map_zero] at er
      exact hu.ne_zero er.symm
    · apply map_injective f f.injective
      rw [eq,map_C,er]
  refine ⟨fun u => h.not_isUnit (u.map _),?_⟩
  intro a b e
  exact (h.isUnit_or_isUnit (by rw [e,map_mul])).imp (reflect a) (reflect b)

private lemma univariate (i j : Fin 2) (hij : j ≠ i) (r : Polynomial K) :
    degreeOf j (Polynomial.aeval (X i : (MvPolynomial (Fin 2) K)) r) = 0 := by
  induction r using Polynomial.induction_on' with
  | add r s hr hs =>
    rw [map_add]
    exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (by simp [hr,hs]))
  | monomial n a =>
    rw [Polynomial.aeval_monomial]
    apply Nat.eq_zero_of_le_zero
    exact (degreeOf_C_mul_le ((X i : (MvPolynomial (Fin 2) K))^n) j a).trans (degreeOf_X_pow_of_ne n hij).le

private lemma generic {A : Type} [CommRing A] [Algebra K A] (p : (MvPolynomial (Fin 2) K)) (hp : Irreducible p)
    (q : (MvPolynomial (Fin 2) K) →ₐ[K] A) (ker : ∀ r, q r = 0 → p ∣ r) :
    ¬ (IsAlgebraic K (q (X 0)) ∧ IsAlgebraic K (q (X 1))) := by
  intro ha
  have drop (i j : Fin 2) (hij : j ≠ i) (hi : IsAlgebraic K (q (X i))) :
      degreeOf j p = 0 := by
    obtain ⟨r,hr,e⟩ := hi
    rw [Polynomial.aeval_algHom_apply] at e
    have nz : Polynomial.aeval (X i : (MvPolynomial (Fin 2) K)) r ≠ 0 := by
      intro he
      apply hr
      apply transcendental_iff_injective.mp ((algebraicIndependent_X (Fin 2) K).transcendental i)
      rw [he,map_zero]
    obtain ⟨s,hs⟩ := ker _ e
    have ne : s ≠ 0 := by
      intro es
      rw [es,mul_zero] at hs
      exact nz hs
    have deg := univariate i j hij r
    rw [hs,degreeOf_mul_eq hp.ne_zero ne] at deg
    omega
  have ev : p.vars = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    apply mem_vars_iff_degreeOf_ne_zero.mp hi
    fin_cases i
    · exact drop 1 0 (by decide) ha.2
    · exact drop 0 1 (by decide) ha.1
  have eq := vars_eq_empty_iff_eq_C.mp ev
  have nz : p.coeff 0 ≠ 0 := by
    intro h
    rw [h,map_zero] at eq
    exact hp.ne_zero eq
  exact hp.not_isUnit (isUnit_iff_eq_C_of_isReduced.mpr ⟨_,isUnit_iff_ne_zero.mpr nz,eq⟩)

private theorem finite_over_parameter {F : Type} [Field F] [Algebra K F] (u v : F)
    (gen : IntermediateField.adjoin K ({u,v} : Set F) = ⊤)
    (hu : Transcendental K u)
    (hv : IsAlgebraic (IntermediateField.adjoin K ({u} : Set F)) v) :
    GoodParam K u := by
  let L := IntermediateField.adjoin K ({u} : Set F)
  have htop : IntermediateField.adjoin L ({v} : Set F) = ⊤ := by
    apply (IntermediateField.restrictScalars_eq_top_iff (K := K)).mp
    exact (IntermediateField.adjoin_simple_adjoin_simple K u v).trans gen
  have fin : FiniteDimensional L (IntermediateField.adjoin L ({v} : Set F)) :=
    IntermediateField.adjoin.finiteDimensional (isAlgebraic_iff_isIntegral.mp hv)
  rw [htop] at fin
  have hfin : FiniteDimensional L F :=
    IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  exact ⟨hu, hfin⟩

end ParamAux

lemma parameter {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]
    (p : MvPolynomial (Fin 2) K) (w : Fin 2 → F)
    (hp : Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) p))
    (hw : IntermediateField.adjoin K (Set.range w) = ⊤ ∧
      ∀ q : MvPolynomial (Fin 2) K, MvPolynomial.aeval w q = 0 ↔ p ∣ q) :
    ∃ t : F, t ≠ 0 ∧ GoodParam K t ∧ GoodParam K t⁻¹ := by
  have hirr := ParamAux.irr p hp
  have tr := ParamAux.generic p hirr (MvPolynomial.aeval w) (fun q => (hw.2 q).mp)
  simp only [MvPolynomial.aeval_X] at tr
  have hzero : MvPolynomial.aeval w p = 0 := (hw.2 p).mpr (dvd_refl p)
  have gen : IntermediateField.adjoin K ({w 0, w 1} : Set F) = ⊤ := by
    have hr : Set.range w = ({w 0, w 1} : Set F) := by
      ext a
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    rw [← hr]
    exact hw.1
  have dep (i j : Fin 2) (cover : insert j ({i} : Set (Fin 2)) = Set.univ)
      (hi : Transcendental K (w i)) :
      IsAlgebraic (IntermediateField.adjoin K ({w i} : Set F)) (w j) := by
    have ind : AlgebraicIndepOn K w {i} := by
      exact (algebraicIndependent_singleton_iff (⟨i, rfl⟩ : ({i} : Set (Fin 2)))).mpr hi
    by_contra h
    have extra : Transcendental (Algebra.adjoin K (w '' {i})) (w j) := by
      rw [Set.image_singleton]
      exact IntermediateField.transcendental_adjoin_iff.mp h
    have both := ind.insert extra
    rw [cover, AlgebraicIndepOn.univ] at both
    exact hirr.ne_zero (both.eq_zero_of_aeval_eq_zero p hzero)
  have one : ∃ t : F, GoodParam K t := by
    by_cases hx : IsAlgebraic K (w 0)
    · have hy : Transcendental K (w 1) := fun hy => tr ⟨hx, hy⟩
      exact ⟨w 1, ParamAux.finite_over_parameter (w 1) (w 0)
        (by rw [Set.pair_comm]; exact gen) hy
        (dep 1 0 (by ext i; fin_cases i <;> simp) hy)⟩
    · exact ⟨w 0, ParamAux.finite_over_parameter (w 0) (w 1) gen hx
        (dep 0 1 (by ext i; fin_cases i <;> simp) hx)⟩
  obtain ⟨t, ht⟩ := one
  refine ⟨t, ht.1.ne_zero, ht, fun h => ht.1 (IsAlgebraic.inv_iff.mp h), ?_⟩
  have he : IntermediateField.adjoin K ({t⁻¹} : Set F) =
      IntermediateField.adjoin K ({t} : Set F) := by
    apply le_antisymm
    · apply IntermediateField.adjoin_simple_le_iff.mpr
      exact inv_mem (IntermediateField.mem_adjoin_simple_self K t)
    · apply IntermediateField.adjoin_simple_le_iff.mpr
      simpa only [inv_inv] using inv_mem (IntermediateField.mem_adjoin_simple_self K t⁻¹)
  rw [he]
  exact ht.2


end

end Coord
open Coord


theorem Conjectures.CenterManuscripts.FieldNormalProjectiveCoordinates : (by
  classical
  exact ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (p : MvPolynomial (Fin 2) K) (w : Fin 2 → F), Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) p) → (IntermediateField.adjoin K (Set.range w) = ⊤ ∧ (∀ q : MvPolynomial (Fin 2) K, MvPolynomial.aeval w q = 0 ↔ p ∣ q)) → ∃ (n : ℕ) (Z : Fin n → F), (∃ j : Fin n, Z j ≠ 0 ∧ IntermediateField.adjoin K (Set.range (fun i => Z i / Z j)) = ⊤) ∧ ∀ j, Z j ≠ 0 → let R := Algebra.adjoin K (Set.range (fun i => Z i / Z j)); ∀ x : F, IsIntegral R x → x ∈ R) := by
  classical
  intro K F _ _ _ _ p w hp hw
  obtain ⟨t,ht,h₁,h₂⟩ := parameter p w hp hw
  obtain ⟨S,hS⟩ := cover t h₁
  obtain ⟨U,hU⟩ := cover t⁻¹ h₂
  obtain ⟨T,hT,hbox⟩ := box (K := K) (insert t (S ∪ U))
  let e : Fin T.card ≃ ↥T := T.equivFin.symm
  let Z : Fin T.card → F := fun i => (e i).1
  let A := fun j => Algebra.adjoin K (Set.range (fun i => Z i / Z j))
  have every (j : Fin T.card) (hj : Z j ≠ 0) :
      (∀ x : F, IsIntegral (A j) x → x ∈ A j) ∧
      (∀ E : IntermediateField K F, A j ≤ E.toSubalgebra → E = ⊤) := by
    have ratios (y : F) (hy : y ∈ T) : y / Z j ∈ A j := by
      obtain ⟨i,hi⟩ := e.surjective ⟨y,hy⟩
      exact Algebra.subset_adjoin ⟨i,by simp [Z,hi]⟩
    have decideSide := hbox (Z j) (e j).2 hj (A j) ratios
    rcases decideSide t (Finset.mem_insert_self _ _) with h|h
    · exact hS (A j) h (fun x hx => decideSide x
        (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)))
    · exact hU (A j) h (fun x hx => decideSide x
        (Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)))
  refine ⟨T.card,Z,?_,fun j hj => (every j hj).1⟩
  obtain ⟨j,hj⟩ := e.surjective ⟨1,hT⟩
  have nz : Z j ≠ 0 := by simp [Z,hj]
  refine ⟨j,nz,(every j nz).2 _ ?_⟩
  exact Algebra.adjoin_le (fun _ hx => IntermediateField.subset_adjoin K _ hx)

