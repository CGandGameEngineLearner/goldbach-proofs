import Mathlib

/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables over the Rationals,
   §5 (6a1c1f1dbf). The formulation in terms of valuation rings is from
   the Goldbach high-smooth-place-model statement, cf. AxiomMath/Mordell
   5678849972. We work directly with the affine coordinate ring. -/

namespace HH
open MvPolynomial
private abbrev Poly := MvPolynomial (Fin 2) ℚ
private abbrev Bar := AlgebraicClosure ℚ

private lemma irr (p : Poly) (h : Irreducible (MvPolynomial.map (algebraMap ℚ Bar) p)) :
    Irreducible p := by
  let f := algebraMap ℚ Bar
  have reflect (q : Poly) (u : IsUnit (MvPolynomial.map f q)) : IsUnit q := by
    obtain ⟨r,hu,eq⟩ := isUnit_iff_eq_C_of_isReduced.mp u
    have er : f (q.coeff 0) = r := by
      simpa [coeff_map] using congrArg (fun a : MvPolynomial (Fin 2) Bar => a.coeff 0) eq
    refine isUnit_iff_eq_C_of_isReduced.mpr ⟨q.coeff 0,isUnit_iff_ne_zero.mpr ?_,?_⟩
    · intro e
      rw [e,map_zero] at er
      exact hu.ne_zero er.symm
    · apply map_injective f f.injective
      rw [eq,map_C,er]
  refine ⟨fun u => h.not_isUnit (u.map _),?_⟩
  intro a b e
  exact (h.isUnit_or_isUnit (by rw [e,map_mul])).imp (reflect a) (reflect b)

private lemma univariate (i j : Fin 2) (hij : j ≠ i) (r : Polynomial ℚ) :
    degreeOf j (Polynomial.aeval (X i : Poly) r) = 0 := by
  induction r using Polynomial.induction_on' with
  | add r s hr hs =>
    rw [map_add]
    exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (by simp [hr,hs]))
  | monomial n a =>
    rw [Polynomial.aeval_monomial]
    apply Nat.eq_zero_of_le_zero
    exact (degreeOf_C_mul_le ((X i : Poly)^n) j a).trans (degreeOf_X_pow_of_ne n hij).le

private lemma generic {A : Type} [CommRing A] [Algebra ℚ A] (p : Poly) (hp : Irreducible p)
    (q : Poly →ₐ[ℚ] A) (ker : ∀ r, q r = 0 → p ∣ r) :
    ¬ (IsAlgebraic ℚ (q (X 0)) ∧ IsAlgebraic ℚ (q (X 1))) := by
  intro ha
  have drop (i j : Fin 2) (hij : j ≠ i) (hi : IsAlgebraic ℚ (q (X i))) :
      degreeOf j p = 0 := by
    obtain ⟨r,hr,e⟩ := hi
    rw [Polynomial.aeval_algHom_apply] at e
    have nz : Polynomial.aeval (X i : Poly) r ≠ 0 := by
      intro he
      apply hr
      apply transcendental_iff_injective.mp ((algebraicIndependent_X (Fin 2) ℚ).transcendental i)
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

private lemma eval_int {A : Type} [CommRing A] [Algebra ℚ A] (x : Fin 2 → A)
    (p : MvPolynomial (Fin 2) ℤ) :
    aeval x (MvPolynomial.map (Int.castRingHom ℚ) p) = aeval x p := by
  rw [aeval_def,eval₂_map,aeval_def,RingHom.ext_int ((algebraMap ℚ A).comp (Int.castRingHom ℚ)) (algebraMap ℤ A)]

private lemma fieldGen {A F : Type} [CommRing A] [IsDomain A] [Algebra ℚ A] [Field F]
    [Algebra ℚ F] [Algebra A F] [IsScalarTower ℚ A F] [IsFractionRing A F]
    (x : Fin 2 → A) (gen : Algebra.adjoin ℚ (Set.range x) = ⊤) :
    IntermediateField.adjoin ℚ ({algebraMap A F (x 0),algebraMap A F (x 1)} : Set F) = ⊤ := by
  let f := IsScalarTower.toAlgHom ℚ A F
  let E := IntermediateField.adjoin ℚ ({f (x 0),f (x 1)} : Set F)
  have sub : Algebra.adjoin ℚ (Set.range x) ≤ E.toSubalgebra.comap f := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    change f (x i) ∈ E
    apply IntermediateField.subset_adjoin
    fin_cases i <;> simp
  rw [gen] at sub
  have mem (a : A) : algebraMap A F a ∈ E := sub (Algebra.mem_top)
  apply top_unique
  intro t _
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (A := A) t
  exact E.div_mem (mem a) (mem b)
end HH

/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables over the Rationals,
   §5, v7.2, 6a1c1f1dbf, tex/query.tex, HighSmoothPlaceModel.
   We realize the localization at the evaluation kernel inside the given field.
   Principality of its maximal ideal gives the valuation property by Mathlib's
   Noetherian local domain criterion (DiscreteValuationRing/TFAE, Andrew Yang). -/

namespace HH

lemma liftPlace {A F : Type} [CommRing A] [IsDomain A] [Algebra ℚ A] [IsNoetherianRing A]
    [Field F] [Algebra ℚ F] [Algebra A F] [IsScalarTower ℚ A F] [IsFractionRing A F]
    (e : A →ₐ[ℚ] ℚ) (t : A) (ht : t ≠ 0) (he : e t = 0)
    (hdiv : ∀ a : A, e a = 0 → ∃ b : A, e b ≠ 0 ∧ t ∣ b*a) :
    ∃ (v : Subalgebra ℚ F) (_ : v ≠ ⊤) (_ : ∀ x : F, x ∈ v ∨ x⁻¹ ∈ v)
      (f : v →ₐ[ℚ] ℚ), ∀ a : A, ∃ h : algebraMap A F a ∈ v, f ⟨algebraMap A F a,h⟩ = e a := by
  classical
  let p := RingHom.ker e.toRingHom
  have hp : p.IsPrime := RingHom.ker_isPrime e.toRingHom
  let R := Localization.subalgebra F p.primeCompl p.primeCompl_le_nonZeroDivisors
  let : IsLocalRing R := IsLocalization.AtPrime.isLocalRing R p
  let : IsNoetherianRing R := IsLocalization.isNoetherianRing p.primeCompl R inferInstance
  have principal : (IsLocalRing.maximalIdeal R).IsPrincipal := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p R]
    refine ⟨⟨algebraMap A R t, le_antisymm ?_ ?_⟩⟩
    · apply Ideal.map_le_iff_le_comap.mpr
      intro a ha
      obtain ⟨b, hb, hba⟩ := hdiv a ha
      have u : IsUnit (algebraMap A R b) := IsLocalization.map_units R (⟨b, hb⟩ : p.primeCompl)
      change algebraMap A R a ∈ Ideal.span {algebraMap A R t}
      apply Ideal.mem_span_singleton.mpr
      apply u.dvd_mul_left.mp
      rw [← map_mul]
      exact map_dvd (algebraMap A R) hba
    · apply Submodule.span_le.mpr
      exact Set.singleton_subset_iff.mpr (Ideal.mem_map_of_mem _ (show t ∈ p from he))
  have vr : ValuationRing R :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain R).out 5 2).mp principal
  let v := R.restrictScalars ℚ
  have good : ∀ y : p.primeCompl, IsUnit (e.toRingHom y) :=
    fun y => isUnit_iff_ne_zero.mpr y.property
  let ev : R →+* ℚ := IsLocalization.lift good
  have eval_a (a : A) : ev (algebraMap A R a) = e a := IsLocalization.lift_eq good a
  have proper : v ≠ ⊤ := by
    intro h
    have hu : (algebraMap A F t)⁻¹ ∈ v := by rw [h]; trivial
    let u : R := ⟨_, hu⟩
    have hmul : algebraMap A R t * u = 1 := by
      apply Subtype.ext
      exact mul_inv_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective A F)).mpr ht)
    have habs := congrArg ev hmul
    rw [map_mul, eval_a, he, zero_mul, map_one] at habs
    exact zero_ne_one habs
  have valuation (x : F) : x ∈ v ∨ x⁻¹ ∈ v := by
    rcases ValuationRing.isInteger_or_isInteger R x with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact Or.inl (hr ▸ (show algebraMap R F r ∈ v from r.property))
    · exact Or.inr (hr ▸ (show algebraMap R F r ∈ v from r.property))
  let f : v →+* ℚ := ev
  refine ⟨v, proper, valuation, f.toRatAlgHom, fun a => ⟨R.algebraMap_mem a, ?_⟩⟩
  exact eval_a a

end HH

/- Source of the question: Taoyu Zhu, Hilbert's Tenth Problem in Two
   Variables over the Rationals, §5, v7.2 (6a1c1f1dbf).
   We compute two finite differences in A. Their values at the rational
   point give the derivatives, so a single denominator works on
   the entire kernel of evaluation. -/

namespace HH

open MvPolynomial

private theorem difference {A : Type} [CommRing A] [Algebra ℚ A]
    (x : Fin 2 → A) (e : A →ₐ[ℚ] ℚ) (p : MvPolynomial (Fin 2) ℚ) :
    ∃ u v : A, aeval x p - algebraMap ℚ A (e (aeval x p)) =
      (x 0 - algebraMap ℚ A (e (x 0))) * u + (x 1 - algebraMap ℚ A (e (x 1))) * v ∧
      e u = e (aeval x (pderiv 0 p)) ∧ e v = e (aeval x (pderiv 1 p)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, 0, ?_, ?_, ?_⟩ <;> simp
  | add p q hp hq =>
    obtain ⟨u, v, h, hu, hv⟩ := hp
    obtain ⟨r, s, k, hr, hs⟩ := hq
    refine ⟨u + r, v + s, ?_, ?_, ?_⟩
    · simp only [map_add]
      linear_combination h + k
    · simp only [map_add, hu, hr]
    · simp only [map_add, hv, hs]
  | mul_X p i hp =>
    obtain ⟨u, v, h, hu, hv⟩ := hp
    rcases (show i = 0 ∨ i = 1 from (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i) with rfl | rfl
    · refine ⟨u * x 0 + algebraMap ℚ A (e (aeval x p)), v * x 0, ?_, ?_, ?_⟩
      · simp only [map_mul, aeval_X]
        linear_combination x 0 * h
      · simp [hu, pderiv_X] <;> ring
      · simp [hv, pderiv_X] <;> ring
    · refine ⟨u * x 1, v * x 1 + algebraMap ℚ A (e (aeval x p)), ?_, ?_, ?_⟩
      · simp only [map_mul, aeval_X]
        linear_combination x 1 * h
      · simp [hu, pderiv_X] <;> ring
      · simp [hv, pderiv_X] <;> ring

private theorem eliminate {A : Type} [CommRing A] [IsDomain A] [Algebra ℚ A]
    (e : A →ₐ[ℚ] ℚ) (s t u v : A) (ht : e t = 0) (nz : ¬ (s = 0 ∧ t = 0))
    (rel : s * u + t * v = 0) (hu : e u ≠ 0)
    (span : ∀ a : A, e a = 0 → ∃ r w : A, a = s * r + t * w) :
    ∃ t : A, t ≠ 0 ∧ e t = 0 ∧ ∀ a : A, e a = 0 → ∃ b : A, e b ≠ 0 ∧ t ∣ b*a := by
  refine ⟨t, ?_, ht, ?_⟩
  · intro hz
    rw [hz, zero_mul, add_zero] at rel
    exact nz ⟨(mul_eq_zero.mp rel).resolve_right (fun h => hu (h ▸ map_zero e)), hz⟩
  · intro a ha
    obtain ⟨r,w,rfl⟩ := span a ha
    refine ⟨u, hu, u * w - r * v, ?_⟩
    linear_combination r * rel

theorem localParam {A : Type} [CommRing A] [IsDomain A] [Algebra ℚ A]
    (x : Fin 2 → A) (gen : Algebra.adjoin ℚ (Set.range x) = ⊤)
    (tr : ¬ (IsAlgebraic ℚ (x 0) ∧ IsAlgebraic ℚ (x 1)))
    (e : A →ₐ[ℚ] ℚ) (p : MvPolynomial (Fin 2) ℚ) (hp : aeval x p = 0)
    (reg : ∃ i : Fin 2, aeval (e ∘ x) (pderiv i p) ≠ 0) :
    ∃ t : A, t ≠ 0 ∧ e t = 0 ∧ ∀ a : A, e a = 0 → ∃ b : A, e b ≠ 0 ∧ t ∣ b*a := by
  let y := fun i => x i - algebraMap ℚ A (e (x i))
  have hy (i) : e (y i) = 0 := by simp [y]
  have nz : ¬ (y 0 = 0 ∧ y 1 = 0) := by
    rintro ⟨h0,h1⟩
    apply tr
    constructor
    · rw [sub_eq_zero.mp h0]
      exact isAlgebraic_algebraMap _
    · rw [sub_eq_zero.mp h1]
      exact isAlgebraic_algebraMap _
  have span (a : A) (ha : e a = 0) : ∃ r w : A, a = y 0 * r + y 1 * w := by
    have mem : a ∈ (aeval x : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] A).range := by
      rw [aeval_range, gen]
      trivial
    obtain ⟨q,hq⟩ := mem
    obtain ⟨r,w,h,_,_⟩ := difference x e q
    change aeval x q = a at hq
    rw [hq, ha, map_zero, sub_zero] at h
    exact ⟨r,w,h⟩
  obtain ⟨u,v,rel,hu,hv⟩ := difference x e p
  rw [hp, map_zero, map_zero, sub_zero] at rel
  rw [MvPolynomial.comp_aeval_apply] at hu hv
  obtain ⟨i,hi⟩ := reg
  fin_cases i
  · exact eliminate e (y 0) (y 1) u v (hy 1) nz rel.symm
      (fun h => hi (hu.symm.trans h)) span
  · refine eliminate e (y 1) (y 0) v u (hy 0) (fun h => nz h.symm)
      ((add_comm _ _).trans rel.symm) (fun h => hi (hv.symm.trans h)) ?_
    intro a ha
    obtain ⟨r,w,h⟩ := span a ha
    exact ⟨w,r,h.trans (add_comm _ _)⟩

end HH

/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables over the Rationals,
§5 (v7.2, commit 6a1c1f1dbf), tex/query.tex. The parameter argument below
uses algebraic independence of a pair to avoid choosing a projection in
advance. The coordinate which is transcendental generates the rational
function subfield. -/

namespace HH

open MvPolynomial

private theorem finite_over_parameter {K F : Type} [Field K] [Field F] [Algebra K F] (u v : F)
    (gen : IntermediateField.adjoin K ({u,v} : Set F) = ⊤)
    (hu : Transcendental K u)
    (hv : IsAlgebraic (IntermediateField.adjoin K ({u} : Set F)) v) :
    ∃ (_ : Algebra (RatFunc K) F) (_ : IsScalarTower K (RatFunc K) F),
      FiniteDimensional (RatFunc K) F := by
  let L := IntermediateField.adjoin K ({u} : Set F)
  have htop : IntermediateField.adjoin L ({v} : Set F) = ⊤ := by
    apply (IntermediateField.restrictScalars_eq_top_iff (K := K)).mp
    exact (IntermediateField.adjoin_simple_adjoin_simple K u v).trans gen
  have fin : FiniteDimensional L (IntermediateField.adjoin L ({v} : Set F)) :=
    IntermediateField.adjoin.finiteDimensional (isAlgebraic_iff_isIntegral.mp hv)
  rw [htop] at fin
  have hfin : FiniteDimensional L F :=
    IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  let e : RatFunc K ≃ₐ[K] L := RatFunc.algEquivOfTranscendental u hu
  let : Algebra (RatFunc K) L := e.toRingEquiv.toRingHom.toAlgebra
  let : Algebra (RatFunc K) F :=
    ((algebraMap L F).comp (algebraMap (RatFunc K) L)).toAlgebra
  have tower : IsScalarTower (RatFunc K) L F := .of_algebraMap_eq' rfl
  have base : Module.Finite (RatFunc K) L :=
    Module.Finite.of_surjective (Algebra.linearMap (RatFunc K) L) e.surjective
  have qt : IsScalarTower K (RatFunc K) F := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    change algebraMap K F a = ((e (algebraMap K (RatFunc K) a) : L) : F)
    rw [e.commutes]
    rfl
  exact ⟨inferInstance, qt, Module.Finite.trans L F⟩

theorem param {F : Type} [Field F] [Algebra ℚ F] (x y : F)
    (gen : IntermediateField.adjoin ℚ ({x,y} : Set F) = ⊤)
    (tr : ¬ (IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y))
    (p : MvPolynomial (Fin 2) ℚ) (hp : p ≠ 0) (hzero : aeval ![x,y] p = 0) :
    ∃ (_ : Algebra (RatFunc ℚ) F) (_ : IsScalarTower ℚ (RatFunc ℚ) F),
      FiniteDimensional (RatFunc ℚ) F := by
  let z : Fin 2 → F := ![x,y]
  have dep (i j : Fin 2) (cover : insert j ({i} : Set (Fin 2)) = Set.univ)
      (hi : Transcendental ℚ (z i)) :
      IsAlgebraic (IntermediateField.adjoin ℚ ({z i} : Set F)) (z j) := by
    have ind : AlgebraicIndepOn ℚ z {i} := by
      exact (algebraicIndependent_singleton_iff (⟨i, rfl⟩ : ({i} : Set (Fin 2)))).mpr hi
    by_contra h
    have extra : Transcendental (Algebra.adjoin ℚ (z '' {i})) (z j) := by
      rw [Set.image_singleton]
      exact IntermediateField.transcendental_adjoin_iff.mp h
    have both := ind.insert extra
    rw [cover, AlgebraicIndepOn.univ] at both
    exact hp (both.eq_zero_of_aeval_eq_zero p hzero)
  by_cases hx : IsAlgebraic ℚ x
  · have hy : Transcendental ℚ y := fun hy => tr ⟨hx, hy⟩
    exact finite_over_parameter y x (by rw [Set.pair_comm]; exact gen) hy
      (dep 1 0 (by ext i; fin_cases i <;> simp) hy)
  · exact finite_over_parameter x y gen hx (dep 0 1 (by ext i; fin_cases i <;> simp) hx)

end HH

open MvPolynomial
set_option maxHeartbeats 4000000 in
theorem Conjectures.CenterManuscripts.HighSmoothPlaceModel : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let root := fun l (x y : K) => MvPolynomial.aeval ![x,y] (poly l) = 0; let regular := fun l (x y : K) => ∃ i : Fin 2, MvPolynomial.aeval ![x,y] (MvPolynomial.pderiv i (poly l)) ≠ 0; let smooth := fun l => ∀ x y, root l x y → regular l x y; let V := fun (F : Type) [Field F] [Algebra ℚ F] => {v : Subalgebra ℚ F // v ≠ ⊤ ∧ ∀ x : F, x ∈ v ∨ x⁻¹ ∈ v}; ∀ l, high l → smooth l → ∃ (F : Type) (_hF : Field F) (_hQ : Algebra ℚ F) (_hR : Algebra (RatFunc ℚ) F) (_hT : IsScalarTower ℚ (RatFunc ℚ) F) (_hD : FiniteDimensional (RatFunc ℚ) F), ∃ x y : F, (MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y)) ∧ (∀ u ∈ Z l, ∃ (w : V F) (f : ↥w.1 →ₐ[ℚ] ℚ) (hx : x ∈ w.1) (hy : y ∈ w.1), f ⟨x,hx⟩ = u.1 ∧ f ⟨y,hy⟩ = u.2)) := by
  classical
  intro poly Z high K root regular smooth V l hl hs
  let p := MvPolynomial.map (Int.castRingHom ℚ) (poly l)
  have hp : Irreducible p := by
    apply HH.irr
    unfold p
    rw [MvPolynomial.map_map,RingHom.ext_int ((algebraMap ℚ HH.Bar).comp (Int.castRingHom ℚ))
      (Int.castRingHom HH.Bar)]
    exact hl.1
  let I : Ideal HH.Poly := Ideal.span {p}
  have prime : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime
  let A := HH.Poly ⧸ I
  let q : HH.Poly →ₐ[ℚ] A := Ideal.Quotient.mkₐ ℚ I
  let x : Fin 2 → A := fun i => q (X i)
  have gen : Algebra.adjoin ℚ (Set.range x) = ⊤ := by
    change Algebra.adjoin ℚ (Set.range (q ∘ X)) = ⊤
    rw [Set.range_comp, ← AlgHom.map_adjoin, adjoin_range_X]
    apply top_unique
    intro a _
    obtain ⟨r,hr⟩ := Ideal.Quotient.mkₐ_surjective ℚ I a
    exact ⟨r,Algebra.mem_top,hr⟩
  have tr : ¬ (IsAlgebraic ℚ (x 0) ∧ IsAlgebraic ℚ (x 1)) :=
    HH.generic p hp q (fun r hr => Ideal.mem_span_singleton.mp
      (Ideal.Quotient.eq_zero_iff_mem.mp (show Ideal.Quotient.mk I r = 0 from hr)))
  have ep : aeval x p = 0 := by
    change aeval (fun i => q (X i)) p = 0
    rw [← comp_aeval_apply,aeval_X_left_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton p))
  let F := FractionRing A
  let j := IsScalarTower.toAlgHom ℚ A F
  let y := fun i => j (x i)
  have yp : aeval ![y 0,y 1] p = 0 := by
    have eq : ![y 0,y 1] = fun i => j (x i) := by funext i; fin_cases i <;> rfl
    rw [eq,← comp_aeval_apply,ep,map_zero]
  have down (i : Fin 2) (h : IsAlgebraic ℚ (y i)) : IsAlgebraic ℚ (x i) := by
    obtain ⟨r,hr,er⟩ := h
    refine ⟨r,hr,IsFractionRing.injective A F ?_⟩
    change j (Polynomial.aeval (x i) r) = j 0
    rw [map_zero,← Polynomial.aeval_algHom_apply]
    exact er
  have yt : ¬ (IsAlgebraic ℚ (y 0) ∧ IsAlgebraic ℚ (y 1)) :=
    fun h => tr ⟨down 0 h.1,down 1 h.2⟩
  obtain ⟨ar,tow,fd⟩ := HH.param (y 0) (y 1) (HH.fieldGen (F := F) x gen) yt p hp.ne_zero yp
  refine ⟨F,inferInstance,inferInstance,ar,tow,fd,y 0,y 1,
    ⟨(HH.eval_int _ _).symm.trans yp,yt⟩,?_⟩
  intro u hu
  let z : Fin 2 → ℚ := ![u.1,u.2]
  have uz : aeval z p = 0 := (HH.eval_int z (poly l)).trans hu
  have van : ∀ r ∈ I, aeval z r = 0 := by
    intro r hr
    obtain ⟨s,rfl⟩ := Ideal.mem_span_singleton.mp hr
    rw [map_mul,uz,zero_mul]
  let e : A →ₐ[ℚ] ℚ := Ideal.Quotient.liftₐ I (aeval z) van
  have ex : e ∘ x = z := by
    funext i
    change aeval z (X i : HH.Poly) = _
    exact aeval_X _ _
  let b := Algebra.ofId ℚ HH.Bar
  have evalK (r : HH.Poly) : b (aeval z r) = aeval ![b u.1,b u.2] r := by
    have eq : (fun i => b (z i)) = ![b u.1,b u.2] := by funext i; fin_cases i <;> rfl
    rw [comp_aeval_apply,eq]
  have hr : root l (b u.1) (b u.2) := by
    change aeval ![b u.1,b u.2] (poly l) = 0
    exact (HH.eval_int ![b u.1,b u.2] (poly l)).symm.trans
      ((evalK p).symm.trans (by rw [uz,map_zero]))
  obtain ⟨i,hi⟩ := hs _ _ hr
  have reg : ∃ i : Fin 2, aeval (e ∘ x) (pderiv i p) ≠ 0 := by
    rw [ex]
    refine ⟨i,fun h => hi ?_⟩
    have eq := evalK (pderiv i p)
    rw [h,map_zero] at eq
    unfold p at eq
    rw [pderiv_map,HH.eval_int] at eq
    exact eq.symm
  obtain ⟨t,ht,he,div⟩ := HH.localParam x gen tr e p ep reg
  obtain ⟨v,hv,inv,f,hf⟩ := HH.liftPlace (F := F) e t ht he div
  obtain ⟨hx,fx⟩ := hf (x 0)
  obtain ⟨hy,fy⟩ := hf (x 1)
  exact ⟨⟨v,hv,inv⟩,f,hx,hy,fx.trans (congrFun ex 0),fy.trans (congrFun ex 1)⟩
