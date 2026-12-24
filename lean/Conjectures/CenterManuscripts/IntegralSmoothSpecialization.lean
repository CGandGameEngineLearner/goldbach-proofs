import Mathlib

/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables: Number Fields and
   Finitely Generated Subrings, §4, 53bd725dcc, paper/sections/classification.tex.
   We generalize our HighSmoothPlaceModel (over ℚ, Zhu §5, 6a1c1f1dbf)
   to an arbitrary ground field. The valuation formulation follows the
   Goldbach problem, cf. AxiomMath/Mordell 5678849972, RationalPlaces.lean.
   We prove the local parameter criterion by finite differences, and use
   Mathlib's Noetherian local domain criterion for the valuation property
   (DiscreteValuationRing/TFAE, Andrew Yang). The residue map must fix the
   whole ground field, which follows from evaluation on the coordinate ring. -/

/- Coordinate ring and local parameter lemmas adapted from @rrnadesuwa,
   goldbach-proofs FieldPlaceAffineModel, commit 9cf5ec83735a (Apache-2.0).
   Here the ambient field and the smooth point are both prescribed. -/
namespace SpAff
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

lemma liftPlace {A F : Type} [CommRing A] [IsDomain A] [Algebra K A] [IsNoetherianRing A]
    [Field F] [Algebra K F] [Algebra A F] [IsScalarTower K A F] [IsFractionRing A F]
    (e : A →ₐ[K] K) (t : A) (ht : t ≠ 0) (he : e t = 0)
    (hdiv : ∀ a : A, e a = 0 → ∃ b : A, e b ≠ 0 ∧ t ∣ b*a) :
    ∃ (v : Subalgebra K F) (_ : v ≠ ⊤) (_ : ∀ x : F, x ∈ v ∨ x⁻¹ ∈ v)
      (f : v →ₐ[K] K), ∀ a : A, ∃ h : algebraMap A F a ∈ v, f ⟨algebraMap A F a,h⟩ = e a := by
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
  let v := R.restrictScalars K
  have good : ∀ y : p.primeCompl, IsUnit (e.toRingHom y) :=
    fun y => isUnit_iff_ne_zero.mpr y.property
  let ev : R →+* K := IsLocalization.lift good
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
  let f : v →+* K := ev
  have comm (k : K) : f (algebraMap K v k) = algebraMap K K k := by
    have eq : (algebraMap K v k : R) = algebraMap A R (algebraMap K A k) := by
      apply Subtype.ext
      exact IsScalarTower.algebraMap_apply K A F k
    exact (congrArg ev eq).trans ((eval_a _).trans (e.commutes k))
  refine ⟨v, proper, valuation, ⟨f,comm⟩, fun a => ⟨R.algebraMap_mem a, ?_⟩⟩
  exact eval_a a

private theorem difference {A : Type} [CommRing A] [Algebra K A]
    (x : Fin 2 → A) (e : A →ₐ[K] K) (p : MvPolynomial (Fin 2) K) :
    ∃ u v : A, aeval x p - algebraMap K A (e (aeval x p)) =
      (x 0 - algebraMap K A (e (x 0))) * u + (x 1 - algebraMap K A (e (x 1))) * v ∧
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
    · refine ⟨u * x 0 + algebraMap K A (e (aeval x p)), v * x 0, ?_, ?_, ?_⟩
      · simp only [map_mul, aeval_X]
        linear_combination x 0 * h
      · simp [hu, pderiv_X] <;> ring
      · simp [hv, pderiv_X] <;> ring
    · refine ⟨u * x 1, v * x 1 + algebraMap K A (e (aeval x p)), ?_, ?_, ?_⟩
      · simp only [map_mul, aeval_X]
        linear_combination x 1 * h
      · simp [hu, pderiv_X] <;> ring
      · simp [hv, pderiv_X] <;> ring

private theorem eliminate {A : Type} [CommRing A] [IsDomain A] [Algebra K A]
    (e : A →ₐ[K] K) (s t u v : A) (ht : e t = 0) (nz : ¬ (s = 0 ∧ t = 0))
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

theorem localParam {A : Type} [CommRing A] [IsDomain A] [Algebra K A]
    (x : Fin 2 → A) (gen : Algebra.adjoin K (Set.range x) = ⊤)
    (tr : ¬ (IsAlgebraic K (x 0) ∧ IsAlgebraic K (x 1)))
    (e : A →ₐ[K] K) (p : MvPolynomial (Fin 2) K) (hp : aeval x p = 0)
    (reg : ∃ i : Fin 2, aeval (e ∘ x) (pderiv i p) ≠ 0) :
    ∃ t : A, t ≠ 0 ∧ e t = 0 ∧ ∀ a : A, e a = 0 → ∃ b : A, e b ≠ 0 ∧ t ∣ b*a := by
  let y := fun i => x i - algebraMap K A (e (x i))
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
    have mem : a ∈ (aeval x : MvPolynomial (Fin 2) K →ₐ[K] A).range := by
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


end SpAff
open MvPolynomial


theorem Conjectures.CenterManuscripts.IntegralSmoothSpecialization : (by
  classical
  exact ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (p : MvPolynomial (Fin 2) K) (w : Fin 2 → F), Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) p) → (IntermediateField.adjoin K (Set.range w) = ⊤ ∧ (∀ q : MvPolynomial (Fin 2) K, MvPolynomial.aeval w q = 0 ↔ p ∣ q)) → ∀ u : Fin 2 → K, MvPolynomial.aeval u p = 0 → (∃ i : Fin 2, MvPolynomial.aeval u (MvPolynomial.pderiv i p) ≠ 0) → ∃ (v : Subalgebra K F) (_hv : v ≠ ⊤) (_ht : ∀ t : F, t ∈ v ∨ t⁻¹ ∈ v) (e : v →ₐ[K] K) (hw : ∀ i, w i ∈ v), (∀ i, e ⟨w i,hw i⟩ = u i) ∧ ∀ (n : ℕ) (z : Fin n → F), z ≠ 0 → ∃ (j : Fin n) (hz : z j ≠ 0) (hr : ∀ i, z i / z j ∈ v), e ⟨z j / z j,hr j⟩ = 1) := by
  classical
  intro K F _ _ _ _ p w hr hw u hu hs
  have hp : Irreducible p := SpAff.irr p hr
  let I : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {p}
  have prime : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime
  let A := (MvPolynomial (Fin 2) K) ⧸ I
  let q : (MvPolynomial (Fin 2) K) →ₐ[K] A := Ideal.Quotient.mkₐ K I
  let x : Fin 2 → A := fun i => q (X i)
  have gen : Algebra.adjoin K (Set.range x) = ⊤ := by
    change Algebra.adjoin K (Set.range (q ∘ X)) = ⊤
    rw [Set.range_comp, ← AlgHom.map_adjoin, adjoin_range_X]
    apply top_unique
    intro a _
    obtain ⟨r,hr⟩ := Ideal.Quotient.mkₐ_surjective K I a
    exact ⟨r,Algebra.mem_top,hr⟩
  have tr : ¬ (IsAlgebraic K (x 0) ∧ IsAlgebraic K (x 1)) :=
    SpAff.generic p hp q (fun r hr => Ideal.mem_span_singleton.mp
      (Ideal.Quotient.eq_zero_iff_mem.mp (show Ideal.Quotient.mk I r = 0 from hr)))
  have ep : aeval x p = 0 := by
    change aeval (fun i => q (X i)) p = 0
    rw [← comp_aeval_apply,aeval_X_left_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton p))
  have van (r : MvPolynomial (Fin 2) K) (h : r ∈ I) : aeval w r = 0 :=
    (hw.2 r).mpr (Ideal.mem_span_singleton.mp h)
  let j : A →ₐ[K] F := Ideal.Quotient.liftₐ I (aeval w) van
  have inj : Function.Injective j := by
    apply (injective_iff_map_eq_zero j).mpr
    intro a
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mkₐ_surjective K I a
    intro h
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ((hw.2 r).mp h))
  letI : Algebra A F := j.toRingHom.toAlgebra
  haveI : IsScalarTower K A F := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
  haveI : IsFractionRing A F := by
    refine ⟨?_, ?_, ?_⟩
    · intro y
      exact isUnit_iff_ne_zero.mpr (fun h =>
        mem_nonZeroDivisors_iff_ne_zero.mp y.2 (inj (h.trans (map_zero j).symm)))
    · intro z
      have hz : z ∈ IntermediateField.adjoin K (Set.range w) := by rw [hw.1]; trivial
      obtain ⟨r,s,he⟩ := (IntermediateField.mem_adjoin_range_iff K w z).mp hz
      by_cases h : aeval w s = 0
      · refine ⟨⟨0, ⟨1, one_mem _⟩⟩, ?_⟩
        change z * j 1 = j 0
        rw [map_one, map_zero, mul_one, he, h, div_zero]
      · have nz : q s ≠ 0 := fun t => h (show j (q s) = 0 by rw [t,map_zero])
        refine ⟨⟨q r, ⟨q s, mem_nonZeroDivisors_of_ne_zero nz⟩⟩, ?_⟩
        change z * aeval w s = aeval w r
        exact (eq_div_iff h).mp he
    · intro a b h
      exact ⟨1, by rw [show a = b from inj h]⟩
  have vz : ∀ r ∈ I, aeval u r = 0 := by
    intro r hy
    obtain ⟨s,rfl⟩ := Ideal.mem_span_singleton.mp hy
    rw [map_mul,hu,zero_mul]
  let e : A →ₐ[K] K := Ideal.Quotient.liftₐ I (aeval u) vz
  have ex : e ∘ x = u := by
    funext i
    exact aeval_X u i
  obtain ⟨t,ht,he,div⟩ := SpAff.localParam x gen tr e p ep (by rwa [ex])
  obtain ⟨v,hv,inv,f,hf⟩ := SpAff.liftPlace (F := F) e t ht he div
  have spec (i : Fin 2) : ∃ h : w i ∈ v, f ⟨w i,h⟩ = u i := by
    obtain ⟨hx,fx⟩ := hf (x i)
    have eq : algebraMap A F (x i) = w i := aeval_X w i
    rw [← eq]
    exact ⟨hx,fx.trans (congrFun ex i)⟩
  choose hw' hval using spec
  refine ⟨v,hv,inv,f,hw',hval,?_⟩
  intro n z hz
  have best (s : Finset (Fin n)) (h : ∃ i ∈ s, z i ≠ 0) :
      ∃ j : Fin n, z j ≠ 0 ∧ ∀ i ∈ s, z i / z j ∈ v := by
    induction s using Finset.induction_on with
    | empty => simp at h
    | @insert i s _ ih =>
      by_cases h' : ∃ j ∈ s, z j ≠ 0
      · obtain ⟨j,hj,hall⟩ := ih h'
        rcases inv (z i / z j) with ha|ha
        · refine ⟨j,hj,?_⟩
          simpa only [Finset.forall_mem_insert] using And.intro ha hall
        · rw [inv_div] at ha
          by_cases hi : z i = 0
          · refine ⟨j,hj,?_⟩
            rw [Finset.forall_mem_insert,hi,zero_div]
            exact ⟨v.zero_mem,hall⟩
          refine ⟨i,hi,?_⟩
          rw [Finset.forall_mem_insert,div_self hi]
          refine ⟨v.one_mem,fun k hk => ?_⟩
          simpa only [div_mul_div_cancel₀ hj] using v.mul_mem (hall k hk) ha
      · push Not at h'
        have hi : z i ≠ 0 := by
          obtain ⟨a,ha,hn⟩ := h
          rcases Finset.mem_insert.mp ha with rfl|hmem
          · exact hn
          · exact (hn (h' a hmem)).elim
        refine ⟨i,hi,?_⟩
        rw [Finset.forall_mem_insert,div_self hi]
        exact ⟨v.one_mem,fun k hk => by rw [h' k hk,zero_div]; exact v.zero_mem⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  obtain ⟨j,hj,hall⟩ := best Finset.univ ⟨i,Finset.mem_univ _,hi⟩
  refine ⟨j,hj,fun k => hall k (Finset.mem_univ _),?_⟩
  convert map_one f using 2
  exact Subtype.ext (div_self hj)

