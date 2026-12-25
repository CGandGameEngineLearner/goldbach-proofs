import Mathlib
import Conjectures.CenterManuscripts.FieldNormalProjectiveCoordinates

/-!
A tangent criterion via first-order lifts, avoiding a smoothness assumption
on a chosen list of equations. All tangents are taken over the ground field.
The approved FieldNormalProjectiveCoordinates supplies Coord.parameter
for the final transcendence degree bound.
-/

noncomputable section

namespace AffineTangent

open IsLocalRing

variable {K R L : Type} [Field K] [CommRing R] [Field L] [Algebra K R] [Algebra K L]

/-- A tangent vector at a geometric point, in function form. -/
structure Along (f : R →ₐ[K] L) (d : R → L) : Prop where
  add (x y : R) : d (x+y) = d x + d y
  mul (x y : R) : d (x*y) = f x * d y + f y * d x
  const (a : K) : d (algebraMap K R a) = 0

def Thin (K R L : Type) [Field K] [CommRing R] [Field L] [Algebra K R] [Algebra K L] :=
  ∀ (f : R →ₐ[K] L) (d e : R → L), Along f d → Along f e →
    ∀ x y : R, d x * e y = d y * e x

section Lift

variable (K S : Type) [Field K] [CommRing S] [Algebra K S] [IsLocalRing S]

/-- The first infinitesimal neighborhood of a closed point admits a coefficient field.
Subtract the lift to obtain a differential with prescribed values on the maximal ideal. -/
theorem tangentLift [Algebra.FormallySmooth K (ResidueField S)] :
    ∃ δ : S → CotangentSpace S, (∀ x y, δ (x+y) = δ x + δ y) ∧
      (∀ x y, δ (x*y) = x • δ y + y • δ x) ∧ (∀ a : K, δ (algebraMap K S a) = 0) ∧
      ∀ x : maximalIdeal S, δ x = (maximalIdeal S).toCotangent x := by
  let m := maximalIdeal S
  let f : S →ₐ[K] ResidueField S := Ideal.Quotient.mkₐ K m
  let q := Ideal.Quotient.mkₐ K (m^2)
  let p : S ⧸ m^2 →ₐ[K] ResidueField S :=
    Ideal.Quotient.factorₐ K (Ideal.pow_le_self (by decide : 2 ≠ 0))
  have sur : Function.Surjective p := by
    intro z
    obtain ⟨x,rfl⟩ := residue_surjective (R := S) z
    exact ⟨q x,rfl⟩
  have ker : RingHom.ker p.toRingHom = m.cotangentIdeal := by
    ext z
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact (residue_eq_zero_iff x).trans Ideal.mk_mem_cotangentIdeal.symm
  have nil : IsNilpotent (RingHom.ker p.toRingHom) := ⟨2, by rw [ker, m.cotangentIdeal_square]; rfl⟩
  let g := AlgHom.id K (ResidueField S)
  let σ := Algebra.FormallySmooth.liftOfSurjective g p sur nil
  let h := σ.comp f
  have hs (x : S) : p (h x) = f x :=
    Algebra.FormallySmooth.liftOfSurjective_apply g p sur nil (f x)
  have hmem (x : S) : q x - h x ∈ m.cotangentIdeal := by
    rw [← ker]
    change p (q x - h x) = 0
    rw [map_sub, hs]
    exact sub_self _
  let δ (x : S) := m.cotangentEquivIdeal.symm ⟨_, hmem x⟩
  have val (x : S) : m.cotangentToQuotientSquare (δ x) = q x - h x := by
    rw [← m.cotangentEquivIdeal_apply]
    simp [δ]
  refine ⟨δ, ?_, ?_, ?_, ?_⟩
  · intro x y
    apply m.cotangentToQuotientSquare_injective
    rw [map_add, val, val, val, map_add, map_add]
    abel
  · intro x y
    apply m.cotangentToQuotientSquare_injective
    rw [map_add, map_smul, map_smul, val, val, val, map_mul, map_mul]
    have hz := Ideal.mul_mem_mul (hmem x) (hmem y)
    rw [← sq, m.cotangentIdeal_square, Ideal.mem_bot] at hz
    change q x * q y - h x * h y =
      q x * (q y - h y) + q y * (q x - h x)
    linear_combination -hz
  · intro a
    apply m.cotangentToQuotientSquare_injective
    rw [val, map_zero, q.commutes, h.commutes, sub_self]
  · intro x
    apply m.cotangentToQuotientSquare_injective
    have hz : f x = 0 := (residue_eq_zero_iff _).mpr x.property
    rw [val, Ideal.toCotangent_to_quotient_square]
    change q x.val - σ (f x.val) = q x.val
    rw [hz, map_zero, sub_zero]


end Lift

lemma Along.comp {S : Type} [CommRing S] [Algebra K S]
    {f : S →ₐ[K] L} {d : S → L} (hd : Along f d) (g : R →ₐ[K] S) :
    Along (f.comp g) (fun x => d (g x)) where
  add x y := by simpa only [map_add] using hd.add (g x) (g y)
  mul x y := by simpa only [map_mul, AlgHom.comp_apply] using hd.mul (g x) (g y)
  const a := by rw [g.commutes]; exact hd.const a

lemma Thin.fractions {S : Type} [CommRing S] [Algebra K S] (h : Thin K R L)
    (g : R →ₐ[K] S) (divide : ∀ x : S, ∃ a b, x * g b = g a ∧ IsUnit (g b))
    {f : S →ₐ[K] L} {d e : S → L} (hd : Along f d) (he : Along f e)
    {x y : S} (hx : f x = 0) (hy : f y = 0) : d x * e y = d y * e x := by
  obtain ⟨a,b,ha,hb⟩ := divide x
  obtain ⟨c,t,hc,ht⟩ := divide y
  have w := h _ _ _ (hd.comp g) (he.comp g) a c
  rw [← ha, ← hc, hd.mul, hd.mul, he.mul, he.mul, hx, hy] at w
  apply mul_left_cancel₀ (mul_ne_zero (hb.map f).ne_zero (ht.map f).ne_zero)
  linear_combination w

section Local

variable {S : Type} [CommRing S] [Algebra K S] [IsLocalRing S]

theorem Thin.principal [IsNoetherianRing S] [Algebra.FormallySmooth K (ResidueField S)]
    (h : Thin K R L) (g : R →ₐ[K] S)
    (divide : ∀ x : S, ∃ a b, x * g b = g a ∧ IsUnit (g b))
    (ι : ResidueField S →ₐ[K] L) : (maximalIdeal S).IsPrincipal := by
  classical
  apply finrank_cotangentSpace_le_one_iff.mp
  by_contra! hc
  let n := Module.finrank (ResidueField S) (CotangentSpace S)
  let i : Fin n := ⟨0,Nat.zero_lt_of_lt hc⟩
  let j : Fin n := ⟨1,hc⟩
  have hij : i ≠ j := by intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
  let b := Module.finBasis (ResidueField S) (CotangentSpace S)
  obtain ⟨δ, hsum, hprod, hK, hval⟩ := tangentLift K S
  let f := ι.comp (IsScalarTower.toAlgHom K S (ResidueField S))
  let D (k : Fin n) (x : S) := ι (b.coord k (δ x))
  have hD (k : Fin n) : Along f (D k) := by
    constructor
    · intro x y
      simp only [D, hsum, map_add]
    · intro x y
      dsimp only [D, f, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
      rw [hprod, ← IsScalarTower.algebraMap_smul (ResidueField S) x,
        ← IsScalarTower.algebraMap_smul (ResidueField S) y]
      simp [smul_eq_mul]
    · intro a
      simp only [D,hK,map_zero]
  have hf (x : maximalIdeal S) : f x = 0 := by
    change ι (residue S x) = 0
    rw [(residue_eq_zero_iff _).mpr x.property, map_zero]
  obtain ⟨x,hx⟩ := (maximalIdeal S).toCotangent_surjective (b i)
  obtain ⟨y,hy⟩ := (maximalIdeal S).toCotangent_surjective (b j)
  have hn := h.fractions g divide (hD i) (hD j) (hf x) (hf y)
  simp [D, hval, hx, hy, Module.Basis.coord_apply, hij, Ne.symm hij] at hn

end Local


/-- Tangent dimension at most one at all geometric points implies normality.
This direction does not require any bound on the transcendence degree. -/
theorem Thin.normal [CharZero K] [IsAlgClosed L] [Algebra.FiniteType K R] [IsDomain R]
    (h : Thin K R L) : IsIntegrallyClosed R := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
  apply IsIntegrallyClosed.of_localization_maximal
  intro p _ hp
  let S := Localization.AtPrime p
  have ft : Algebra.FiniteType K p.ResidueField :=
    Algebra.FiniteType.trans (R := K) (S := R) (A := p.ResidueField) inferInstance inferInstance
  have fin := finite_of_finite_type_of_isJacobsonRing K p.ResidueField
  have hsm : Algebra.FormallySmooth K (ResidueField S) :=
    show Algebra.FormallySmooth K p.ResidueField from inferInstance
  let g := IsScalarTower.toAlgHom K R S
  have div (x : S) : ∃ a b : R, x * g b = g a ∧ IsUnit (g b) := by
    obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj p.primeCompl x
    exact ⟨a,b,he,IsLocalization.map_units S b⟩
  have hpr := h.principal g div (show p.ResidueField →ₐ[K] L from IsAlgClosed.lift)
  have hv : ValuationRing S := ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain S).out 5 2).mp hpr
  exact inferInstance


section Dedekind

variable {f : R →ₐ[K] L} {d e : R → L}

/-- Clearing a localized divisibility relation forces the two minors to vanish. -/
lemma sameLine (hd : Along f d) (he : Along f e) {x y a b : R}
    (hx : f x = 0) (hy : f y = 0) (hb : f b ≠ 0) (h : x * a = y * b) :
    d x * e y = d y * e x := by
  have u := congrArg d h
  have v := congrArg e h
  rw [hd.mul, hd.mul, hx, hy, zero_mul, zero_mul, zero_add, zero_add] at u
  rw [he.mul, he.mul, hx, hy, zero_mul, zero_mul, zero_add, zero_add] at v
  apply mul_left_cancel₀ hb
  linear_combination e x * u - d x * v

lemma onKernel [IsDedekindDomain R] (hd : Along f d) (he : Along f e) {x y : R}
    (hx : f x = 0) (hy : f y = 0) : d x * e y = d y * e x := by
  let p := RingHom.ker f.toRingHom
  have : p.IsPrime := RingHom.ker_isPrime f.toRingHom
  let S := Localization.AtPrime p
  have hv : ValuationRing S :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain S).out 3 2).mp (show IsDedekindDomain S from inferInstance)
  let g := algebraMap R S
  obtain ⟨c,hc⟩ := ValuationRing.cond (g x) (g y)
  obtain ⟨⟨a,b⟩,hab⟩ := IsLocalization.surj p.primeCompl c
  have hb : f b ≠ 0 := b.property
  have inj : Function.Injective g :=
    IsLocalization.injective S p.primeCompl_le_nonZeroDivisors
  change c * g b.val = g a at hab
  rcases hc with h | h
  · refine sameLine hd he hx hy hb (a := a) (inj ?_)
    rw [map_mul, map_mul, ← hab, ← mul_assoc, h]
  · refine (sameLine hd he hy hx hb (a := a) (inj ?_)).symm
    rw [map_mul, map_mul, ← hab, ← mul_assoc, h]

open Polynomial in
lemma Along.poly (hd : Along f d) (x : R) (p : Polynomial K) :
    d (aeval x p) = aeval (f x) (derivative p) * d x := by
  induction p using Polynomial.induction_on with
  | C a => simp [hd.const]
  | add p q hp hq => rw [map_add, hd.add, hp, hq, map_add, map_add, add_mul]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, derivative_mul, map_mul, aeval_X, hd.mul, ih]
    simp only [map_add, map_mul, aeval_X, derivative_X, map_one, aeval_algHom_apply f x]
    ring

theorem thin_of_dedekind [IsDedekindDomain R] [Algebra.IsSeparable K L] :
    Thin K R L := by
  intro f d e hd he x y
  let p (z : R) := minpoly K (f z)
  let r (z : R) := Polynomial.aeval z (p z)
  have H (z : R) : f (r z) = 0 :=
    (Polynomial.aeval_algHom_apply f z _).symm.trans (minpoly.aeval _ _)
  have hn (z : R) : Polynomial.aeval (f z) (Polynomial.derivative (p z)) ≠ 0 :=
    Polynomial.Separable.aeval_derivative_ne_zero
      (Algebra.IsSeparable.isSeparable K (f z)) (minpoly.aeval _ _)
  have h := onKernel hd he (H x) (H y)
  dsimp only [r] at h
  rw [hd.poly, hd.poly, he.poly, he.poly] at h
  apply mul_left_cancel₀ (mul_ne_zero (hn x) (hn y))
  linear_combination h

end Dedekind


section Dimension

variable {F : Type} [Field F] [Algebra K F]

open scoped IntermediateField.algebraAdjoinAdjoin in
lemma curve_bound (t : F) (h : FiniteDimensional (IntermediateField.adjoin K ({t} : Set F)) F) :
    Algebra.trdeg K F ≤ 1 := by
  let A := Algebra.adjoin K ({t} : Set F)
  let B := IntermediateField.adjoin K ({t} : Set F)
  have : Algebra.IsAlgebraic A F :=
    ⟨fun x => (IsFractionRing.isAlgebraic_iff A B F).mpr (IsAlgebraic.of_finite B x)⟩
  simpa using Algebra.IsAlgebraic.trdeg_le_cardinalMk K ({t} : Set F)

lemma dimension_bound (A : Subalgebra K F) [Algebra.FiniteType K A]
    (h : Algebra.trdeg K F ≤ 1) : Ring.DimensionLEOne A := by
  obtain ⟨n, g, hi, hf⟩ := exists_finite_inj_algHom_of_fg K A
  have H := (trdeg_le_of_injective g hi).trans
    ((trdeg_le_of_injective A.val Subtype.val_injective).trans h)
  have hle : n ≤ 1 := by simpa using H
  have dim : Ring.DimensionLEOne (MvPolynomial (Fin n) K) := by
    have hn : n = 0 ∨ n = 1 := by omega
    rcases hn with rfl|rfl
    · exact .of_ringEquiv (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).toRingEquiv
    · exact .of_ringEquiv (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv
  let P := MvPolynomial (Fin n) K
  let : Algebra P A := g.toRingHom.toAlgebra
  have : Module.Finite P A := hf
  exact Ring.DimensionLEOne.of_isIntegral P A

lemma fractions {U : Set F} (h : IntermediateField.adjoin K U = ⊤) :
    IsFractionRing (Algebra.adjoin K U) F := by
  apply IsFractionRing.of_field
  intro x
  obtain ⟨a, ha, b, hb, he⟩ := IntermediateField.mem_adjoin_iff_div.mp
    (show x ∈ IntermediateField.adjoin K U by rw [h]; trivial)
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, he⟩

end Dimension


section Presentation

open MvPolynomial

variable {n : ℕ}

def slope (u v : Fin n → L) (p : MvPolynomial (Fin n) K) : L :=
  ∑ i, aeval u (pderiv i p) * v i

lemma differential (u v : Fin n → L) :
    Along (aeval (R := K) u) (slope u v) where
  add p q := by simp [slope, add_mul, Finset.sum_add_distrib]
  mul p q := by
    unfold slope
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [pderiv_mul, map_add, map_mul, map_mul]
    ring
  const a := by simp [slope, MvPolynomial.algebraMap_eq]

lemma slope_X (u v : Fin n → L) (i : Fin n) :
    slope u v (X i : MvPolynomial (Fin n) K) = v i := by
  simp [slope,pderiv_X,Pi.single_apply]

lemma Along.chain {f : R →ₐ[K] L} {d : R → L} (hd : Along f d)
    (π : MvPolynomial (Fin n) K →ₐ[K] R) (p : MvPolynomial (Fin n) K) :
    d (π p) = slope (fun i => f (π (X i))) (fun i => d (π (X i))) p := by
  let u := fun i => f (π (X i))
  let v := fun i => d (π (X i))
  have hπ : aeval u = f.comp π := by ext i; simp [u]
  have H := differential (K := K) u v
  change d (π p) = slope u v p
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, π.commutes, hd.const, H.const]
  | add p q hp hq =>
    rw [map_add, hd.add,hp,hq,H.add]
  | mul_X p i hp =>
    rw [map_mul, hd.mul, hp, H.mul, slope_X, hπ]
    rfl

/-- A tangent on a polynomial algebra that kills all relations descends
through a presentation. -/
lemma Along.descend {P : Type} [CommRing P] [Algebra K P]
    {f : R →ₐ[K] L} {d : P → L} (π : P →ₐ[K] R) (hs : Function.Surjective π)
    (hd : Along (f.comp π) d) (zero : ∀ p, π p = 0 → d p = 0) :
    ∃ D : R → L, Along f D ∧ ∀ p, D (π p) = d p := by
  choose lift eq using fun x => hs x
  let D := fun x => d (lift x)
  have hd' (p : P) : D (π p) = d p := by
    have hz := zero (lift (π p) - p) (by rw [map_sub,eq,sub_self])
    have h := hd.add (lift (π p) - p) p
    rwa [sub_add_cancel, hz, zero_add] at h
  refine ⟨D,?_,hd'⟩
  constructor
  · intro x y
    obtain ⟨p,rfl⟩ := hs x
    obtain ⟨q,rfl⟩ := hs y
    rw [← map_add, hd', hd', hd', hd.add]
  · intro x y
    obtain ⟨p,rfl⟩ := hs x
    obtain ⟨q,rfl⟩ := hs y
    rw [← map_mul, hd', hd', hd', hd.mul]
    rfl
  · intro a
    rw [← π.commutes, hd', hd.const]

lemma Along.allMinors {f : R →ₐ[K] L} {d e : R → L} (hd : Along f d) (he : Along f e)
    (π : MvPolynomial (Fin n) K →ₐ[K] R) (hs : Function.Surjective π)
    (h : ∀ i j, d (π (X i)) * e (π (X j)) = d (π (X j)) * e (π (X i))) :
    ∀ x y : R, d x * e y = d y * e x := by
  intro x y
  obtain ⟨p,rfl⟩ := hs x
  obtain ⟨q,rfl⟩ := hs y
  rw [hd.chain π, he.chain π, hd.chain π q, he.chain π p]
  unfold slope
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  linear_combination
    aeval (fun t => f (π (X t))) (pderiv i p) * aeval (fun t => f (π (X t))) (pderiv j q) * h i j


/-- A generating set of relations suffices in the direction from thinness.
For the reverse implication any list of valid equations with the tangent bound suffices. -/
theorem presentation (π : MvPolynomial (Fin n) K →ₐ[K] R) (hs : Function.Surjective π) :
    Thin K R L ↔ ∃ B : List (MvPolynomial (Fin n) K),
      (∀ b ∈ B, π b = 0) ∧ ∀ u : Fin n → L, (∀ b ∈ B, aeval u b = 0) →
      ∀ v w, (∀ b ∈ B, slope u v b = 0) → (∀ b ∈ B, slope u w b = 0) →
      ∀ i k, v i * w k = v k * w i := by
  classical
  constructor
  · intro H
    let I := RingHom.ker π.toRingHom
    obtain ⟨B, hB⟩ := IsNoetherian.noetherian I
    refine ⟨B.toList, ?_, ?_⟩
    · intro b hb
      change b ∈ I
      rw [← hB]
      exact Submodule.subset_span (Finset.mem_toList.mp hb)
    intro u hu v w hv hw
    have extend (z : Fin n → L) (hz : ∀ b ∈ B.toList, slope u z b = 0)
        (p : MvPolynomial (Fin n) K) (hp : p ∈ I) :
        aeval u p = 0 ∧ slope u z p = 0 := by
      rw [← hB] at hp
      have hz' := differential (K := K) u z
      induction hp using Submodule.span_induction with
      | mem p h =>
        exact ⟨hu p (Finset.mem_toList.mpr h), hz p (Finset.mem_toList.mpr h)⟩
      | zero => simp [slope]
      | add p q _ _ hp hq =>
        rw [map_add, hz'.add, hp.1, hp.2, hq.1, hq.2, add_zero]
        exact ⟨rfl,rfl⟩
      | smul a p _ hp =>
        rw [smul_eq_mul,map_mul,hz'.mul,hp.1,hp.2,mul_zero,zero_mul,add_zero]
        exact ⟨rfl,rfl⟩
    have le : I ≤ RingHom.ker (aeval (R := K) u).toRingHom := fun p hp => (extend v hv p hp).1
    let f := π.liftOfSurjective hs (aeval u) le
    have he : f.comp π = aeval u := AlgHom.ext (fun p => AlgHom.liftOfSurjective_apply π hs _ le p)
    have descend (z : Fin n → L) (hz : ∀ b ∈ B.toList, slope u z b = 0) :
        ∃ D : R → L, Along f D ∧ ∀ i, D (π (X i)) = z i := by
      have hd : Along (f.comp π) (slope u z) := by rw [he]; exact differential u z
      obtain ⟨D,hD,hD'⟩ := Along.descend π hs hd (fun p hp => (extend z hz p hp).2)
      exact ⟨D,hD,fun i => (hD' (X i)).trans (slope_X (K := K) u z i)⟩
    obtain ⟨D,hD,d⟩ := descend v hv
    obtain ⟨E,hE,e⟩ := descend w hw
    intro i k
    simpa only [d,e] using H f D E hD hE (π (X i)) (π (X k))
  · rintro ⟨B,hB,H⟩ f d e hd he
    let u := fun i => f (π (X i))
    have hπ : aeval u = f.comp π := by ext i; simp [u]
    have hu (b) (hb : b ∈ B) : aeval u b = 0 := by
      rw [hπ, AlgHom.comp_apply, hB b hb, map_zero]
    apply hd.allMinors he π hs
    refine H u hu _ _ ?_ ?_
    · intro p hp
      rw [← hd.chain π, hB p hp, show d 0 = 0 by simpa using hd.const 0]
    · intro p hp
      rw [← he.chain π, hB p hp, show e 0 = 0 by simpa using he.const 0]

end Presentation


section Chart

variable {F : Type} [Field F] [Algebra K F] {n : ℕ}

lemma base_change (Z : Fin n → F)
    (h : ∃ j, Z j ≠ 0 ∧ IntermediateField.adjoin K (Set.range (fun i => Z i / Z j)) = ⊤)
    (j : Fin n) (hj : Z j ≠ 0) :
    IntermediateField.adjoin K (Set.range (fun i => Z i / Z j)) = ⊤ := by
  obtain ⟨b,_,hg⟩ := h
  apply top_unique
  conv_lhs => rw [← hg]
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  let A := IntermediateField.adjoin K (Set.range (fun i => Z i / Z j))
  have hA (k) : Z k / Z j ∈ A := IntermediateField.subset_adjoin _ _ (Set.mem_range_self k)
  change Z i / Z b ∈ A
  simpa only [div_div_div_cancel_right₀ hj] using A.div_mem (hA i) (hA b)

theorem chart [CharZero K] (h : Algebra.trdeg K F ≤ 1) (y : Fin n → F)
    (hg : IntermediateField.adjoin K (Set.range y) = ⊤) :
    (let R := Algebra.adjoin K (Set.range y)
     ∀ x : F, IsIntegral R x → x ∈ R) ↔
    (let L := AlgebraicClosure K
     ∃ B : List (MvPolynomial (Fin n) K),
      (∀ b ∈ B, MvPolynomial.aeval y b = 0) ∧ ∀ u : Fin n → L,
      (∀ b ∈ B, MvPolynomial.aeval u b = 0) → ∀ v w, (∀ b ∈ B, slope u v b = 0) →
      (∀ b ∈ B, slope u w b = 0) → ∀ i k, v i * w k = v k * w i) := by
  let A := Algebra.adjoin K (Set.range y)
  have : Algebra.FiniteType K A := Algebra.FiniteType.adjoin_of_finite (Set.finite_range y)
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  have : IsFractionRing A F := fractions hg
  have : Ring.DimensionLEOne A := dimension_bound A h
  let π : MvPolynomial (Fin n) K →ₐ[K] A :=
    (MvPolynomial.aeval y).codRestrict A fun p => by
      change _ ∈ Algebra.adjoin K (Set.range y)
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨p,rfl⟩
  have hs : Function.Surjective π := by
    intro z
    have hz := z.property
    change z.val ∈ Algebra.adjoin K (Set.range y) at hz
    rw [Algebra.adjoin_range_eq_range_aeval] at hz
    obtain ⟨p,hp⟩ := hz
    exact ⟨p, Subtype.ext hp⟩
  have eq (b : MvPolynomial (Fin n) K) : π b = 0 ↔ MvPolynomial.aeval y b = 0 :=
    ⟨fun hb => congrArg Subtype.val hb, fun hb => Subtype.ext hb⟩
  have test := presentation (L := AlgebraicClosure K) π hs
  simp only [eq] at test
  refine Iff.trans ?_ test
  constructor
  · intro H
    have : IsDedekindDomain A := (isDedekindDomain_iff A F).mpr
      ⟨inferInstance, inferInstance, inferInstance, fun {x} hx => ⟨⟨x,H x hx⟩,rfl⟩⟩
    exact thin_of_dedekind
  · intro H
    change ∀ x : F, IsIntegral A x → x ∈ A
    intro x hx
    obtain ⟨z,rfl⟩ := (isIntegrallyClosed_iff F).mp H.normal hx
    exact z.property

end Chart

end AffineTangent
end

theorem Conjectures.CenterManuscripts.FieldChartTangentCriterion : (by
  classical
  exact ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (p : MvPolynomial (Fin 2) K) (w : Fin 2 → F), Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) p) → (IntermediateField.adjoin K (Set.range w) = ⊤ ∧ (∀ q : MvPolynomial (Fin 2) K, MvPolynomial.aeval w q = 0 ↔ p ∣ q)) → ∀ (n : ℕ) (Z : Fin n → F), (∃ j : Fin n, Z j ≠ 0 ∧ IntermediateField.adjoin K (Set.range (fun i => Z i / Z j)) = ⊤) → ((∀ j, Z j ≠ 0 → let R := Algebra.adjoin K (Set.range (fun i => Z i / Z j)); ∀ x : F, IsIntegral R x → x ∈ R) ↔ (∀ j, Z j ≠ 0 → let y := fun i => Z i / Z j; let L := AlgebraicClosure K; ∃ B : List (MvPolynomial (Fin n) K), (∀ b ∈ B, MvPolynomial.aeval y b = 0) ∧ ∀ u : Fin n → L, (∀ b ∈ B, MvPolynomial.aeval u b = 0) → let ker := fun v : Fin n → L => ∀ b ∈ B, ∑ i, MvPolynomial.aeval u (MvPolynomial.pderiv i b) * v i = 0; ∀ v w : Fin n → L, ker v → ker w → ∀ i k, v i * w k = v k * w i))) := by
  intro K F _ _ _ _ p w hp hw n Z hz
  obtain ⟨t,_,ht,_⟩ := Coord.parameter p w hp hw
  have h := AffineTangent.curve_bound t ht.2
  exact forall_congr' fun j => forall_congr' fun hj =>
    AffineTangent.chart h _ (AffineTangent.base_change Z hz j hj)
