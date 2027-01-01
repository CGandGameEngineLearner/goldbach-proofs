import Mathlib
import Conjectures.LanglandsBridges.V4TwistedSatakeSectionConvolution.Weyl

-- Adapted from our earlier V4IntegralAdjointBasisComparison, generic fibre specialization lemmas.
namespace MarkPointFibre

open scoped TensorProduct

private lemma finite_alg (K L : Type) [Field K] [Field L] [Algebra K L]
    [Algebra.FiniteType K L] : Algebra.IsAlgebraic K L := by
  have := finite_of_finite_type_of_isJacobsonRing K L
  infer_instance

/-- A closed point of the generic fibre gives a domain quotient
in which one common multiplier makes any finite list integral. -/
theorem integral_fiber {A D T : Type} [CommRing A] [IsDomain A] [CommRing D]
    [IsDomain D] [Algebra A D] [FaithfulSMul A D] [Algebra.FiniteType A D] [Finite T]
    (d : T → D) :
    ∃ (I : Ideal D) (h : A), h ≠ 0 ∧ I.IsPrime ∧ I.comap (algebraMap A D) = ⊥ ∧
      ∀ t, IsIntegral A ((Ideal.Quotient.mk I) (algebraMap A D h * d t)) := by
  classical
  let K := FractionRing A
  let R := K ⊗[A] D
  have : Nontrivial R := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain
    A K D (IsFractionRing.injective A K) (FaithfulSMul.algebraMap_injective A D)
  obtain ⟨m,hm⟩ := Ideal.exists_maximal R
  let : Field (R ⧸ m) := Ideal.Quotient.field m
  have : Algebra.IsAlgebraic A (R ⧸ m) := IsFractionRing.comap_isAlgebraic_iff.mpr
    (finite_alg K (R ⧸ m))
  let f : D →ₐ[A] (R ⧸ m) :=
    (Ideal.Quotient.mkₐ A m).comp Algebra.TensorProduct.includeRight
  let I := RingHom.ker f
  have : Algebra.IsAlgebraic A (D ⧸ I) :=
    Algebra.IsAlgebraic.of_injective (Ideal.kerLiftAlg f) (Ideal.kerLiftAlg_injective f)
  let := Fintype.ofFinite T
  obtain ⟨h,ne,integral⟩ := Algebra.IsAlgebraic.exists_integral_multiples A
    (Finset.univ.image (fun t => Ideal.Quotient.mk I (d t)))
  refine ⟨I,h,ne,?_,?_,?_⟩
  · exact RingHom.ker_isPrime f
  · ext a
    rw [Ideal.mem_comap, RingHom.mem_ker, f.commutes, Ideal.mem_bot]
    rw [IsScalarTower.algebraMap_apply A K, map_eq_zero, IsFractionRing.to_map_eq_zero_iff]
  intro t
  have s := integral _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))
  rw [Algebra.smul_def] at s
  rw [map_mul]
  exact s

end MarkPointFibre

namespace MarkPointFibre
open scoped Pointwise

private lemma over_integral {A S L : Type} [CommRing A] [CommRing S] [Algebra A S]
    [Algebra.IsIntegral A S] [FaithfulSMul A S] [Field L] [IsAlgClosed L]
    (φ : A →+* L) :
    ∃ e : S →+* L, ∀ a, e (algebraMap A S a) = φ a := by
  let p := RingHom.ker φ
  have : p.IsPrime := RingHom.ker_isPrime φ
  obtain ⟨Q,hQ,lies⟩ := (inferInstance : Nonempty (Ideal.primesOver p S)).some
  let : Algebra (A ⧸ p) L := (RingHom.kerLift φ).toAlgebra
  have : Module.IsTorsionFree (A ⧸ p) L :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (RingHom.kerLift_injective φ)
  have : Module.IsTorsionFree (A ⧸ p) (S ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (FaithfulSMul.algebraMap_injective _ _)
  let u : (S ⧸ Q) →ₐ[A ⧸ p] L := IsAlgClosed.lift
  exact ⟨u.toRingHom.comp (Ideal.Quotient.mk Q),fun a => u.commutes (Ideal.Quotient.mk p a)⟩

private lemma clear_denominators {A R L : Type} [CommRing A] [CommRing R] [Algebra A R]
    [Field L] (S : Subalgebra A R) (e : S →+* L) (s : S) (ne : e s ≠ 0)
    (clear : ∀ x : R, ∃ k : ℕ, (s : R)^k * x ∈ S) :
    ∃ f : R →+* L, ∀ a : S, f a = e a := by
  let Rel (x : R) (y : L) : Prop :=
    ∃ (k : ℕ) (a : S), (a : R) = (s : R)^k * x ∧ e a = e s ^ k * y
  have total (x : R) : ∃ y, Rel x y := by
    obtain ⟨k,hk⟩ := clear x
    let a : S := ⟨_,hk⟩
    exact ⟨e a / e s ^ k,k,a,rfl,(mul_div_cancel₀ _ (pow_ne_zero k ne)).symm⟩
  have uniq {x y z} (u : Rel x y) (v : Rel x z) : y = z := by
    obtain ⟨k,a,ax,ay⟩ := u
    obtain ⟨l,b,bx,bz⟩ := v
    have eq : s ^ l * a = s ^ k * b := by
      apply Subtype.ext
      simp only [Subalgebra.coe_mul,Subalgebra.coe_pow,ax,bx]
      ring
    have eq' := congrArg e eq
    rw [map_mul,map_mul,map_pow,map_pow,ay,bz] at eq'
    exact mul_left_cancel₀ (pow_ne_zero (l+k) ne) (by
      rw [← mul_assoc, ← mul_assoc, mul_comm (e s ^ k)] at eq'; rw [pow_add]; exact eq')
  have base (a : S) : Rel (a : R) (e a) := ⟨0,a,by simp,by simp⟩
  choose f read using total
  have hit (a : S) : f a = e a := uniq (read _) (base a)
  refine ⟨{ toFun := f
            map_zero' := by simpa using hit 0
            map_one' := by simpa using hit 1
            map_add' := ?_
            map_mul' := ?_ }, hit⟩
  · intro x y
    apply uniq (read _)
    obtain ⟨k,a,ax,af⟩ := read x
    obtain ⟨l,b,by',bf⟩ := read y
    refine ⟨k+l,a*b,?_,?_⟩
    · simp only [Subalgebra.coe_mul,ax,by',pow_add]
      ring
    simp only [map_mul,af,bf,pow_add]
    ring
  · intro x y
    apply uniq (read _)
    obtain ⟨k,a,ax,af⟩ := read x
    obtain ⟨l,b,by',bf⟩ := read y
    refine ⟨k+l,s^l*a + s^k*b,?_,?_⟩
    · simp only [Subalgebra.coe_add,Subalgebra.coe_mul,Subalgebra.coe_pow,ax,by',pow_add]
      ring
    simp only [map_add,map_mul,map_pow,af,bf,pow_add]
    ring
private lemma clear_generators {A D R T : Type} [CommRing A] [CommRing D] [CommRing R]
    [Algebra A D] [Algebra A R] (q : D →ₐ[A] R) (surj : Function.Surjective q)
    (d : T → D) (gen : Algebra.adjoin A (Set.range d) = ⊤)
    (h : A) (int : ∀ t, IsIntegral A (q (algebraMap A D h * d t))) :
    ∀ x : R, ∃ k : ℕ, algebraMap A R h ^ k * x ∈ integralClosure A R := by
  let S := (integralClosure A R).comap q
  have lim : h • (Set.range d) ⊆ (↑S : Set D) := by
    rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
    change h • d t ∈ S
    rw [Algebra.smul_def]
    exact int t
  intro x
  obtain ⟨y,rfl⟩ := surj x
  obtain ⟨k,hk⟩ := Algebra.pow_smul_mem_of_smul_subset_of_mem_adjoin
    h (Set.range d) S lim (x := y) (by rw [gen]; trivial) (S.algebraMap_mem h)
  refine ⟨k,?_⟩
  have goal : q (h ^ k • y) ∈ integralClosure A R := hk k le_rfl
  rwa [map_smul,Algebra.smul_def,map_pow] at goal

private lemma specialize {A R L : Type} [CommRing A] [CommRing R] [Algebra A R]
    [FaithfulSMul A R] [Field L] [IsAlgClosed L] (φ : A →+* L) (h : A) (ne : φ h ≠ 0)
    (clear : ∀ x : R, ∃ k : ℕ, algebraMap A R h ^ k * x ∈ integralClosure A R) :
    ∃ f : R →+* L, ∀ a, f (algebraMap A R a) = φ a := by
  have : FaithfulSMul A (integralClosure A R) := by
    rw [faithfulSMul_iff_algebraMap_injective]
    exact fun _ _ eq => FaithfulSMul.algebraMap_injective A R (congrArg Subtype.val eq)
  obtain ⟨e,he⟩ := over_integral (S := integralClosure A R) φ
  obtain ⟨f,ext⟩ := clear_denominators (integralClosure A R) e
    (algebraMap A (integralClosure A R) h) (by rwa [he]) clear
  exact ⟨f,fun a => (ext (algebraMap A (integralClosure A R) a)).trans (he a)⟩

private lemma open_lift_gen {A D T : Type} [CommRing A] [IsDomain A] [CommRing D]
    [IsDomain D] [Algebra A D] [FaithfulSMul A D] [Algebra.FiniteType A D] [Finite T]
    (d : T → D) (gen : Algebra.adjoin A (Set.range d) = ⊤) :
    ∃ (h : A) (p : T → Polynomial A), h ≠ 0 ∧ (∀ t, (p t).Monic) ∧
      ∀ (L : Type) [Field L] [IsAlgClosed L] (φ : A →+* L), φ h ≠ 0 →
        ∃ ψ : D →+* L, (∀ a, ψ (algebraMap A D a) = φ a) ∧
          ∀ t, Polynomial.eval₂ φ (φ h * ψ (d t)) (p t) = 0 := by
  obtain ⟨I,h,ne,pr,com,int⟩ := integral_fiber (A := A) d
  have : FaithfulSMul A (D ⧸ I) := by
    rw [faithfulSMul_iff_algebraMap_injective,RingHom.injective_iff_ker_eq_bot]
    ext a
    rw [RingHom.mem_ker,← Ideal.Quotient.mk_algebraMap,Ideal.Quotient.eq_zero_iff_mem]
    exact (Ideal.mem_comap (f := algebraMap A D) (K := I) (x := a)).symm.trans
      (by rw [com])
  let q := Ideal.Quotient.mkₐ A I
  have clear := clear_generators q (Ideal.Quotient.mkₐ_surjective A I) d gen h int
  unfold IsIntegral RingHom.IsIntegralElem at int
  choose p mono eq using int
  refine ⟨h,p,ne,mono,?_⟩
  intro L _ _ φ nv
  obtain ⟨f,hf⟩ := specialize φ h nv clear
  refine ⟨f.comp (Ideal.Quotient.mk I),fun a => hf a,?_⟩
  intro t
  have base : f.comp (algebraMap A (D ⧸ I)) = φ := RingHom.ext hf
  have w := congrArg f (eq t)
  rw [Polynomial.hom_eval₂,base,map_mul,map_mul,Ideal.Quotient.mk_algebraMap,hf,map_zero] at w
  exact w

/-- Simultaneous specialization over a nonempty principal open, with
monic relations chosen before the point and residue field. -/
theorem open_lift {A D T : Type} [CommRing A] [IsDomain A] [CommRing D]
    [IsDomain D] [Algebra A D] [FaithfulSMul A D] [Algebra.FiniteType A D] [Finite T]
    (d : T → D) :
    ∃ (h : A) (p : T → Polynomial A), h ≠ 0 ∧ (∀ t, (p t).Monic) ∧
      ∀ (L : Type) [Field L] [IsAlgClosed L] (φ : A →+* L), φ h ≠ 0 →
        ∃ ψ : D →+* L, (∀ a, ψ (algebraMap A D a) = φ a) ∧
          ∀ t, Polynomial.eval₂ φ (φ h * ψ (d t)) (p t) = 0 := by
  classical
  obtain ⟨s,gen⟩ := Algebra.FiniteType.out (R := A) (A := D)
  let d' : T ⊕ (↥s) → D := Sum.elim d Subtype.val
  have top : Algebra.adjoin A (Set.range d') = ⊤ := by
    apply eq_top_iff.mpr
    rw [← gen]
    exact Algebra.adjoin_mono fun x hx => ⟨Sum.inr ⟨x,hx⟩,rfl⟩
  obtain ⟨h,p,ne,mono,lift⟩ := open_lift_gen d' top
  refine ⟨h,fun t => p (Sum.inl t),ne,fun t => mono _,?_⟩
  intro L _ _ φ nv
  obtain ⟨ψ,e,r⟩ := lift L φ nv
  exact ⟨ψ,e,fun t => r (Sum.inl t)⟩

end MarkPointFibre

section
noncomputable section
-- Separable-point construction adapted from our V4SeparableTorusRootExtraction.
namespace MarkPointSep
open TensorProduct
open scoped nonZeroDivisors


variable {F B A : Type} [Field F] [Field B] [Algebra F B] [CommRing A] [Algebra F A]


section
open Polynomial
-- Denominator identities from MarkPointFibre in V4IntegralAdjointBasisComparison.
set_option maxHeartbeats 1900000 in
private lemma clear_poly (A : Type) [CommRing A] [IsDomain A]
    {K : Type} [Field K] [Algebra A K] [IsFractionRing A K] (g : Polynomial K) :
    ∃ (b : A) (P : Polynomial A), b ≠ 0 ∧
      P.map (algebraMap A K) = C (algebraMap A K b) * g := by
  obtain ⟨b,hb,h⟩ := IsLocalization.integerNormalization_spec A⁰ g
  refine ⟨b,IsLocalization.integerNormalization A⁰ g,nonZeroDivisors.ne_zero hb,?_⟩
  rw [h,← IsScalarTower.algebraMap_smul K b g,smul_eq_C_mul]

set_option maxHeartbeats 1900000 in
private lemma clear_identity (A : Type) [CommRing A] [IsDomain A]
    {K : Type} [Field K] [Algebra A K] [IsFractionRing A K] (g : Polynomial K)
    (sep : g.Separable) :
    ∃ (P U W : Polynomial A) (b c : A), P.leadingCoeff ≠ 0 ∧ b ≠ 0 ∧
      U * P + W * P.derivative = C b ∧ P.map (algebraMap A K) = C (algebraMap A K c) * g := by
  obtain ⟨c,P,nc,hp⟩ := clear_poly A g
  have nz : P.leadingCoeff ≠ 0 := by
    rw [Ne,leadingCoeff_eq_zero]
    intro eq
    apply mul_ne_zero (C_ne_zero.mpr (show algebraMap A K c ≠ 0 from
      fun h => nc (IsFractionRing.to_map_eq_zero_iff.mp h))) sep.ne_zero
    rw [← hp,eq,Polynomial.map_zero]
  obtain ⟨u,w,id⟩ := sep
  obtain ⟨a,U,na,hu⟩ := clear_poly A u
  obtain ⟨d,W,nd,hw⟩ := clear_poly A w
  refine ⟨P,C d * U,C a * W,c * a * d,c,nz,mul_ne_zero (mul_ne_zero nc na) nd,?_,hp⟩
  apply Polynomial.map_injective (algebraMap A K) (IsFractionRing.injective A K)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    ← derivative_map,hu,hw,hp,derivative_C_mul,RingHom.map_mul]
  rw [show C (algebraMap A K c) * C (algebraMap A K a) * C (algebraMap A K d) =
      C (algebraMap A K c) * C (algebraMap A K a) * C (algebraMap A K d) *
        (u * g + w * g.derivative) by rw [id,mul_one]]
  ring


set_option maxHeartbeats 1900000 in
lemma clear_eqn (A : Type) [CommRing A] [IsDomain A] {K L : Type} [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K] [Algebra A L] [Algebra K L] [IsScalarTower A K L]
    (x : L) (hx : IsSeparable K x) :
    ∃ (P U W : Polynomial A) (b : A), b ≠ 0 ∧
      U * P + W * P.derivative = Polynomial.C b ∧ P.eval₂ (algebraMap A L) x = 0 := by
  obtain ⟨P,U,W,b,c,_,hb,bez,rel⟩ := clear_identity A (minpoly K x) hx
  refine ⟨P,U,W,b,hb,bez,?_⟩
  rw [IsScalarTower.algebraMap_eq A K L,← Polynomial.eval₂_map,rel,Polynomial.eval₂_mul,
    ← Polynomial.aeval_def,← Polynomial.aeval_def,minpoly.aeval,mul_zero]

set_option maxHeartbeats 1900000 in
lemma specField [IsAlgClosed B] {T K L I : Type} [CommRing T] [IsDomain T] [Field K] [Field L]
    [Algebra T K] [IsFractionRing T K] [Algebra T L] [Algebra K L] [IsScalarTower T K L]
    [Algebra.IsSeparable K L] [Algebra F T] [Finite I]
    (hT : ∀ x : T, x ≠ 0 → ∃ φ : T →ₐ[F] F, φ x ≠ 0)
    (D : Subalgebra T L) [Algebra.FiniteType T D] (u : I → D) :
    ∃ ψ : D →+* B, (∀ c : F, ψ (algebraMap T D (algebraMap F T c)) = algebraMap F B c) ∧
      ∀ i, IsSeparable F (ψ (u i)) := by
  classical
  let := Fintype.ofFinite I
  choose P U W b nb bez root using
    fun i => clear_eqn T (K:=K) (u i).val (Algebra.IsSeparable.isSeparable K _)
  have : FaithfulSMul T D := by
    rw [faithfulSMul_iff_algebraMap_injective]
    intro a b e
    apply (algebraMap K L).injective.comp (IsFractionRing.injective T K)
    rw [Function.comp_apply,Function.comp_apply,← IsScalarTower.algebraMap_apply T K L,
      ← IsScalarTower.algebraMap_apply T K L]
    exact congrArg D.val e
  obtain ⟨h,_,nh,_,lift⟩ := MarkPointFibre.open_lift (A:=T) u
  obtain ⟨φ,hφ⟩ := hT (h * ∏ i, b i)
    (mul_ne_zero nh (Finset.prod_ne_zero_iff.mpr fun i _ => nb i))
  rw [map_mul,map_prod,mul_ne_zero_iff,Finset.prod_ne_zero_iff] at hφ
  let e := (algebraMap F B).comp φ.toRingHom
  obtain ⟨ψ,hψ,_⟩ := lift B e (fun h' => hφ.1 ((map_eq_zero (algebraMap F B)).mp h'))
  refine ⟨ψ,fun c => ?_, fun i => ?_⟩
  · rw [hψ]
    change algebraMap F B (φ _) = _
    rw [φ.commutes]
    rfl
  have sep : ((P i).map φ.toRingHom).Separable := by
    have eq := congrArg (Polynomial.map φ.toRingHom) (bez i)
    simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,← Polynomial.derivative_map] at eq
    refine ⟨Polynomial.C ((φ (b i))⁻¹) * (U i).map φ.toRingHom,
      Polynomial.C ((φ (b i))⁻¹) * (W i).map φ.toRingHom, ?_⟩
    rw [mul_assoc,mul_assoc,← mul_add,eq]
    change Polynomial.C ((φ (b i))⁻¹) * Polynomial.C (φ (b i)) = 1
    rw [← RingHom.map_mul,inv_mul_cancel₀ (hφ.2 i (Finset.mem_univ i)),map_one]
  apply sep.of_dvd
  apply minpoly.dvd
  have hz : (P i).eval₂ (algebraMap T D) (u i) = 0 := by
    apply (show Function.Injective D.val.toRingHom from Subtype.val_injective)
    rw [Polynomial.hom_eval₂, map_zero]
    exact root i
  have hy := congrArg ψ hz
  rw [Polynomial.hom_eval₂,map_zero,show ψ.comp (algebraMap T D) = e from RingHom.ext hψ] at hy
  rw [Polynomial.aeval_def,Polynomial.eval₂_map]
  exact hy
end

set_option maxHeartbeats 1900000 in
lemma pointTrans {K : Type} [Field K] [Algebra F K] [Infinite F] {s : Finset K}
    (h : IsTranscendenceBasis F ((↑) : s → K)) :
    ∀ x : Algebra.adjoin F (s : Set K), x ≠ 0 →
      ∃ φ : Algebra.adjoin F (s : Set K) →ₐ[F] F, φ x ≠ 0 := by
  have ha : Set.range ((↑) : s → K) = (s : Set K) := Subtype.range_val
  rw [← ha]
  intro x hx
  let e := h.1.aevalEquiv
  have hn := (map_ne_zero_iff e.symm e.symm.injective).mpr hx
  obtain ⟨z,hz⟩ : ∃ z : s → F, MvPolynomial.eval z (e.symm x) ≠ 0 := by
    by_contra! hzero
    exact hn (MvPolynomial.funext fun z => by rw [hzero,map_zero])
  exact ⟨(MvPolynomial.aeval z).comp e.symm.toAlgHom,hz⟩

set_option maxHeartbeats 1900000 in
lemma goodPow [IsAlgClosed B] [IsDomain (A ⊗[F] B)] (p : ℕ) [Fact p.Prime] [CharP F p]
    {ι : Type} [Fintype ι] (v : ι → A) (h : LinearIndependent F v) :
    LinearIndependent F (fun i => v i ^ p) := by
  have hp := (Fact.out : p.Prime)
  have : IsDomain (B ⊗[F] A) := Function.Injective.isDomain
      (Algebra.TensorProduct.comm F B A) (Algebra.TensorProduct.comm F B A).injective
  have : CharP (B ⊗[F] A) p := charP_of_injective_algebraMap (algebraMap F (B ⊗[F] A)).injective p
  have hb := Module.Flat.linearIndependent_one_tmul (S := B) h
  rw [Fintype.linearIndependent_iff] at hb ⊢
  intro g he
  choose d hd using fun i => IsAlgClosed.exists_pow_nat_eq (algebraMap F B (g i)) hp.pos
  have hz : (∑ i, d i • ((1:B) ⊗ₜ[F] v i)) ^ p = 0 := by
    rw [← frobenius_def, map_sum]
    have ef := congrArg (Algebra.TensorProduct.includeRight (A:=B) (R:=F)) he
    rw [map_sum,map_zero] at ef
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ef
    rw [frobenius_def,smul_pow,hd,algebraMap_smul,map_smul,map_pow]
    rfl
  have hd0 := hb d ((pow_eq_zero_iff hp.ne_zero).mp hz)
  intro i
  apply (algebraMap F B).injective
  rw [map_zero, ← hd, hd0, zero_pow hp.ne_zero]

set_option maxHeartbeats 1900000 in
lemma fracPow [IsAlgClosed B] [IsDomain A] [IsDomain (A ⊗[F] B)]
    (p : ℕ) [Fact p.Prime] [CharP F p] (s : Finset (FractionRing A))
    (h : LinearIndepOn F id (s : Set (FractionRing A))) :
    LinearIndepOn F (· ^ p) (s : Set (FractionRing A)) := by
  classical
  let K := FractionRing A
  let e := IsScalarTower.toAlgHom F A K
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite A⁰ (fun i : s => (i.val : K))
  choose u hu using hb
  let a : K := algebraMap A K b.val
  have na : a ≠ 0 := fun ha => nonZeroDivisors.ne_zero b.property
    (IsFractionRing.to_map_eq_zero_iff.mp ha)
  have mult (c : K) (hc : c ≠ 0) : LinearIndependent F (fun i : s => c * (i.val : K)) :=
    LinearIndependent.map' (v := fun i : s => (i.val : K)) h (LinearMap.mulLeft F c)
      (LinearMap.ker_eq_bot.mpr (show Function.Injective (fun t : K => c * t) from
        fun _ _ he => mul_left_cancel₀ hc he))
  have hd (i : s) : e (u i) = a * (i.val : K) := (hu i).trans (Algebra.smul_def _ _)
  have li : LinearIndependent F u := by
    apply LinearIndependent.of_comp e.toLinearMap
    convert mult a na using 1
    exact funext hd
  have lip := goodPow (F:=F) (B:=B) p u li
  have li' := lip.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr (IsFractionRing.injective A K))
  apply LinearIndependent.of_comp (LinearMap.mulLeft F (a ^ p))
  convert li' using 1
  ext i
  change a ^ p * (i.val : K) ^ p = e (u i ^ p)
  rw [map_pow,hd,mul_pow]

open scoped IntermediateField.algebraAdjoinAdjoin
set_option maxHeartbeats 1900000 in
lemma specAlg [IsAlgClosed B] [Infinite F] [IsDomain A] [IsDomain (A ⊗[F] B)]
    [Algebra.FiniteType F A] (p : ℕ) [Fact p.Prime] [CharP F p]
    {I : Type} [Finite I] (u : I → A) (r : A) (hr : r ≠ 0) :
    ∃ ψ : A →ₐ[F] B, ψ r ≠ 0 ∧ ∀ i, IsSeparable F (ψ (u i)) := by
  classical
  let L := FractionRing A
  have : Algebra.EssFiniteType A L := Algebra.EssFiniteType.of_isLocalization L A⁰
  have : Algebra.EssFiniteType F L := .comp F A L
  obtain ⟨s,hs,hsep⟩ :=
    exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow_of_essFiniteType
      p Fact.out (fracPow (A:=A) (F:=F) (B:=B) p)
  let T := Algebra.adjoin F (s : Set L)
  let K := IntermediateField.adjoin F (s : Set L)
  obtain ⟨S,hS⟩ := Algebra.FiniteType.out (R:=F) (A:=A)
  let e := IsScalarTower.toAlgHom F A L
  let Z := insert (e r)⁻¹ (e '' (S : Set A))
  let D := Algebra.adjoin T Z
  have : Algebra.FiniteType T D := .adjoin_of_finite
    ((S.finite_toSet.image e).insert _)
  have hm (a : A) : e a ∈ D := by
    have hle : (⊤ : Subalgebra F A) ≤ (D.restrictScalars F).comap e := by
      rw [← hS]
      exact Algebra.adjoin_le fun x hx => Algebra.subset_adjoin (show e x ∈ Z from
        Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hx))
    exact hle (show a ∈ (⊤ : Subalgebra F A) from trivial)
  let eD : A →ₐ[F] D := e.codRestrict (D.restrictScalars F) hm
  obtain ⟨ψ,hψ,hse⟩ := specField (F:=F) (K:=K) (B:=B) (pointTrans hs) D (eD ∘ u)
  refine ⟨{ toRingHom := ψ.comp eD.toRingHom
            commutes' := fun c => ?_ },?_,hse⟩
  · change ψ (eD (algebraMap F A c)) = _
    rw [eD.commutes]
    exact hψ c
  · let j : D := ⟨(e r)⁻¹,Algebra.subset_adjoin (Set.mem_insert _ _)⟩
    have eq : eD r * j = 1 := by
      apply Subtype.ext
      exact mul_inv_cancel₀ (show e r ≠ 0 from fun hz => hr (IsFractionRing.to_map_eq_zero_iff.mp hz))
    have ne := congrArg ψ eq
    rw [ψ.map_mul,ψ.map_one] at ne
    exact left_ne_zero_of_mul_eq_one ne



open MvPolynomial
variable {I : Type}
def tPoly (F B : Type) [Field F] [Field B] [Algebra F B]
    {A : Type} [CommRing A] [Algebra F A] (x : I → A) :
    MvPolynomial I B →+* A ⊗[F] B :=
  eval₂Hom (Algebra.TensorProduct.includeRight (R:=F) (A:=A)).toRingHom
    (fun i => x i ⊗ₜ[F] (1:B))

set_option maxHeartbeats 1900000 in
lemma tPoly_base (x : I → A) (P : MvPolynomial I F) :
    tPoly F B x (MvPolynomial.map (algebraMap F B) P) =
      (aeval x P) ⊗ₜ[F] (1:B) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [map_C,aeval_C,tPoly,eval₂Hom_C]
    exact (Algebra.TensorProduct.includeRight (R:=F) (A:=A) (B:=B)).commutes c
  | add p q hp hq => rw [(MvPolynomial.map (algebraMap F B)).map_add,(tPoly F B x).map_add,hp,hq,map_add (aeval x : MvPolynomial I F →ₐ[F] A),add_tmul]
  | mul_X p i hp =>
    rw [map_mul,map_mul,hp,map_mul,map_X,aeval_X,tPoly,eval₂Hom_X',
      Algebra.TensorProduct.tmul_mul_tmul,one_mul]

set_option maxHeartbeats 1900000 in
lemma tPoly_surj (x : I → A) (hx : Function.Surjective (aeval x : MvPolynomial I F →ₐ[F] A)) :
    Function.Surjective (tPoly F B x) := by
  intro z
  induction z using TensorProduct.inductionOn with
  | add p q hp hq =>
    obtain ⟨p,rfl⟩ := hp
    obtain ⟨q,rfl⟩ := hq
    exact ⟨p+q,(tPoly F B x).map_add _ _⟩
  | tmul a b =>
    obtain ⟨p,rfl⟩ := hx a
    refine ⟨MvPolynomial.map (algebraMap F B) p * C b,?_⟩
    rw [map_mul,tPoly_base,tPoly,eval₂Hom_C]
    change _ * ((1:A) ⊗ₜ[F] b) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]

def tLift (ψ : A →ₐ[F] B) : A ⊗[F] B →ₐ[F] B :=
  Algebra.TensorProduct.lift ψ (AlgHom.id F B) (fun _ _ => Commute.all _ _)

set_option maxHeartbeats 1900000 in
lemma tLift_eval (ψ : A →ₐ[F] B) (x : I → A) (P : MvPolynomial I B) :
    tLift ψ (tPoly F B x P) = eval (ψ ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [tPoly,eval₂Hom_C,eval_C]
    change tLift ψ ((1:A) ⊗ₜ[F] c) = c
    rw [tLift,Algebra.TensorProduct.lift_tmul,map_one,one_mul]
    rfl
  | add p q hp hq => rw [(tPoly F B x).map_add,map_add (tLift ψ),hp,hq,(eval (ψ ∘ x)).map_add]
  | mul_X p i hp =>
    rw [map_mul,map_mul,hp,map_mul,eval_X,tPoly,eval₂Hom_X',tLift,
      Algebra.TensorProduct.lift_tmul,AlgHom.id_apply,mul_one]
    rfl

set_option maxHeartbeats 1900000 in
lemma specFrom [IsAlgClosed B] [Infinite F] [Algebra.IsIntegral F B] [Finite I]
    (p : ℕ) [Fact p.Prime] [CharP F p] (x : I → A)
    (hx : Function.Surjective (aeval x : MvPolynomial I F →ₐ[F] A))
    (V : MvPolynomial I B → Prop) (hir : ∀ P Q, V (P*Q) → V P ∨ V Q)
    (hv : ∀ P, V P ↔ tPoly F B x P = 0) (f : MvPolynomial I B) (hn : ¬ V f) :
    ∃ a : I → B, eval a f ≠ 0 ∧ (∀ q, V q → eval a q = 0) ∧ ∀ i, IsSeparable F (a i) := by
  have nf := mt (hv f).mpr hn
  have : Nontrivial (A ⊗[F] B) := ⟨_,_,nf⟩
  have : NoZeroDivisors (A ⊗[F] B) := by
    constructor
    intro a b
    obtain ⟨P,rfl⟩ := tPoly_surj x hx a
    obtain ⟨Q,rfl⟩ := tPoly_surj x hx b
    rw [← map_mul,← hv,← hv,← hv]
    exact hir P Q
  have : IsDomain (A ⊗[F] B) := NoZeroDivisors.to_isDomain _
  have : IsDomain A := by
    apply Function.Injective.isDomain (algebraMap A (A ⊗[F] B))
    intro a b hab
    apply Module.Flat.tensorProduct_mk_injective F A B
    have h := congrArg (Algebra.TensorProduct.comm F A B) hab
    change (Algebra.TensorProduct.comm F A B) (a ⊗ₜ[F] (1:B)) =
      (Algebra.TensorProduct.comm F A B) (b ⊗ₜ[F] (1:B)) at h
    rw [Algebra.TensorProduct.comm_tmul,Algebra.TensorProduct.comm_tmul] at h
    exact h
  have : Algebra.FiniteType F A := .of_surjective _ hx
  obtain ⟨r,nr,g,hg⟩ := (Algebra.IsIntegral.isIntegral (R:=A) (tPoly F B x f)).isAlgebraic.exists_ne_zero_dvd
    (mem_nonZeroDivisors_of_ne_zero nf)
  obtain ⟨ψ,hψ,hs⟩ := specAlg (B:=B) (F:=F) p x r nr
  refine ⟨ψ ∘ x,?_,fun q hq => ?_,hs⟩
  · intro hz
    have e := congrArg (tLift ψ) hg
    rw [map_mul,tLift_eval,hz,zero_mul] at e
    change tLift ψ (r ⊗ₜ[F] (1:B)) = 0 at e
    rw [tLift, Algebra.TensorProduct.lift_tmul,map_one,mul_one] at e
    exact hψ e
  · rw [← tLift_eval, (hv q).mp hq, map_zero]

set_option maxHeartbeats 1900000 in
lemma hitPoint [IsAlgClosed B] [Infinite F] [Algebra.IsIntegral F B] [Finite I]
    (p : ℕ) [Fact p.Prime] [CharP F p] {Y : Type} (v : Y → I → B)
    (V : MvPolynomial I B → Prop) (hv : ∀ q, V q ↔ ∀ y, eval (v y) q = 0)
    (hir : ∀ P Q, V (P*Q) → V P ∨ V Q)
    (hrat : ∀ f, V f → f ∈ Ideal.span {q | V q ∧ ∃ a : MvPolynomial I F,
      MvPolynomial.map (algebraMap F B) a = q}) (f : MvPolynomial I B) (hn : ¬ V f) :
    ∃ a : I → B, eval a f ≠ 0 ∧ (∀ q, V q → eval a q = 0) ∧ ∀ i, IsSeparable F (a i) := by
  let e : MvPolynomial I F →ₐ[F] (Y → B) := aeval (fun i y => v y i)
  let D := e.range
  let x : I → D := fun i => e.rangeRestrict (X i)
  have hx : Function.Surjective (aeval x : MvPolynomial I F →ₐ[F] D) := by
    rw [show (aeval x : MvPolynomial I F →ₐ[F] D) = e.rangeRestrict from by
      ext i; rw [aeval_X]]
    exact e.rangeRestrict_surjective
  let ρ (y : Y) := (Pi.evalAlgHom F (fun _ : Y => B) y).comp D.val
  have he (y : Y) : ρ y ∘ x = v y := by
    ext i
    change (aeval (fun i y => v y i) (X i : MvPolynomial I F) : Y → B) y = _
    rw [aeval_X]
  apply specFrom p x hx V hir _ f hn
  intro q
  constructor
  · intro hq
    have hle : Ideal.span {q | V q ∧ ∃ a : MvPolynomial I F,
        MvPolynomial.map (algebraMap F B) a = q} ≤ RingHom.ker (tPoly F B x) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨hs,a,rfl⟩
      rw [SetLike.mem_coe,RingHom.mem_ker,tPoly_base]
      have eq : aeval x a = 0 := by
        apply Subtype.ext
        ext y
        change ρ y (aeval x a) = 0
        rw [comp_aeval_apply]
        have h := (hv _).mp hs y
        rw [eval_map,← he y] at h
        exact h
      rw [eq,zero_tmul]
    exact hle (hrat q hq)
  · intro eq
    apply (hv q).mpr
    intro y
    rw [← he,← tLift_eval,eq,map_zero]

open LiuWeyl.WY SatakeData

set_option maxHeartbeats 1900000 in
lemma hit {F : Type} [Field F] [Infinite F] (p : ℕ) [Fact p.Prime] [CharP F p]
    {m : ℕ} (H : Subgroup (M (AlgebraicClosure F) m)ˣ)
    (hcl : ∀ x : (M (AlgebraicClosure F) m)ˣ, (∀ f, vanish H f →
      eval (coord x.val x.inv) f = 0) → x ∈ H)
    (hirr : ∀ f g, vanish H (f*g) → vanish H f ∨ vanish H g)
    (hrat : ∀ f, vanish H f → f ∈ Ideal.span {q | vanish H q ∧
      ∃ a : MvPolynomial (Bi m) F, MvPolynomial.map (algebraMap F (AlgebraicClosure F)) a = q})
    (f : MvPolynomial (Bi m) (AlgebraicClosure F)) (hne : ¬ vanish H f) :
    ∃ x ∈ H, eval (coord x.val x.inv) f ≠ 0 ∧ ∀ i j, IsSeparable F (x.val i j) := by
  classical
  let B := AlgebraicClosure F
  let v := fun x : H => coord x.val.val x.val.inv
  have hv (q) : vanish H q ↔ ∀ y, eval (v y) q = 0 :=
    ⟨fun h y => h y.val y.property,fun h y hy => h ⟨y,hy⟩⟩
  obtain ⟨a,hne',hvan,hsep⟩ := hitPoint p v (vanish H) hv hirr hrat f hne
  let A : Bool → M B m := fun b i j => a (b,i,j)
  have inv (b : Bool) : A b * A (!b) = 1 := by
    ext i j
    let q : MvPolynomial (Bi m) B :=
      (∑ k, X (b,i,k) * X (!b,k,j)) - C ((1 : M B m) i j)
    have hz : vanish H q := by
      intro y _
      have mul : (if b then y.val else y.inv) * (if !b then y.val else y.inv) = 1 := by
        cases b
        · exact y.inv_val
        · exact y.val_inv
      have h := congrArg (fun z : M B m => z i j) mul
      cases b <;> simpa [q,SatakeData.coord,Matrix.mul_apply,sub_eq_zero] using h
    rw [Matrix.mul_apply]
    simpa [q,A,sub_eq_zero] using hvan q hz
  let x : (M B m)ˣ := ⟨A true,A false,inv true,inv false⟩
  have hx : coord x.val x.inv = a := by
    funext i
    rcases i with ⟨_|_,i,j⟩ <;> rfl
  refine ⟨x,hcl x ?_,?_,fun i j => hsep (true,i,j)⟩
  · rw [hx]
    exact hvan
  · rwa [hx]
end MarkPointSep
end
end
