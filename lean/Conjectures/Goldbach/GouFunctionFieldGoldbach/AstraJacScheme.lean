import Mathlib.RingTheory.Smooth.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraQuarticNak
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProjectiveSpace.CoordinateModel
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ReducedInducedClosedSubscheme
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraHyperJac
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraQuarticTransport
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.RingHom.Locally
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraElimPoly

private noncomputable abbrev gouGuard_AstraJacScheme_IsReduced := @IsReduced
private noncomputable abbrev gouGuard_AstraJacScheme_sub_zero := @sub_zero

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraQuarticJac
section
section
open MvPolynomial
namespace AstraQuarticPencil
noncomputable section

variable {A B σ : Type} [CommRing A] [CommRing B] [Algebra A B] [Fintype σ]
set_option maxHeartbeats 800000 in
abbrev Eqn (f : MvPolynomial σ A) := Ideal.span ({f} : Set (MvPolynomial σ A))
set_option maxHeartbeats 800000 in
abbrev Coord (f : MvPolynomial σ A) := MvPolynomial σ A ⧸ Eqn f
set_option maxHeartbeats 800000 in
lemma linearization (l : MvPolynomial σ A →ₐ[A] B) (a : B) (ha : a*a = 0) (w : σ → B)
    (r : MvPolynomial σ A) :
    aeval (fun i => l (X i) - a*w i) r =
      l r - a * ∑ i, w i * l (pderiv i r) := by
  classical
  induction r using MvPolynomial.induction_on with
  | C z => simp [← algebraMap_eq]
  | add r s e g =>
    simp only [map_add,e,g,mul_add,Finset.sum_add_distrib]
    ring
  | mul_X r i e =>
    rw [map_mul,aeval_X,e,map_mul]
    have t : (∑ j, w j * l (pderiv j (r * X i))) =
        (∑ j, w j * l (pderiv j r)) * l (X i) + w i * l r := by
      simp only [pderiv_mul,map_add,map_mul,pderiv_X,mul_add,Finset.sum_add_distrib,
        ← mul_assoc,← Finset.sum_mul]
      congr 1
      simp [Pi.single_apply,apply_ite l]
    rw [t]
    let v := ∑ j, w j * l (pderiv j r)
    change (l r - a*v)*(l (X i)-a*w i) = l r * l (X i) - a*(v*l (X i)+w i*l r)
    linear_combination (v*w i)*ha
set_option maxHeartbeats 800000 in
lemma right_inverse (f : MvPolynomial σ A) (h : ∀ {Ω : Type} [Field Ω]
    (φ : MvPolynomial σ A →+* Ω), φ f = 0 → ∃ j, φ (pderiv j f) ≠ 0) :
    ∃ v : σ → MvPolynomial σ A, (∑ i, v i * pderiv i f) - 1 ∈ Eqn f := by
  let m := Ideal.Quotient.mk (Eqn f)
  let D := fun i => m (pderiv i f)
  have h1 : Ideal.span (Set.range D) = ⊤ := by
    by_contra h0
    obtain ⟨M,hM,hmem⟩ := Ideal.exists_le_maximal _ h0
    let : Field (Coord f ⧸ M) := Ideal.Quotient.field M
    let φ := (Ideal.Quotient.mk M).comp m
    have hφ : φ f = 0 := by
      rw [RingHom.comp_apply,show m f = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl),map_zero]
    obtain ⟨i,hi⟩ := h φ hφ
    exact hi (Ideal.Quotient.eq_zero_iff_mem.mpr (hmem (Ideal.subset_span (Set.mem_range_self i))))
  obtain ⟨v,hv⟩ := Ideal.mem_span_range_iff_exists_fun.mp ((Ideal.eq_top_iff_one _).mp h1)
  choose w hw using fun i => Ideal.Quotient.mk_surjective (v i)
  refine ⟨w,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [map_sub,map_one,sub_eq_zero,map_sum]
  simp only [map_mul,hw]
  exact hv

set_option maxHeartbeats 800000 in
theorem smooth (f : MvPolynomial σ A) (h : ∀ {Ω : Type} [Field Ω]
    (φ : MvPolynomial σ A →+* Ω), φ f = 0 → ∃ j, φ (pderiv j f) ≠ 0) :
    Algebra.Smooth A (Coord f) := by
  obtain ⟨v,hv⟩ := right_inverse f h
  refine ⟨Algebra.FormallySmooth.of_comp_surjective ?_,.quotient (Submodule.fg_span (by simp))⟩
  intro T _ _ K sq g
  let m := Ideal.Quotient.mkₐ A (Eqn f)
  let u := Ideal.Quotient.mkₐ A K
  obtain ⟨l,hl⟩ := Algebra.FormallySmooth.comp_surjective A (MvPolynomial σ A) K sq (g.comp m)
  have hl' : u.comp l = g.comp m := hl
  have liftK (r : MvPolynomial σ A) (hr : r ∈ Eqn f) : l r ∈ K := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change u.comp l r = 0
    rw [hl',AlgHom.comp_apply,show m r = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hr,map_zero]
  have la := liftK f (Ideal.subset_span rfl)
  have prod {x : T} (hx : x ∈ K) : l f * x = 0 := by
    have he := Ideal.mul_mem_mul la hx
    rw [← pow_two,sq] at he
    exact he
  let w := fun i => l (v i)
  let z := aeval (R:=A) (fun i => l (X i) - l f * w i)
  have hz : z f = 0 := by
    rw [show z f = _ from linearization l (l f) (prod la) w f]
    have e := prod (liftK _ hv)
    simp only [map_sub,map_sum,map_mul,map_one,mul_sub,mul_one] at e
    exact sub_eq_zero.mpr (sub_eq_zero.mp e).symm
  have hker : Eqn f ≤ RingHom.ker z.toRingHom :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hz)
  refine ⟨Ideal.Quotient.liftₐ _ z hker, Ideal.Quotient.algHom_ext A ?_⟩
  change (u.comp _).comp m = g.comp m
  rw [AlgHom.comp_assoc,← hl']
  change u.comp z = u.comp l
  apply MvPolynomial.algHom_ext
  intro i
  have hu : u (l f) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr la
  simp [z,hu]

end
end AstraQuarticPencil

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraQuarticSmooth
section
section
open MvPolynomial
namespace AstraQuarticPencil
noncomputable section

variable {A B σ τ : Type} [CommRing A] [CommRing B]
set_option maxHeartbeats 900000 in
lemma chain (e : MvPolynomial σ A →+* MvPolynomial τ B)
    (h : ∀ a, ∃ b, e (C a) = C b)
    (i : σ) (j : τ) (hii : e (X i) = X j)
    (hd : ∀ r, r ≠ i → pderiv j (e (X r)) = 0) (f : MvPolynomial σ A) :
    e (pderiv i f) = pderiv j (e f) := by
  induction f using MvPolynomial.induction_on with
  | C a => obtain ⟨b,hb⟩ := h a; rw [hb,pderiv_C,pderiv_C,map_zero]
  | add r s hr hs => rw [map_add,map_add,hr,hs,map_add,map_add]
  | mul_X r x hr =>
    rw [pderiv_mul,map_add,map_mul,map_mul,hr,map_mul,pderiv_mul]
    by_cases hx : x = i
    · rw [hx,hii,pderiv_X_self,pderiv_X_self,map_one]
    · rw [pderiv_X_of_ne hx,map_zero,hd x hx]

variable {k : Type} [Field k] {n : ℕ}
  (p : MvPolynomial (Fin n) k)
set_option maxHeartbeats 900000 in
def Good (H : Polynomial k) := ∀ {Ω : Type} [Field Ω] (φ : R (Polynomial k) n →+* Ω),
        φ (C H) ≠ 0 → φ (q p) = 0 → ∀ i : V n, φ (X i) ≠ 0 →
        ∃ j : V n, j ≠ i ∧ φ (pderiv j (q p)) ≠ 0

variable (a : Polynomial k →+* A)
set_option maxHeartbeats 900000 in
def chartEval (i : V n) :
    R (Polynomial k) n →+* MvPolynomial {j : V n // j ≠ i} A :=
  eval₂Hom (C.comp a) (fun j => if h : j = i then 1 else X ⟨j,h⟩)
set_option maxHeartbeats 900000 in
@[simp] lemma chartC (i : V n) (r : Polynomial k) :
    chartEval a i (C r) = C (a r) := eval₂Hom_C _ _ _
set_option maxHeartbeats 900000 in
@[simp] lemma chartSelf (i : V n) :
    chartEval a i (X i) = 1 := by simp [chartEval]
set_option maxHeartbeats 900000 in
lemma chartOther (i : V n) {j : V n} (h : j ≠ i) :
    chartEval a i (X j) = X ⟨j,h⟩ := by simp [chartEval,h]
set_option maxHeartbeats 900000 in
lemma chartSmooth {H : Polynomial k} (hH : Good p H) (hu : IsUnit (a H)) (i : V n) :
    Algebra.Smooth A (Coord (chartEval a i (q p))) := by
  apply smooth
  intro Ω _ φ hf
  have h : φ (chartEval a i (C H)) ≠ 0 := by rw [chartC]; exact ((hu.map C).map φ).ne_zero
  obtain ⟨j,hji,hj⟩ := hH (φ.comp (chartEval a i)) h hf i
    (by rw [RingHom.comp_apply,chartSelf,map_one];exact one_ne_zero)
  refine ⟨⟨j,hji⟩,?_⟩
  rw [RingHom.comp_apply,chain _ (fun r => ⟨_,chartC a i r⟩) j ⟨j,hji⟩ (chartOther a i hji) ?_] at hj
  · exact hj
  · intro r hr
    by_cases e : r = i
    · rw [e,chartSelf];simp
    · rw [chartOther a i e,pderiv_X_of_ne (by simp [hr])]

end
end AstraQuarticPencil

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraQuarticBoundary
section
section
open MvPolynomial
namespace AstraQuarticPencil
noncomputable section

variable {A σ : Type} [CommRing A] [DecidableEq σ]

set_option maxHeartbeats 900000 in
def drop (A : Type) [CommRing A] (t : σ) :
    MvPolynomial σ A →+* MvPolynomial {j : σ // j ≠ t} A :=
  eval₂Hom C (fun j => if h : j = t then 0 else X ⟨j,h⟩)
set_option maxHeartbeats 900000 in
@[simp] theorem dropC (t : σ) (a : A) : drop A t (C a) = C a := eval₂Hom_C _ _ _
set_option maxHeartbeats 900000 in
@[simp] theorem dropSelf (t : σ) : drop A t (X t) = 0 := by simp [drop]
set_option maxHeartbeats 900000 in
lemma dropOther (t : σ) {j : σ} (h : j ≠ t) :
    drop A t (X j) = X ⟨j,h⟩ := by simp [drop,h]
set_option maxHeartbeats 900000 in
lemma dropRename (t : σ) (r : MvPolynomial {j : σ // j ≠ t} A) :
    drop A t (rename Subtype.val r) = r := by
  induction r using MvPolynomial.induction_on with
  | C a => simp
  | add r s hr hs => rw [map_add,map_add,hr,hs]
  | mul_X r i hr => rw [map_mul,map_mul,hr,rename_X,dropOther t i.property]
set_option maxHeartbeats 900000 in
lemma quotientDrop (t : σ) (f : MvPolynomial σ A) (J : Ideal (MvPolynomial σ A)) (ht : X t ∈ J) :
    Ideal.Quotient.mk J (rename Subtype.val (drop A t f)) = Ideal.Quotient.mk J f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add r s hr hs => rw [map_add,map_add,map_add,hr,hs,map_add]
  | mul_X r i hr =>
    rw [map_mul,map_mul,map_mul,hr,map_mul]
    by_cases e : i = t
    · rw [e,dropSelf,map_zero,map_zero,Ideal.Quotient.eq_zero_iff_mem.mpr ht]
    · rw [dropOther t e,rename_X]

set_option maxHeartbeats 900000 in
def boundary (t : σ) (f : MvPolynomial σ A) :
    MvPolynomial σ A →+* Coord (drop A t f) :=
  (Ideal.Quotient.mk (Eqn (drop A t f))).comp (drop A t)
set_option maxHeartbeats 900000 in
theorem boundary_surj (t : σ) (f : MvPolynomial σ A) : Function.Surjective (boundary t f) := by
  refine Ideal.Quotient.mk_surjective.comp ?_
  exact fun x => ⟨rename Subtype.val x,dropRename t x⟩
set_option maxHeartbeats 900000 in
lemma boundary_ker (t : σ) (f : MvPolynomial σ A) (J : Ideal (MvPolynomial σ A)) :
    RingHom.ker (boundary t f) ≤ J ↔ X t ∈ J ∧ f ∈ J := by
  constructor
  · intro h
    exact ⟨h (by rw [RingHom.mem_ker,boundary,RingHom.comp_apply,dropSelf,map_zero]),
      h (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl))⟩
  · rintro ⟨ht,hf⟩ r hr
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
      (show Ideal.Quotient.mk (Eqn (drop A t f)) (drop A t r) = 0 from hr))
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← quotientDrop t r J ht,hb,map_mul,map_mul,quotientDrop t f J ht,
      Ideal.Quotient.eq_zero_iff_mem.mpr hf, zero_mul]
variable {k : Type} [Field k] {n : ℕ} (p : MvPolynomial (Fin n) k)
  (a : Polynomial k →+* A) (i : Fin n)
set_option maxHeartbeats 900000 in
abbrev zz (i : Fin n) : {j : V n // j ≠ some i} := ⟨none,by simp⟩
set_option maxHeartbeats 900000 in
lemma boundarySmooth (hn : (2:k) ≠ 0) (hu : IsUnit (a Polynomial.X)) :
    Algebra.Smooth A (Coord (drop A (zz i) (chartEval a (some i) (q p)))) := by
  apply smooth
  intro Ω _ φ hf
  let l := (drop A (zz i)).comp (chartEval a (some i))
  have hn' : (2:Ω) ≠ 0 := by
    simpa only [map_ofNat] using ((isUnit_iff_ne_zero.mpr hn).map (φ.comp (l.comp (C.comp Polynomial.C)))).ne_zero
  have ht : φ (l (C Polynomial.X)) ≠ 0 := by
    rw [show l (C Polynomial.X) = _ from RingHom.comp_apply _ _ _,chartC,dropC]
    exact ((hu.map C).map φ).ne_zero
  have h0 : l (X none) = 0 := by
    rw [show l (X none) = _ from RingHom.comp_apply _ _ _,chartOther _ _ (by simp)]
    exact dropSelf (zz i)
  obtain ⟨j,hji,hj⟩ := infinity_transverse p Polynomial.C Polynomial.X (φ.comp l) hn' ht
    (by rw [RingHom.comp_apply,h0,map_zero]) hf (some i)
    (by simp [l])
  let j' : {j : V n // j ≠ some i} := ⟨some j,hji⟩
  have hj' : j' ≠ zz i := by simp [j',zz]
  have he : l (X (some j)) = X ⟨j',hj'⟩ := by
    simp only [l,RingHom.comp_apply,chartOther _ _ hji]
    exact dropOther (zz i) hj'
  refine ⟨⟨j',hj'⟩,?_⟩
  rw [RingHom.comp_apply,chain l (fun r => ⟨a r, by simp [l]⟩) _ _ he ?_] at hj
  · exact hj
  · rintro (_|r) hr
    · rw [h0]; simp
    · by_cases e : some r = some i
      · simp [e,l]
      · have hnz : (⟨some r,e⟩ : {j : V n // j ≠ some i}) ≠ zz i := by simp [zz]
        rw [show l _ = _ from RingHom.comp_apply _ _ _,chartOther _ _ e,dropOther _ hnz]
        rw [pderiv_X_of_ne (by simpa [j'] using hr)]


end
end AstraQuarticPencil

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraQuarticModel
section
section
open CategoryTheory AlgebraicGeometry MvPolynomial
namespace AstraQuarticPencil
noncomputable section


variable {A T σ : Type} [CommRing A] [IsDomain A] [CommRing T]
set_option maxHeartbeats 850000 in
abbrev sp (A : Type) [CommRing A] := Spec (.of A)
set_option maxHeartbeats 850000 in
abbrev sm {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) :=
  Spec.map (CommRingCat.ofHom φ)
set_option maxHeartbeats 850000 in
def Nice (φ : MvPolynomial σ A →+* T) : Prop :=
  IsClosedImmersion (sm φ) ∧ AlgebraicGeometry.IsReduced (sp T) ∧
  Smooth (sm φ ≫ sm (C : A →+* MvPolynomial σ A))
set_option maxHeartbeats 850000 in
lemma nice_of_smooth [Algebra A T] [Algebra.Smooth A T] (φ : MvPolynomial σ A →+* T)
    (hs : Function.Surjective φ) (h : φ.comp C = algebraMap A T) : Nice φ := by
  have : gouGuard_AstraJacScheme_IsReduced (TensorProduct A (FractionRing A) T) :=
    Algebra.Smooth.isReduced_of_field (FractionRing A) _
  have : gouGuard_AstraJacScheme_IsReduced T := isReduced_of_injective
    (Algebra.TensorProduct.includeRight : T →ₐ[A] TensorProduct A (FractionRing A) T)
    (Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective A (FractionRing A)))
  refine ⟨IsClosedImmersion.spec_of_surjective _ hs,inferInstance,?_⟩
  unfold sm
  rw [← Spec.map_comp,← CommRingCat.ofHom_comp,h,HasRingHomProperty.Spec_iff (P:=@Smooth),
    CommRingCat.hom_ofHom]
  exact RingHom.smooth_algebraMap.mpr inferInstance
set_option maxHeartbeats 850000 in
lemma range_sm (φ : MvPolynomial σ A →+* T) (hs : Function.Surjective φ)
    (x : PrimeSpectrum (MvPolynomial σ A)) :
    x ∈ Set.range (sm φ) ↔ RingHom.ker φ ≤ x.asIdeal := by
  change x ∈ Set.range (PrimeSpectrum.comap φ) ↔ _
  rw [range_comap_of_surjective _ _ hs]
  rfl
set_option maxHeartbeats 850000 in
lemma range_eqn (f : MvPolynomial σ A) (x : PrimeSpectrum (MvPolynomial σ A)) :
    x ∈ Set.range (sm (Ideal.Quotient.mk (Eqn f))) ↔ f ∈ x.asIdeal := by
  rw [range_sm _ Ideal.Quotient.mk_surjective,Ideal.mk_ker,Eqn,Ideal.span_singleton_le_iff_mem]
set_option maxHeartbeats 850000 in
lemma range_drop [DecidableEq σ] (t : σ) (f : MvPolynomial σ A) (x : PrimeSpectrum (MvPolynomial σ A)) :
    x ∈ Set.range (sm (boundary t f)) ↔ X t ∈ x.asIdeal ∧ f ∈ x.asIdeal := by
  rw [range_sm _ (boundary_surj _ _),boundary_ker]
set_option maxHeartbeats 850000 in
lemma nice_drop [DecidableEq σ] (t : σ) (f : MvPolynomial σ A)
    [Algebra.Smooth A (Coord (drop A t f))] : Nice (boundary t f) := by
  apply nice_of_smooth _ (boundary_surj _ _)
  apply RingHom.ext;intro a
  rw [boundary,RingHom.comp_apply,RingHom.comp_apply,dropC]
  rfl
set_option maxHeartbeats 850000 in
lemma nice_eqn (f : MvPolynomial σ A) [Algebra.Smooth A (Coord f)] :
    Nice (Ideal.Quotient.mk (Eqn f)) :=
  nice_of_smooth _ Ideal.Quotient.mk_surjective rfl


end
end AstraQuarticPencil

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraQuarticLift
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace AstraQuarticPencil
noncomputable section

variable {P V T Y B : Scheme.{0}}

set_option maxHeartbeats 900000 in
lemma closedModel (U : P.Opens) :
    ∃ (Y : Scheme) (i : Y ⟶ P), IsClosedImmersion i ∧ IsReduced Y ∧
      Set.range i = (U : Set P)ᶜ := by
  obtain ⟨_,_,hi,hr,_,he,_⟩ :=
    Scheme.IdealSheafData.reduced_induced_closed_subscheme P U.compl
  exact ⟨_,_,hi,hr,he⟩

set_option maxHeartbeats 900000 in
lemma liftChart (i : Y ⟶ P) [IsClosedImmersion i] [IsReduced Y]
    (a : V ⟶ P) [IsOpenImmersion a] (h : T ⟶ V) [IsClosedImmersion h] [IsReduced T]
    (he : Set.range h = a ⁻¹' Set.range i) :
    ∃ j : T ⟶ Y, IsOpenImmersion j ∧ j ≫ i = h ≫ a ∧ Set.range j = i ⁻¹' Set.range a := by
  have : IsReduced (pullback i a) := isReduced_of_isOpenImmersion (pullback.fst i a)
  obtain ⟨e,he'⟩ := IsClosedImmersion.exists_iso_of_range_eq h (pullback.snd i a)
    (he.trans (Scheme.Pullback.range_snd i a).symm)
  refine ⟨e.hom ≫ pullback.fst i a, inferInstance, ?_, ?_⟩
  · rw [Category.assoc,pullback.condition,← Category.assoc,he']
  · rw [← Scheme.Pullback.range_fst]
    have eq := Scheme.Hom.opensRange_comp_of_isIso e.hom (pullback.fst i a)
    exact congrArg SetLike.coe eq

set_option maxHeartbeats 900000 in
lemma localZ (P : MorphismProperty Scheme.{0}) {Q} [HasRingHomProperty P Q] :
    IsZariskiLocalAtSource P := inferInstance

set_option maxHeartbeats 900000 in
lemma smoothClosed (i : Y ⟶ P) [IsClosedImmersion i] [IsReduced Y] (π : P ⟶ B)
    (h : ∀ y : Y, ∃ (V T : Scheme) (a : V ⟶ P) (g : T ⟶ V),
      IsOpenImmersion a ∧ IsClosedImmersion g ∧ IsReduced T ∧
      i y ∈ Set.range a ∧ Set.range g = a ⁻¹' Set.range i ∧ Smooth (g ≫ a ≫ π)) :
    Smooth (i ≫ π) := by
  have localSmooth (y : Y) : ∃ U : Y.Opens, y ∈ U ∧ Smooth (U.ι ≫ i ≫ π) := by
    obtain ⟨W,D,a,g,ha,hg,hr,hy,he,hs⟩ := h y
    obtain ⟨j,hj,hji,hjr⟩ := liftChart i a g he
    refine ⟨j.opensRange,show y ∈ Set.range j from hjr.symm ▸ hy,?_⟩
    let e := IsOpenImmersion.isoOfRangeEq j j.opensRange.ι
      (congrArg SetLike.coe (j.opensRange.opensRange_ι.symm))
    have hef : e.inv ≫ j = j.opensRange.ι := IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _
    rw [← hef,Category.assoc,← Category.assoc j i π,hji,Category.assoc]
    infer_instance
  choose U hu hs using localSmooth
  haveI := localZ (Q := @RingHom.Smooth.{0}) @Smooth.{0}
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P:=@Smooth.{0}) (f:=i ≫ π) U ?_ hs
  exact top_le_iff.mp (fun y _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨y,hu y⟩)

end
end AstraQuarticPencil

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraQuarticAffine
section
section
open MvPolynomial
namespace AstraQuarticPencil
noncomputable section
variable {A k : Type} [CommRing A] [Field k] {n : ℕ}
def omitZero (n : ℕ) : {i : V n // i ≠ none} ≃ Fin n where
  toFun i := match i with
    | ⟨some j,_⟩ => j
    | ⟨none,h⟩ => (h rfl).elim
  invFun j := ⟨some j,by simp⟩
  left_inv i := by rcases i with ⟨_|j,h⟩;exact (h rfl).elim;rfl
  right_inv _ := rfl
lemma rename_slice (a : Polynomial k →+* A) (g : R (Polynomial k) n) :
    renameEquiv A (omitZero n) (chartEval a none g) = map a (slice n 1 g) := by
  induction g using MvPolynomial.induction_on with
  | C r => simp
  | add r s hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | mul_X r i hr =>
    rw [map_mul,map_mul,hr,map_mul,map_mul]
    cases i with
    | none => simp
    | some j => rw [chartOther _ _ (by simp),renameEquiv_apply,rename_X,slice_some,map_X];rfl
def affineEquiv (a : Polynomial k →+* A) (g : R (Polynomial k) n) :
    Coord (chartEval a none g) ≃ₐ[A] Coord (map a (slice n 1 g)) :=
  Ideal.quotientEquivAlg _ _ (renameEquiv A (omitZero n)) (by
    rw [Eqn,Ideal.map_span,Set.image_singleton]
    exact congrArg (fun r => Eqn r) (rename_slice a g).symm)

end
end AstraQuarticPencil

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraQuarticPair
section
section
open CategoryTheory AlgebraicGeometry MvPolynomial
namespace AstraQuarticPencil
noncomputable section


noncomputable local instance (σg Rg : Type*) [CommSemiring Rg] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule σg Rg) :=
  MvPolynomial.gradedAlgebra
variable {A k : Type} [CommRing A] [Field k] {n : ℕ}
    (p : MvPolynomial (Fin n) k) (a : Polynomial k →+* A)
set_option maxHeartbeats 1700000 in
abbrev P (A : Type) [CommRing A] (n : ℕ) := Proj (homogeneousSubmodule (V n) A)
set_option maxHeartbeats 1700000 in
abbrev πP (A : Type) [CommRing A] (n : ℕ) : P A n ⟶ sp A :=
  Proj.projectiveSpaceOverAffineToSpec (V n) A
set_option maxHeartbeats 1700000 in
abbrev O : (P A n).Opens := Proj.basicOpen _ (map a (q p))
set_option maxHeartbeats 1700000 in
abbrev O₀ (A : Type) [CommRing A] (n : ℕ) : (P A n).Opens := Proj.basicOpen _ (X none)
set_option maxHeartbeats 1700000 in
abbrev eqn (i : V n) := chartEval a i (q p)
set_option maxHeartbeats 1700000 in
abbrev cut (i : V n) := sm (Ideal.Quotient.mk (Eqn (eqn p a i)))
set_option maxHeartbeats 1700000 in
abbrev rim (i : Fin n) := sm (boundary (zz i) (eqn p a (some i)))
set_option maxHeartbeats 1700000 in
lemma eqn_eq (i : V n) :
    dehomogenizeX A i (map a (q p)) = eqn p a i := by
  have e : (dehomogenizeX A i).toRingHom.comp (map a) = chartEval a i := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp [dehomogenizeX]
    · intro j
      by_cases h : j = i
      · simp [h]
      · rw [RingHom.comp_apply,map_X,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
          dehomogenizeX_X_of_ne A i h,chartOther _ _ h]
  exact DFunLike.congr_fun e (q p)

set_option maxHeartbeats 1700000 in
lemma preO (hp : p.totalDegree ≤ 3) (i : V n) :
    chart A i ⁻¹ᵁ O p a = PrimeSpectrum.basicOpen (eqn p a i) := by
  rw [O,pre _ _ _ ((quartic_hom p Polynomial.C Polynomial.X hp).map a) (by decide),eqn_eq]
set_option maxHeartbeats 1700000 in
lemma preO₀ (i : Fin n) :
    chart A (some i) ⁻¹ᵁ O₀ A n = PrimeSpectrum.basicOpen (X (zz i)) := by
  rw [O₀,pre _ _ _ (isHomogeneous_X _ _) (by decide),dehomogenizeX_X_of_ne _ _ (by simp)]
variable [IsDomain A]
set_option maxHeartbeats 1700000 in
lemma cut_range (hp : p.totalDegree ≤ 3) (i : V n) :
    Set.range (cut p a i) = chart A i ⁻¹' (O p a : Set (P A n))ᶜ := by
  ext x
  change _ ↔ x ∉ (chart A i ⁻¹ᵁ O p a)
  refine (range_eqn (eqn p a i) (show PrimeSpectrum (CP A i) from x)).trans ?_
  rw [preO p a hp]
  exact (not_not).symm
set_option maxHeartbeats 1700000 in
lemma rim_range (hp : p.totalDegree ≤ 3) (i : Fin n) :
    Set.range (rim p a i) =
      chart A (some i) ⁻¹' ((O p a : Set (P A n))ᶜ ∩ (O₀ A n : Set (P A n))ᶜ) := by
  ext x
  change _ ↔ x ∉ (chart A (some i) ⁻¹ᵁ O p a) ∧ x ∉ (chart A (some i) ⁻¹ᵁ O₀ A n)
  refine (range_drop (zz i) (eqn p a (some i)) (show PrimeSpectrum (CP A (some i)) from x)).trans ?_
  rw [preO p a hp,preO₀]
  exact and_comm.trans (and_congr not_not.symm not_not.symm)

variable {H : Polynomial k} (hp : p.totalDegree ≤ 3)
  (hH : Good p H) (hu : IsUnit (a H)) (hn : (2:k) ≠ 0) (ht : IsUnit (a Polynomial.X))

include hp hH hu in
set_option maxHeartbeats 1700000 in
theorem smoothY {Y : Scheme} (i : Y ⟶ P A n) [IsClosedImmersion i] [AlgebraicGeometry.IsReduced Y]
    (hr : Set.range i = (O p a : Set (P A n))ᶜ) : Smooth (i ≫ πP A n) := by
  apply smoothClosed
  intro y
  obtain ⟨l,hl⟩ := cover A (i y)
  have : Algebra.Smooth A (Coord (eqn p a l)) := chartSmooth p a hH hu l
  obtain ⟨hc,hred,hsm⟩ := nice_eqn (eqn p a l)
  refine ⟨_,_,chart A l,cut p a l,inferInstance,hc,hred,hl,?_,?_⟩
  · rw [hr,cut_range p a hp]
  · rw [πP,AstraQuarticPencil.over];exact hsm

include hp hn ht in
set_option maxHeartbeats 1700000 in
theorem smoothZ {Z : Scheme} (i : Z ⟶ P A n) [IsClosedImmersion i] [AlgebraicGeometry.IsReduced Z]
    (hr : Set.range i = (O p a : Set (P A n))ᶜ ∩ (O₀ A n : Set (P A n))ᶜ) :
    Smooth (i ≫ πP A n) := by
  apply smoothClosed
  intro z
  obtain ⟨_|l,hl⟩ := cover A (i z)
  · have hz : i z ∈ Set.range i := ⟨z,rfl⟩
    rw [hr] at hz
    apply (hz.2 ?_).elim
    change i z ∈ Proj.basicOpen (homogeneousSubmodule (V n) A) (X none)
    rw [← chartRange]
    exact hl
  have : Algebra.Smooth A (Coord (drop A (zz l) (eqn p a (some l)))) :=
    boundarySmooth p a l hn ht
  obtain ⟨hc,hred,hsm⟩ := nice_drop (zz l) (eqn p a (some l))
  refine ⟨_,_,chart A (some l),rim p a l,inferInstance,hc,hred,hl,?_,?_⟩
  · rw [hr,rim_range p a hp]
  · rw [πP,AstraQuarticPencil.over];exact hsm

include hp hH hu hn ht in
set_option maxHeartbeats 1700000 in
theorem pairLocal : AstraPencil.CompactPair (sm (algebraMap A (Coord (eqn p a none)))) := by
  obtain ⟨Y,i,hi,hyr,hr⟩ := closedModel (O p a)
  have : Algebra.Smooth A (Coord (eqn p a none)) := chartSmooth p a hH hu none
  obtain ⟨hc,hred,hsm⟩ := nice_eqn (eqn p a none)
  obtain ⟨j,hj,hji,hjr⟩ := liftChart i (chart A (none:V n)) (cut p a none)
     (by rw [hr,cut_range p a hp])
  obtain ⟨Z,b,hb,hzr,hbr⟩ := closedModel j.opensRange
  have he : Set.range (b ≫ i) = (O p a : Set (P A n))ᶜ ∩ (O₀ A n : Set (P A n))ᶜ := by
    have hro : Set.range j = i ⁻¹' (O₀ A n : Set (P A n)) :=
       hjr.trans (congrArg (fun W : (P A n).Opens => i ⁻¹' (W : Set (P A n))) (chartRange A (none:V n)))
    change Set.range (i ∘ b) = _
    change Set.range b = (Set.range j)ᶜ at hbr
    rw [Set.range_comp,hbr,hro,← Set.preimage_compl,Set.image_preimage_eq_range_inter,hr]
  have : IsProper (πP A n) := inferInstanceAs (IsProper (Proj.projectiveSpaceOverAffineToSpec (V n) A))
  refine ⟨Y,Z,i ≫ πP A n,j,b,hj,hb,hbr,?_,inferInstance,
    smoothY p a hp hH hu i hr,?_⟩
  · rw [← Category.assoc,hji,Category.assoc,πP,AstraQuarticPencil.over]
    unfold cut sm
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp] <;> rfl
  · rw [← Category.assoc]
    exact smoothZ p a hp hn ht (b ≫ i) he

include hp hH hu hn ht in
set_option maxHeartbeats 1700000 in
theorem affinePair : AstraPencil.CompactPair (sm (algebraMap A (Coord (map a (slice n 1 (q p)))))) := by
  let e := affineEquiv a (q p)
  have : IsIso (sm e.toRingHom) :=
     (Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op).isIso_hom
  have h := pairIso (u:=sm e.toRingHom) (pairLocal p a hp hH hu hn ht)
  have he : e.toRingHom.comp (algebraMap A (Coord (eqn p a none))) =
      algebraMap A (Coord (map a (slice n 1 (q p)))) := RingHom.ext fun x => e.commutes x
  unfold sm at h
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,he] at h
  exact h

end
end AstraQuarticPencil

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraHyperCorrect
section
section
open MvPolynomial
namespace AstraHyper
noncomputable section

variable {K T σ : Type} [Field K] [CommRing T] [Algebra K T] [Fintype σ]
  (f g : MvPolynomial σ K) (i j : σ)
set_option maxHeartbeats 900000 in
def Δ := (pderiv i f) * (pderiv j g) - (pderiv j f) * (pderiv i g)
set_option maxHeartbeats 900000 in
theorem correct (I : Ideal T) (sq : I^2 = ⊥) (l : MvPolynomial σ K →ₐ[K] T)
    (t : T) (he : l f - t ∈ I) (hd : IsUnit (l (Δ f g i j))) :
    ∃ z : MvPolynomial σ K →ₐ[K] T, z f = t ∧ z g = l g ∧
      (Ideal.Quotient.mkₐ K I).comp z = (Ideal.Quotient.mkₐ K I).comp l := by
  classical
  obtain ⟨r,hr⟩ := isUnit_iff_exists_inv.mp hd
  let w : σ → T := fun s => (if i = s then r * l (pderiv j g) else 0) -
    (if j = s then r * l (pderiv i g) else 0)
  have dot (a : MvPolynomial σ K) : (∑ s, w s * l (pderiv s a)) = l (Δ a g i j) * r := by
    simp only [w,sub_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,Finset.sum_ite_eq,
      Finset.mem_univ,if_true,Δ,map_sub,map_mul]
    ring
  have hsq : (l f-t) * (l f-t) = 0 := by
    have h := Ideal.mul_mem_mul he he
    rw [←pow_two,sq] at h; exact h
  let z := aeval (R:=K) (fun s => l (X s) - (l f-t) * w s)
  refine ⟨z,?_,?_,?_⟩
  · rw [show z f = _ from AstraQuarticPencil.linearization l (l f-t) hsq w f,dot,hr]
    ring
  · rw [show z g = _ from AstraQuarticPencil.linearization l (l f-t) hsq w g,dot]
    simp [Δ,mul_comm]
  · apply MvPolynomial.algHom_ext
    intro s
    have h : (Ideal.Quotient.mkₐ K I) (l f-t) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr he
    simp only [AlgHom.comp_apply,z,aeval_X,map_sub (Ideal.Quotient.mkₐ K I) _ (_ * _),map_mul,h,zero_mul]
    exact gouGuard_AstraJacScheme_sub_zero ((Ideal.Quotient.mkₐ K I) (l (X s)))
set_option maxHeartbeats 900000 in
theorem correctBoth (I : Ideal T) (sq : I^2 = ⊥) (l : MvPolynomial σ K →ₐ[K] T)
    (t : T) (he : l f ∈ I) (hg : l g - t ∈ I) (hd : IsUnit (l (Δ f g i j))) :
    ∃ z : MvPolynomial σ K →ₐ[K] T, z f = 0 ∧ z g = t ∧
      (Ideal.Quotient.mkₐ K I).comp z = (Ideal.Quotient.mkₐ K I).comp l := by
  obtain ⟨u,hu,hv,hw⟩ := correct f g i j I sq l 0 (by simpa) hd
  have hu' : IsUnit (u (Δ g f j i)) := by
    rw [show Δ g f j i = Δ f g i j by unfold Δ;ring]
    rw [← IsNilpotent.isUnit_quotient_mk_iff (I:=I) ⟨2,sq⟩]
    change IsUnit (((Ideal.Quotient.mkₐ K I).comp u) _)
    rw [hw]
    exact hd.map (Ideal.Quotient.mkₐ K I)
  obtain ⟨z,hz,hz',hzz⟩ := correct g f j i I sq u t (by rw [hv];exact hg) hu'
  exact ⟨z,hz'.trans hu,hz,hzz.trans hw⟩

end
end AstraHyper

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraHyperFormal
section
section
open MvPolynomial AstraQuarticPencil
namespace AstraHyper
noncomputable section


variable {K T σ : Type} [Field K] [CommRing T] [Fintype σ]
  (f g : MvPolynomial σ K) (i j : σ)
set_option maxHeartbeats 1450000 in
abbrev Q := Ideal.Quotient.mk (Eqn f)
set_option maxHeartbeats 1450000 in
abbrev mD := Q f (Δ f g i j)
set_option maxHeartbeats 1450000 in
abbrev L := Localization.Away (mD f g i j)
set_option maxHeartbeats 1450000 in
abbrev ρ := algebraMap (Coord f) (L f g i j)
set_option maxHeartbeats 1450000 in
abbrev B (K : Type) [Field K] := MvPolynomial (Fin 1) K
set_option maxHeartbeats 1450000 in
abbrev pr := eval₂Hom ((Q f).comp C) (fun _ : Fin 1 => Q f g)
set_option maxHeartbeats 1450000 in
abbrev prL := (ρ f g i j).comp (pr f g)
omit [Fintype σ] in
set_option maxHeartbeats 1450000 in
lemma prC (a : K) : pr f g (C a) = Q f (C a) := eval₂Hom_C _ _ _
omit [Fintype σ] in
set_option maxHeartbeats 1450000 in
lemma prX (s : Fin 1) : pr f g (X s) = Q f g := eval₂Hom_X' _ _ _
omit [Fintype σ] in
set_option maxHeartbeats 1450000 in
lemma eqnZero : Q f f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

set_option maxHeartbeats 1450000 in
lemma liftSub (I : Ideal T) (sq : I^2 = ⊥) (a : B K →+* T) (z : L f g i j →+* T ⧸ I)
    (he : ∀ x, z (prL f g i j x) = Ideal.Quotient.mk I (a x)) :
    ∃ u : Coord f →+* T, u.comp (pr f g) = a ∧ (Ideal.Quotient.mk I).comp u = z.comp (ρ f g i j) := by
  let := (a.comp C).toAlgebra
  let D := ρ f g i j
  let w : MvPolynomial σ K →ₐ[K] T ⧸ I :=
    { z.comp (D.comp (Q f)) with
      commutes' := fun x => by
        have h := he (C x)
        rw [prL,RingHom.comp_apply,prC] at h
        exact h }
  obtain ⟨l,hl⟩ := Algebra.FormallySmooth.comp_surjective K (MvPolynomial σ K) I sq w
  have hl' (F : MvPolynomial σ K) : Ideal.Quotient.mk I (l F) = z (D (Q f F)) :=
    DFunLike.congr_fun hl F
  have hf : l f ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [hl',eqnZero,map_zero,map_zero])
  have hg : l g - a (X 0) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by
    rw [map_sub,hl',sub_eq_zero]
    have h := he (X 0)
    rw [prL,RingHom.comp_apply,prX] at h
    exact h)
  have hd : IsUnit (l (Δ f g i j)) := by
    rw [← IsNilpotent.isUnit_quotient_mk_iff (I:=I) ⟨2,sq⟩,hl']
    exact (IsLocalization.Away.algebraMap_isUnit (S:=L f g i j) (mD f g i j)).map z
  obtain ⟨b,hb,hg',h⟩ := correctBoth f g i j I sq l (a (X 0)) hf hg hd
  let u := Ideal.Quotient.lift (Eqn f) b.toRingHom
    (by intro r hr;obtain ⟨t,rfl⟩ := Ideal.mem_span_singleton.mp hr
        change b (f*t) = 0; rw [map_mul,hb,zero_mul])
  refine ⟨u,?_,?_⟩
  · apply MvPolynomial.ringHom_ext
    · intro c;rw [RingHom.comp_apply,prC];exact b.commutes c
    · intro s;rw [RingHom.comp_apply,prX,Subsingleton.elim s 0]; exact hg'
  · apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext; intro r
    exact (DFunLike.congr_fun h r).trans (hl' r)
set_option maxHeartbeats 1450000 in
theorem formal : (prL f g i j).FormallySmooth := by
  let := (prL f g i j).toAlgebra
  apply Algebra.FormallySmooth.of_comp_surjective
  intro T _ _ I sq z
  let a := algebraMap (B K) T
  obtain ⟨u,hu,hz⟩ := liftSub f g i j I sq a z.toRingHom z.commutes
  have h : IsUnit (u (mD f g i j)) := by
    rw [← IsNilpotent.isUnit_quotient_mk_iff (I:=I) ⟨2,sq⟩]
    change IsUnit (((Ideal.Quotient.mk I).comp u) _)
    rw [hz]
    exact (IsLocalization.Away.algebraMap_isUnit (S:=L f g i j) (mD f g i j)).map z
  let b : L f g i j →+* T := IsLocalization.Away.lift (mD f g i j) h
  have hρ : b.comp (ρ f g i j) = u := IsLocalization.Away.lift_comp _ _
  let v : L f g i j →ₐ[B K] T :=
    { b with
      commutes' := fun x => by
        change b (ρ f g i j (pr f g x)) = a x
        exact (DFunLike.congr_fun hρ _).trans (DFunLike.congr_fun hu x) }
  refine ⟨v,AlgHom.toRingHom_injective ?_⟩
  apply IsLocalization.ringHom_ext (Submonoid.powers (mD f g i j))
  change ((Ideal.Quotient.mk I).comp b).comp (ρ f g i j) = _
  rw [RingHom.comp_assoc,hρ,hz];rfl
set_option maxHeartbeats 1450000 in
theorem fp : (pr f g).FinitePresentation := by
  rw [← RingHom.FinitePresentation.of_finiteType]
  apply RingHom.FiniteType.of_comp_finiteType (f:=(C : K →+* B K))
  rw [show (pr f g).comp (C : K →+* B K) = (Q f).comp C from RingHom.ext (prC f g)]
  exact RingHom.FiniteType.comp_surjective
    (RingHom.finiteType_algebraMap.mpr
      (inferInstance : Algebra.FiniteType K (MvPolynomial σ K))) Ideal.Quotient.mk_surjective
set_option maxHeartbeats 1450000 in
theorem smoothL : (prL f g i j).Smooth := by
  refine RingHom.smooth_def.mpr ⟨formal f g i j, RingHom.FinitePresentation.comp ?_ (fp f g)⟩
  rw [ρ,RingHom.finitePresentation_algebraMap]
  exact IsLocalization.Away.finitePresentation (mD f g i j)

end
end AstraHyper

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraHyperTransfer
section
section
open Algebra MvPolynomial
namespace AstraHyper
noncomputable section

variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] [Finite ι]
set_option maxHeartbeats 900000 in
lemma transfer' {S : Type} [CommRing S] [IsDomain S] [Algebra k S] (x u : ι → S)
    (hu : AlgebraicIndependent k u) (h : ∀ a : S, a ∈ adjoin k (Set.range x)) :
    AlgebraicIndependent k x := by
  have : Algebra.IsAlgebraic (adjoin k (Set.range x)) S :=
    ⟨fun a => isAlgebraic_algebraMap (⟨a,h a⟩ : adjoin k (Set.range x))⟩
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k x hu.cardinalMk_le_trdeg).1
set_option maxHeartbeats 900000 in
lemma transfer (x u : ι → Ω) (hu : AlgebraicIndependent k u)
    (h : ∀ i, u i ∈ adjoin k (Set.range x)) : AlgebraicIndependent k x := by
  let B := adjoin k (Set.range x)
  let y : ι → B := fun i => ⟨x i, subset_adjoin (Set.mem_range_self _)⟩
  let v : ι → B := fun i => ⟨u i, h i⟩
  have hv : AlgebraicIndependent k v := AlgebraicIndependent.of_comp B.val hu
  have hy : AlgebraicIndependent k y := by
    apply transfer' y v hv
    intro b
    have he : (adjoin k (Set.range y)).map B.val = B := by
      rw [← adjoin_image,← Set.range_comp];rfl
    have hb : B.val b ∈ (adjoin k (Set.range y)).map B.val := by rw [he]; exact b.2
    obtain ⟨c,hc,hcb⟩ := hb
    have eq : c = b := Subtype.ext hcb
    subst c
    exact hc
  exact hy.map' (f:=B.val) (show Function.Injective B.val from Subtype.val_injective)

end
end AstraHyper

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraHyperGood
section
section
open MvPolynomial Algebra
namespace AstraHyper
noncomputable section

variable {k K Ω : Type} [Field k] [Field K] [Field Ω] [Algebra k K] [Algebra K Ω]
  {m : ℕ} (p : MvPolynomial (Fin (m+1)) k) (u : Option (Fin (m+1)) → K)

set_option maxHeartbeats 1000000 in
lemma noBad (hs : Jac p) (y : Fin (m+1) → Ω) [Algebra k Ω]
    (v : Option (Fin (m+1)) → Ω) (hv : AlgebraicIndependent k v)
    (hy : aeval y p = 0) (he : v none + ∑ i, v (some i) * y i = 0)
    (c : Ω) (hc : ∀ i, v (some i) = c * aeval y (pderiv i p)) : False := by
  let z : Option (Fin (m+1)) → Ω := fun i => i.elim c y
  let A := adjoin k (Set.range z)
  have hx (i : Fin (m+1)) : y i ∈ A := subset_adjoin ⟨some i,rfl⟩
  have ha (i : Fin (m+1)) : v (some i) ∈ A := by
    rw [hc]
    refine A.mul_mem (subset_adjoin ⟨none,rfl⟩) ?_
    have le : adjoin k (Set.range y) ≤ A := adjoin_le (by rintro _ ⟨j,rfl⟩;exact hx j)
    apply le
    rw [← aeval_range]
    exact ⟨_,rfl⟩
  have hz := transfer z v hv <| by
    rintro (_|i)
    · rw [eq_neg_of_add_eq_zero_left he]
      exact A.neg_mem (A.sum_mem fun i _ => A.mul_mem (ha i) (hx i))
    · exact ha i
  have hyy : AlgebraicIndependent k y := hz.comp some (Option.some_injective _)
  have hp : p = 0 := (algebraicIndependent_iff_injective_aeval.mp hyy) (by rw [hy,map_zero])
  obtain ⟨i,hi⟩ := hs y hy
  simp [hp] at hi

set_option maxHeartbeats 1000000 in
theorem jac (hs : Jac p) (hu : AlgebraicIndependent k u) : Jac (q p u) := by
  intro Ω _ _ x hx
  let a := algebraMap K Ω
  let := (a.comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let v := a ∘ u
  have hv : AlgebraicIndependent k v :=
    hu.map' (f:=IsScalarTower.toAlgHom k K Ω) (algebraMap K Ω).injective
  let y := extPoint u x
  have hy : aeval y p = 0 := (beta_eval p u x).symm.trans hx
  have he : v none + ∑ i, v (some i) * y i = 0 := by
    have h := congrArg (aeval (R:=K) x) (ℓvanish u (hu.ne_zero _))
    simp only [ℓ,map_add,map_sum,map_mul,σC,σX,aeval_C,map_zero] at h
    exact h
  by_contra! h
  let D := fun i => aeval y (pderiv i p)
  have hd (j : Fin m) : D j.succ = D 0 * v (some j.succ) * (v (some 0))⁻¹ := by
    have hj := h j
    change aeval x (pderiv j (β u p)) = 0 at hj
    rw [chain,map_sub,sub_eq_zero,map_mul,map_mul,aeval_C,aeval_C,beta_eval,beta_eval,
      map_inv₀] at hj
    exact hj
  have h0 : D 0 ≠ 0 := by
    intro h0
    obtain ⟨i,hi⟩ := hs y hy
    apply hi
    change D i = _
    cases i using Fin.cases with
    | zero => exact h0
    | succ j => rw [hd,h0,zero_mul,zero_mul]
  have h1 := hv.ne_zero (some 0)
  refine noBad p hs y v hv hy he (v (some 0) / D 0) ?_
  intro i
  change _ = _ * D i
  cases i using Fin.cases with
  | zero => rw [div_mul_cancel₀ _ h0]
  | succ j => rw [hd];field_simp

end
end AstraHyper

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraHyperMinor
section
section
open MvPolynomial AstraQuarticPencil
namespace AstraHyper
noncomputable section

variable {k K : Type} [Field k] [Field K] [Algebra k K] {m : ℕ}
  (p : MvPolynomial (Fin (m+1)) k) (u : Option (Fin (m+1)) → K)
set_option maxHeartbeats 900000 in
lemma dℓ (j : Fin (m+1)) : pderiv j (ℓ u) = C (u (some j)) := by
  rw [ℓ,map_add,map_sum,pderiv_C,zero_add,Finset.sum_eq_single j]
  · simp
  · intro i _ h; rw [pderiv_mul,pderiv_X_of_ne h,pderiv_C];simp
  · simp
set_option maxHeartbeats 900000 in
lemma dchain (f : MvPolynomial (Fin (m+1)) K) (hu : u0 u ≠ 0) (j : Fin m) :
    pderiv j (σ u f) = σ u (Δ f (ℓ u) j.succ 0) * C ((u0 u)⁻¹) := by
  have e := chain f u j
  simp only [β,RingHom.comp_apply,show algebraMap K K = RingHom.id K by rfl,MvPolynomial.map_id] at e
  rw [e,Δ,map_sub,map_mul,map_mul,dℓ,dℓ,σC,σC,sub_mul,mul_assoc _ (C (u (some 0))),←map_mul,
    mul_inv_cancel₀ hu,map_one,mul_one]

set_option maxHeartbeats 900000 in
lemma avoid (r : MvPolynomial (Fin m) K) (h : Jac r)
    (P : Ideal (Coord r)) [P.IsPrime] :
    ∃ j, Ideal.Quotient.mk (Eqn r) (pderiv j r) ∉ P := by
  obtain ⟨M,hM,hle⟩ := Ideal.exists_le_maximal P (Ideal.IsPrime.ne_top ‹_›)
  let Ω := Coord r ⧸ M
  let : Field Ω := Ideal.Quotient.field M
  let H : MvPolynomial (Fin m) K →+* Ω := (Ideal.Quotient.mk M).comp (Ideal.Quotient.mk (Eqn r))
  let := (H.comp C).toAlgebra
  let y := fun i => H (X i)
  have e : (aeval (R:=K) y).toRingHom = H := by
    apply MvPolynomial.ringHom_ext
    · intro c; exact aeval_C _ _
    · intro i; exact aeval_X _ _
  have ev (f : MvPolynomial (Fin m) K) : aeval y f = H f := DFunLike.congr_fun e _
  have hz : aeval y r = 0 := by
    rw [ev]; unfold H; rw [RingHom.comp_apply,
      show Ideal.Quotient.mk (Eqn r) r = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl),map_zero]
  obtain ⟨j,hj⟩ := h y hz
  refine ⟨j,fun h' => hj ?_⟩
  rw [ev]; unfold H; rw [RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem.mpr (hle h')]


end
end AstraHyper

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraJacDim
section
section
open MvPolynomial Algebra Algebra.PreSubmersivePresentation
open AstraQuarticPencil
namespace AstraHyper
noncomputable section

variable {k : Type} [Field k] {n : ℕ} (p : MvPolynomial (Fin (n+1)) k)
set_option maxHeartbeats 1100000 in
def pres (i : Fin (n+1)) : PreSubmersivePresentation k (Coord p) (Fin (n+1)) Unit := by
  let m := Ideal.Quotient.mkₐ k (Eqn p)
  have e : aeval (fun j => m (X j)) = m := by ext; simp
  exact { __ := Generators.ofSurjective (fun j => m (X j)) (e.symm ▸ (show Function.Surjective m from Ideal.Quotient.mk_surjective))
          relation := fun _ => p
          span_range_relation_eq_ker := by
            rw [Set.range_const]
            change Eqn p = RingHom.ker (aeval (fun j => m (X j)))
            rw [e]; ext x
            exact Ideal.Quotient.eq_zero_iff_mem.symm
          map := fun _ => i
          map_inj := Function.injective_of_subsingleton _ }
set_option maxHeartbeats 1100000 in
lemma jacPres (i : Fin (n+1)) :
    (pres p i).jacobian = Ideal.Quotient.mk (Eqn p) (pderiv i p) := by
  rw [jacobian_eq_jacobiMatrix_det,Matrix.det_unique]
  let m := Ideal.Quotient.mkₐ k (Eqn p)
  have e : aeval (fun j => m (X j)) = m := by ext; simp
  rw [jacobiMatrix_apply, Generators.algebraMap_apply]
  exact DFunLike.congr_fun e (pderiv i p)
set_option maxHeartbeats 1100000 in
lemma stdPres (i : Fin (n+1)) :
    IsStandardSmoothOfRelativeDimension n k (Localization.Away ((pres p i).jacobian)) := by
  let x := (pres p i).jacobian
  let T := Localization.Away x
  let P := PreSubmersivePresentation.localizationAway T x
  let Q : SubmersivePresentation k T (Unit ⊕ Fin (n+1)) (Unit ⊕ Unit) := {
    __ := P.comp (pres p i)
    jacobian_isUnit := by
      rw [comp_jacobian_eq_jacobian_smul_jacobian, Algebra.smul_def, IsUnit.mul_iff]
      exact ⟨IsLocalization.Away.algebraMap_isUnit x,
        by rw [show P.jacobian = _ from localizationAway_jacobian x]; exact IsLocalization.Away.algebraMap_isUnit x⟩ }
  apply Q.isStandardSmoothOfRelativeDimension
  change (P.comp (pres p i)).dimension = n
  rw [dimension_comp_eq_dimension_add_dimension]
  simp [Presentation.dimension]
set_option maxHeartbeats 1100000 in
lemma locally (h : Jac p) :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n) (algebraMap k (Coord p)) := by
  refine ⟨Set.range (fun i => (pres p i).jacobian),?_,?_⟩
  · by_contra h0
    obtain ⟨M,hM,hmem⟩ := Ideal.exists_le_maximal _ h0
    let : Field (Coord p ⧸ M) := Ideal.Quotient.field M
    let m := (Ideal.Quotient.mkₐ k M).comp (Ideal.Quotient.mkₐ k (Eqn p))
    have e : aeval (fun j => m (X j)) = m := by ext; simp
    have he : aeval (fun j => m (X j)) p = 0 := by
      rw [e, AlgHom.comp_apply, show (Ideal.Quotient.mkₐ k (Eqn p)) p = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl),map_zero]
    obtain ⟨i,hi⟩ := h _ he
    rw [e] at hi
    apply hi
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hmem (Ideal.subset_span ⟨i,jacPres p i⟩))
  · rintro _ ⟨i,rfl⟩
    rw [← IsScalarTower.algebraMap_eq, RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
    exact stdPres p i

end
end AstraHyper

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraJacRank
section
section
open MvPolynomial Algebra
open AstraQuarticPencil
namespace AstraHyper
noncomputable section

variable {k : Type} [Field k] {n : ℕ}
set_option maxHeartbeats 1100000 in
theorem notZeroSm (h : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n)
    (algebraMap k (MvPolynomial (Fin (n+1)) k))) : False := by
  let R := MvPolynomial (Fin (n+1)) k
  obtain ⟨s,hs,h⟩ := h
  have hx : ∃ x ∈ s, x ≠ 0 := by
    by_contra! hg
    have e : Ideal.span s ≤ ⊥ := Ideal.span_le.mpr fun x h => Ideal.mem_bot.mpr (hg x h)
    rw [hs] at e
    exact top_ne_bot (le_bot_iff.mp e)
  obtain ⟨x,hx,hne⟩ := hx
  let T := Localization.Away x
  have : IsDomain T := Localization.Away.isDomain hne
  have h1 := h x hx
  rw [← IsScalarTower.algebraMap_eq, RingHom.isStandardSmoothOfRelativeDimension_algebraMap] at h1
  have h0 : IsStandardSmoothOfRelativeDimension 0 R T :=
    IsStandardSmoothOfRelativeDimension.localization_away x
  have h2 : IsStandardSmoothOfRelativeDimension (0+(n+1)) k T :=
    IsStandardSmoothOfRelativeDimension.trans (n:=n+1) (m:=0) (R:=k) (S:=R) (T:=T)
  have e := (IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R:=k) (S:=T) n).symm.trans
    (IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R:=k) (S:=T) (0+(n+1)))
  have he : n = 0+(n+1) := Nat.cast_injective (R:=Cardinal.{0}) e
  omega
set_option maxHeartbeats 1100000 in
theorem smNonzero (p : MvPolynomial (Fin (n+1)) k)
    (h : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n)
    (algebraMap k (Coord p))) : p ≠ 0 := by
  intro he
  let m := Ideal.Quotient.mk (Eqn p)
  let e := RingEquiv.ofBijective m ((Ideal.Quotient.mk_bijective_iff_eq_bot _).mpr (by simp [Eqn,he]))
  have hr : RingHom.RespectsIso (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n)) :=
    RingHom.locally_respectsIso RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  have hr' := hr.1 _ e.symm h
  have equ : e.symm.toRingHom.comp (algebraMap k (Coord p)) = algebraMap k (MvPolynomial (Fin (n+1)) k) := by
    apply RingHom.ext
    intro x
    exact e.symm_apply_apply ((algebraMap k (MvPolynomial (Fin (n+1)) k)) x)
  rw [equ] at hr'
  exact notZeroSm hr'

end
end AstraHyper

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraJacReverse
section
section
open MvPolynomial Algebra
open AstraQuarticPencil
namespace AstraHyper
noncomputable section


variable {k : Type} [Field k] {n : ℕ} (p : MvPolynomial (Fin (n+1)) k)
set_option maxHeartbeats 1100000 in
theorem ofSmooth (hp : p ≠ 0) (hs : Algebra.Smooth k (Coord p)) : Jac p := by
  let m := Ideal.Quotient.mkₐ k (Eqn p)
  have hker : RingHom.ker m.toRingHom = Eqn p := by
    ext r; exact Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨f,hf⟩ := (FormallySmooth.iff_split_surjection m Ideal.Quotient.mk_surjective).mp hs.formallySmooth
  let l := Ideal.Quotient.mkₐ k (RingHom.ker m.toRingHom ^ 2)
  have hm (r) : m.kerSquareLift (l r) = m r := AlgHom.kerSquareLift_mk _ _
  have hval (i : Fin (n+1)) : ∃ y, l (X i) - f (m (X i)) = l p * l y := by
    obtain ⟨r,hr⟩ := Ideal.Quotient.mk_surjective (f (m (X i)))
    change l r = _ at hr
    have hr' : X i - r ∈ Eqn p := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change m (X i - r) = 0
      rw [map_sub, ← hm r,hr,← AlgHom.comp_apply,hf,AlgHom.id_apply,sub_self]
    obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp hr'
    exact ⟨y,by rw [←hr,← map_sub,hy,map_mul]⟩
  choose w hw using hval
  have he : aeval (fun i => l (X i) - l p * l (w i)) = f.comp m := by
    ext i; rw [aeval_X,AlgHom.comp_apply,← hw,sub_sub_cancel]
  have hz : l p * l p = 0 := by
    rw [←map_mul]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [hker, pow_two]
    exact Ideal.mul_mem_mul (Ideal.subset_span rfl) (Ideal.subset_span rfl)
  have hu := linearization l (l p) hz (fun i => l (w i)) p
  rw [he,AlgHom.comp_apply,show m p = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl),map_zero] at hu
  have h : p*(1 - ∑ i, w i * pderiv i p) ∈ RingHom.ker m.toRingHom^2 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change l _ = 0
    rw [map_mul,map_sub,map_one,map_sum,mul_sub,mul_one]
    simp only [map_mul]
    exact hu.symm
  rw [hker,Eqn,Ideal.span_singleton_pow] at h
  obtain ⟨z,hz'⟩ := Ideal.mem_span_singleton.mp h
  rw [pow_two, mul_assoc] at hz'
  have eu := mul_left_cancel₀ hp hz'
  intro Ω _ _ x hx
  by_contra! hh
  have eg := congrArg (aeval x) eu
  simp [hx,hh] at eg

end
end AstraHyper

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraJacScheme
section
section
open MvPolynomial AlgebraicGeometry
open AstraElim AstraHermite AstraQuarticPencil
namespace AstraHyper


variable {k : Type} [Field k] {n : ℕ} (p : MvPolynomial (Fin (n+1)) k)
set_option maxHeartbeats 1100000 in
lemma hyp_eq : hyp p = AstraElim.sm (algebraMap k (Coord p)) := by
  exact (AstraElim.sm_comp MvPolynomial.C (Ideal.Quotient.mk (Eqn p))).symm
set_option maxHeartbeats 1100000 in
theorem smooth_iff : SmoothOfRelativeDimension n (hyp p) ↔ Jac p := by
  rw [hyp_eq]
  unfold AstraElim.sm
  constructor
  · intro h
    have h' := SmoothOfRelativeDimension.smooth n (Spec.map (CommRingCat.ofHom (algebraMap k (Coord p))))
    rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension.{0} n), CommRingCat.hom_ofHom] at h
    rw [HasRingHomProperty.Spec_iff (P := @Smooth.{0}), CommRingCat.hom_ofHom] at h'
    have hsm : Algebra.Smooth k (Coord p) := RingHom.smooth_algebraMap.mp h'
    intro Ω hΩ hA x hx
    exact AstraHyper.ofSmooth p (AstraHyper.smNonzero p h) hsm x hx
  · intro h
    rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension.{0} n), CommRingCat.hom_ofHom]
    exact locally p h

end AstraHyper

end
end
