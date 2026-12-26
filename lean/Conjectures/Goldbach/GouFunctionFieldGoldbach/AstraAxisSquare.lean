import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTracePower
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraClosedSES
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFiberObj
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.SingleHomology
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTraceRationalRetract
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Monomial
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.MvPolynomial.Funext

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraGmGeom
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial AstraK2 AstraGWX AstraHermite
namespace AstraOdd
noncomputable section
variable (k : Type) [Field k]
abbrev oneEq := (MvPolynomial.uniqueAlgEquiv k (Fin 1)).toRingEquiv
abbrev base1 := sm (oneEq k).toRingHom
abbrev z0 := sm (evalRingHom (0:k))
abbrev jG := sm (algebraMap k[X] (Gm k))
abbrev b0 := z0 k ≫ base1 k
instance : IsIso (base1 k) := by
  refine ⟨sm (oneEq k).symm.toRingHom,?_,?_⟩
  · have e : (oneEq k).toRingHom.comp (oneEq k).symm.toRingHom = RingHom.id _ :=
      RingHom.ext fun x => (oneEq k).apply_symm_apply x
    rw [base1,← sm_comp,e]; exact Spec.map_id _
  · have e : (oneEq k).symm.toRingHom.comp (oneEq k).toRingHom = RingHom.id _ :=
      RingHom.ext fun x => (oneEq k).symm_apply_apply x
    rw [base1,← sm_comp,e]; exact Spec.map_id _
instance : IsOpenImmersion (jG k) := Scheme.isOpenImmersion_SpecMap_localizationAway (R:=.of k[X]) X
lemma sur : Function.Surjective (evalRingHom (0:k)) := fun z => ⟨C z,by simp⟩
instance : IsClosedImmersion (z0 k) := by
  apply IsClosedImmersion.spec_of_surjective
  exact sur k
lemma base1_over : base1 k ≫ aC k (Fin 1) = sm (C : k →+* k[X]) := by
  change base1 k ≫ sm (MvPolynomial.C : k →+* MvPolynomial (Fin 1) k) = _
  rw [base1,← sm_comp]
  congr 1
  apply RingHom.ext
  intro z
  exact (MvPolynomial.uniqueAlgEquiv k (Fin 1)).commutes z
lemma b0_over : b0 k ≫ aC k (Fin 1) = 𝟙 _ := by
  rw [b0,Category.assoc,base1_over,z0,← sm_comp]
  have e : (evalRingHom (0:k)).comp C = RingHom.id k := by ext; simp
  rw [e]; exact Spec.map_id _
lemma openGm : Set.range (jG k).base = (Set.range (z0 k).base)ᶜ := by
  change Set.range (PrimeSpectrum.comap (algebraMap k[X] (Gm k))) =
    (Set.range (PrimeSpectrum.comap (evalRingHom (0:k))))ᶜ
  rw [PrimeSpectrum.localization_away_comap_range _ (X : k[X]),
    range_comap_of_surjective k (evalRingHom (0:k)) (sur k)]
  ext p
  change X ∉ p.asIdeal ↔ ¬ ((RingHom.ker (evalRingHom (0:k)) : Set k[X]) ⊆ p.asIdeal)
  apply not_congr
  constructor
  · intro h f hf
    apply p.asIdeal.mem_of_dvd _ h
    rw [X_dvd_iff,coeff_zero_eq_eval_zero]
    exact hf
  · intro h
    exact h (show X ∈ RingHom.ker (evalRingHom (0:k)) by simp)

end
end AstraOdd

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraOrientGraph
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraK2 AstraGWX AstraHermite AstraOdd MvPolynomial
namespace AstraOrient
noncomputable section

variable {k T : Type} [Field k] [CommRing T] {n : ℕ} (σ : k →+* T) (a : T)
set_option maxHeartbeats 1200000 in
abbrev P (T : Type) [CommRing T] (n : ℕ) := MvPolynomial (Fin n) T
set_option maxHeartbeats 1200000 in
abbrev base (T : Type) [CommRing T] (n : ℕ) := sm (C : T →+* P T n)
set_option maxHeartbeats 1200000 in
abbrev sec (v : Fin n → T) := sm (eval v)
set_option maxHeartbeats 1200000 in
abbrev rest (T : Type) [CommRing T] (n : ℕ) :=
  (rename (Fin.succ : Fin n → Fin (n+1)) (R := T)).toRingHom
set_option maxHeartbeats 1200000 in
abbrev headEval (n : ℕ) (a : T) : P T (n+1) →+* P T n :=
  eval₂Hom C (Fin.cons (C a) X)
set_option maxHeartbeats 1200000 in
abbrev coord (n : ℕ) (σ : k →+* T) (a : T) : P k 1 →+* P T (n+1) :=
  eval₂Hom (C.comp σ) (fun _ => X 0 - C a)
set_option maxHeartbeats 1200000 in
lemma head_retract : sm (headEval n a) ≫ sm (rest T n) = 𝟙 _ := by
  rw [← sm_comp]
  have h : (headEval n a).comp (rest T n) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [headEval, rest]
  rw [h]; exact Spec.map_id _
set_option maxHeartbeats 2400000 in
lemma headPush :
    IsPushout (CommRingCat.ofHom ((C : T →+* P T n).comp σ))
      (CommRingCat.ofHom (C : k →+* P k 1))
      (CommRingCat.ofHom (rest T n)) (CommRingCat.ofHom (coord n σ a)) := by
  let l (t : PushoutCocone (CommRingCat.ofHom ((C : T →+* P T n).comp σ))
      (CommRingCat.ofHom (C : k →+* P k 1))) :=
    eval₂Hom (t.inl.hom.comp C) (Fin.cons (t.inr.hom (X 0) + t.inl.hom (C a))
      (fun i : Fin n => t.inl.hom (X i)))
  refine ⟨⟨?_⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun t => CommRingCat.ofHom (l t)) ?_ ?_ ?_⟩⟩
  · apply CommRingCat.hom_ext
    change (rest T n).comp (C.comp σ) = (coord n σ a).comp C
    ext x
    simp [rest,coord]
  · intro t
    apply CommRingCat.hom_ext
    change (l t).comp (rest T n) = t.inl.hom
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [l,rest]
  · intro t
    apply CommRingCat.hom_ext
    change (l t).comp (coord n σ a) = t.inr.hom
    apply MvPolynomial.ringHom_ext
    · intro x
      simp only [RingHom.comp_apply,coord,eval₂Hom_C,l]
      exact congrArg (fun g : CommRingCat.of k ⟶ t.pt => g.hom x) t.condition
    · intro i
      rw [Subsingleton.elim i 0]
      simp [coord,l]
  · intro t m h₁ h₂
    apply CommRingCat.hom_ext
    change m.hom = l t
    have hm (u : P T n) : m.hom (rest T n u) = t.inl.hom u := by
      have hval := congrArg (fun g : CommRingCat.of (P T n) ⟶ t.pt => g.hom u) h₁
      change m.hom (rest T n u) = t.inl.hom u at hval
      exact hval
    have hn' (u : P k 1) : m.hom (coord n σ a u) = t.inr.hom u := by
      have hval := congrArg (fun g : CommRingCat.of (P k 1) ⟶ t.pt => g.hom u) h₂
      change m.hom (coord n σ a u) = t.inr.hom u at hval
      exact hval
    have hc (z : T) : m.hom (C z) = t.inl.hom (C z) := by simpa [rest] using hm (C z)
    apply MvPolynomial.ringHom_ext
    · intro z; simpa [l] using hc z
    · intro i
      cases i using Fin.cases with
      | zero =>
        have h := hn' (X (0:Fin 1))
        rw [coord,eval₂Hom_X',map_sub,hc,sub_eq_iff_eq_add] at h
        simp only [l,eval₂Hom_X',Fin.cons_zero]
        exact h
      | succ i => simpa [rest,l] using hm (X i)
set_option maxHeartbeats 1200000 in
lemma b0_eval : b0 k = sec (fun _ : Fin 1 => (0:k)) := by
  rw [b0,z0,base1,← sm_comp]
  apply congrArg sm
  apply RingHom.ext
  intro f
  exact MvPolynomial.eval₂_const_uniqueAlgEquiv (σ:=Fin 1) (R:=k) (φ:=RingHom.id k) (a:=0) (f:=f)
set_option maxHeartbeats 1200000 in
lemma headSquare :
    IsPullback (sm ((C : T →+* P T n).comp σ)) (sm (headEval n a)) (b0 k)
      (sm (coord n σ a)) := by
  have h : IsPullback (sm (coord n σ a)) (sm (rest T n)) (aC k (Fin 1))
      (sm ((C : T →+* P T n).comp σ)) := by
    apply isPullback_SpecMap_of_isPushout
    exact (headPush σ a).flip
  refine IsPullback.of_bot ?_ ?_ h
  · rw [head_retract,b0_over]
    exact IsPullback.id_vert _
  · rw [b0_eval,sec,← sm_comp,← sm_comp]
    apply congrArg sm
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [coord,headEval]

end
end AstraOrient


end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraOrientDetect
section
section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace AstraOrient
noncomputable section

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
set_option maxHeartbeats 700000 in
theorem detect (K : DerivedCategory C) (i : ℤ)
    (h : ∀ M : C, ∀ z : K ⟶ (DerivedCategory.singleFunctor C i).obj M, z = 0) :
    IsZero ((DerivedCategory.homologyFunctor C i).obj K) := by
  let L := DerivedCategory.Q.objPreimage K
  let e := DerivedCategory.Q.objObjPreimageIso K
  let f := mkHomToSingle (L.pOpcycles i) (by simp)
  have hf : DerivedCategory.Q.map f = 0 := by
    have hz := h (L.opcycles i) (e.inv ≫ DerivedCategory.Q.map f)
    exact (cancel_epi e.inv).mp (by rw [comp_zero]; exact hz)
  have hm : homologyMap f i = 0 := by
    rw [← cancel_epi ((DerivedCategory.homologyFunctorFactors C i).hom.app L),
        ← DerivedCategory.homologyFunctorFactors_hom_naturality,hf,Functor.map_zero,
        zero_comp,comp_zero]
  have hp : opcyclesMap f i ≫ (singleObjOpcyclesSelfIso _ _ _).inv = 𝟙 _ := by
    rw [← cancel_epi (L.pOpcycles i),p_opcyclesMap_assoc,pOpcycles_singleObjOpcyclesSelfIso_inv]
    simp [f]
  apply IsZero.of_iso _ ((DerivedCategory.homologyFunctor C i).mapIso e.symm ≪≫
    (DerivedCategory.homologyFunctorFactors C i).app L)
  change IsZero (L.homology i)
  rw [IsZero.iff_id_eq_zero,← cancel_mono (L.homologyι i),Category.id_comp,zero_comp]
  have hz := homologyι_naturality_assoc f i (singleObjOpcyclesSelfIso _ _ _).inv
  rw [hm,zero_comp,hp,Category.comp_id] at hz
  exact hz.symm

end
end AstraOrient


end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraOrientFaithful
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite GouGWXOnePointSheafComplex
namespace AstraOrient
noncomputable section

universe gouIAstraOrientFaithful0u gouIAstraOrientFaithful0v
noncomputable local instance gouUniqueAstraOrientFaithfulAlias1 (coeff : Type gouIAstraOrientFaithful0v) [Category.{gouIAstraOrientFaithful0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIAstraOrientFaithful0u + 1} coeff] {Xg Yg : Scheme.{gouIAstraOrientFaithful0u}} (fg : Xg ⟶ Yg) : (R((fg)_*[coeff])).CommShift ℤ :=
  astraRStarShift coeff fg
noncomputable local instance gouUniqueAstraOrientFaithfulAlias2 (coeff : Type gouIAstraOrientFaithful0v) [Category.{gouIAstraOrientFaithful0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIAstraOrientFaithful0u + 1} coeff] {Xg Yg : Scheme.{gouIAstraOrientFaithful0u}} (fg : Xg ⟶ Yg) [HasCompactification fg] : (R(fg)_![coeff]).CommShift ℤ :=
  astraRShriekShift coeff fg


set_option maxHeartbeats 1200000 in
theorem trFaith {X Y : Scheme} (f g : X ⟶ Y) [HasCompactification f] [HasCompactification g]
    (e : f = g) (h : (L((f)^*[(AstraGWX.A₂.{0})]) ⋙ R(f)_![(AstraGWX.A₂.{0})]).Faithful) :
    (L((g)^*[(AstraGWX.A₂.{0})]) ⋙ R(g)_![(AstraGWX.A₂.{0})]).Faithful := by subst g; exact h
set_option maxHeartbeats 1200000 in
theorem faithful (k : Type) [Field k] [IsAlgClosed k] (hn : (2:k) ≠ 0) (r : ℕ) :
    (L((aC k (Fin r))^*[(AstraGWX.A₂.{0})]) ⋙ R(aC k (Fin r))_![(AstraGWX.A₂.{0})]).Faithful := by
  let Y := Spec (.of k)
  let p := AffineSpace (ULift.{0} (Fin r)) Y ↘ Y
  let z := (stdIso k r).hom
  have he : z ≫ p = aC k (Fin r) := (stdCart k r).w.trans (Category.comp_id _)
  have : HasCompactification (z ≫ p) := HasCompactification.of_eq he.symm
  have := isEquivalence_upperStar (AstraGWX.A₂.{0}) z
  have : (D((z)^*[(AstraGWX.A₂.{0})])).IsEquivalence := Functor.isEquivalence_mapDerivedCategory _
  let adj := mapDerivedUpperStarLowerStarAdjunction (AstraGWX.A₂.{0}) z
  have hu : IsIso adj.unit := adj.unit_isIso_of_L_fully_faithful
  let u : L((z)^*[(AstraGWX.A₂.{0})]) ⋙ R(z)_![(AstraGWX.A₂.{0})] ≅ shiftFunctor _ (0:ℤ) :=
    Functor.isoWhiskerRight (leftDerivedUpperStarIsoMapDerivedCategory (AstraGWX.A₂.{0}) z) _ ≪≫
    Functor.isoWhiskerLeft _ (rightDerivedLowerShriekIsoRightDerivedLowerStar (AstraGWX.A₂.{0}) z) ≪≫
    (asIso adj.unit).symm ≪≫ (shiftFunctorZero _ ℤ).symm
  obtain ⟨v⟩ := wave3_affineSpace_relative_shift_mod2 k hn (𝟙 Y) r
  obtain ⟨w⟩ := wave3_projection_shift_compose (Λ₂.{0}) z p 0 (-(2*(r:ℤ))) u v
  have t := Functor.Faithful.of_iso w.symm
  exact trFaith _ _ he t
set_option maxHeartbeats 1200000 in
theorem detectVia {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    (P : DerivedCategory C ⥤ DerivedCategory D) (R : DerivedCategory D ⥤ DerivedCategory C)
    [P.PreservesZeroMorphisms] [R.PreservesZeroMorphisms] [R.CommShift ℤ] [(P ⋙ R).Faithful]
    {K : DerivedCategory C} {J : DerivedCategory D} (i d : ℤ)
    (z : J ⟶ (P.obj K)⟦d⟧) [IsIso (R.map z)]
    (h : ∀ M : C, Subsingleton (J ⟶ (P.obj ((DerivedCategory.singleFunctor _ i).obj M))⟦d⟧)) :
    IsZero ((DerivedCategory.homologyFunctor _ i).obj K) := by
  apply detect
  intro M f
  have a : z ≫ (P.map f)⟦d⟧' = 0 := (h M).elim _ _
  have b : R.map ((P.map f)⟦d⟧') = 0 := by
    rw [← cancel_epi (R.map z),← Functor.map_comp,a,Functor.map_zero,comp_zero]
  apply (P ⋙ R).map_injective
  rw [Functor.map_zero,Functor.comp_map]
  apply (shiftFunctor _ d).map_injective
  rw [Functor.map_zero,← cancel_epi ((R.commShiftIso d).hom.app (P.obj K)),comp_zero]
  have u := (R.commShiftIso d).hom.naturality (P.map f)
  simp only [Functor.comp_map] at u
  exact u.symm.trans (by rw [show (shiftFunctor _ d).map (P.map f) = (P.map f)⟦d⟧' from rfl,b,zero_comp])


end
end AstraOrient

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraLag
section
section
open Polynomial
namespace AstraOdd
noncomputable section

variable {k : Type} [Field k] [DecidableEq k] {s : ℕ} (f : Fin s → k[X]) (α : k)
set_option maxHeartbeats 1400000 in
def marks := Finset.univ.biUnion (fun i => (f i).roots.toFinset)
set_option maxHeartbeats 1400000 in
lemma mem (i : Fin s) (h : α ∈ (f i).roots) : α ∈ marks f :=
  Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Multiset.mem_toFinset.mpr h⟩
set_option maxHeartbeats 1400000 in
lemma card : (marks f).card ≤ ∑ i, (f i).natDegree := by
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum ?_)
  intro i _
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
set_option maxHeartbeats 1400000 in
def lag := ∏ β ∈ (marks f).erase α, (X - C β)
set_option maxHeartbeats 1400000 in
lemma deg (h : α ∈ marks f) : (lag f α).natDegree < ∑ i, (f i).natDegree := by
  have p := Finset.card_pos.mpr (show (marks f).Nonempty from ⟨α,h⟩)
  have c := card f
  rw [lag,natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C,Finset.sum_const,smul_eq_mul,mul_one,Finset.card_erase_of_mem h]
  omega
set_option maxHeartbeats 1400000 in
lemma nz : (lag f α).eval α ≠ 0 := by
  rw [lag,eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro β h
  rw [eval_sub,eval_X,eval_C]
  exact sub_ne_zero.mpr (Finset.mem_erase.mp h).1.symm
set_option maxHeartbeats 1400000 in
lemma zero (β : k) (h : β ∈ marks f) (hne : β ≠ α) : (lag f α).eval β = 0 := by
  rw [lag,eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne,h⟩) (by simp)
variable (a : Fin s → k[X]) (i : Fin s)
set_option maxHeartbeats 1400000 in
def G (v : k[X]) (t : Fin s) (β : k) :=
  (f t).derivative.eval β + (a t).eval β * v.eval β
set_option maxHeartbeats 1400000 in
def shear (u : k) (v : k[X]) :=
  v + C ((u^2-1) * G f a v i α / ((a i).eval α * (lag f α).eval α)) * lag f α
set_option maxHeartbeats 1400000 in
theorem atMark (ha : (a i).eval α ≠ 0) (u : k) (v : k[X]) :
    G f a (shear f α a i u v) i α = u^2 * G f a v i α := by
  unfold G shear
  rw [eval_add,eval_mul,eval_C]
  have := nz f α
  unfold G
  field_simp
  ring
set_option maxHeartbeats 1400000 in
theorem away (u : k) (v : k[X]) (t : Fin s) (β : k)
    (h : β ∈ (f t).roots) (hne : β ≠ α) :
    G f a (shear f α a i u v) t β = G f a v t β := by
  simp [G,shear,zero f α β (mem f β t h) hne]


end
end AstraOdd

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraAction
section
section
open Polynomial
namespace AstraOdd
noncomputable section

variable {k : Type} [Field k] [DecidableEq k] {s : ℕ} (f : Fin s → k[X]) (α : k)
    (a : Fin s → k[X]) (i : Fin s)
set_option maxHeartbeats 1600000 in
theorem comp (ha : (a i).eval α ≠ 0) (u t : k) (v : k[X]) :
    shear f α a i t (shear f α a i u v) = shear f α a i (t*u) v := by
  unfold shear
  erw [atMark f α a i ha,add_assoc,← add_mul,← map_add]
  congr 3
  ring
set_option maxHeartbeats 1600000 in
lemma ends (u : k) (hu : u^2 = 1) (v : k[X]) : shear f α a i u v = v := by simp [shear,hu]
set_option maxHeartbeats 1600000 in
lemma prod_scale (ha : (a i).eval α ≠ 0) (u : k) (v : k[X]) (t : Multiset k)
    (ht : t ≤ (f i).roots) :
    (t.map (G f a (shear f α a i u v) i)).prod =
    (u^2)^(t.count α) * (t.map (G f a v i)).prod := by
  induction t using Multiset.induction_on with
  | empty => simp
  | @cons x t ih =>
    have hxt : x ∈ (f i).roots := Multiset.mem_of_le ht (by simp)
    have ht' : t ≤ (f i).roots := (Multiset.le_cons_self _ _).trans ht
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons,ih ht']
    by_cases e : x = α
    · subst x
      rw [atMark f α a i ha,Multiset.count_cons_self,pow_succ]
      ring
    · rw [away f α a i u v i x hxt e]
      simp [Multiset.count_cons,Ne.symm e]
      ring
set_option maxHeartbeats 1600000 in
def norm (v : k[X]) := ∏ t, ((f t).roots.map (G f a v t)).prod
set_option maxHeartbeats 1600000 in
theorem norm_scale (ha : (a i).eval α ≠ 0) (hd : ∀ t, t ≠ i → α ∉ (f t).roots)
    (u : k) (v : k[X]) :
    norm f a (shear f α a i u v) = (u^2)^((f i).roots.count α) * norm f a v := by
  unfold norm
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),← Finset.mul_prod_erase _ (fun t =>
    ((f t).roots.map (G f a v t)).prod) (Finset.mem_univ i),
    prod_scale f α a i ha u v _ le_rfl,mul_assoc]
  apply congrArg (_ * ·)
  apply congrArg (_ * ·)
  apply Finset.prod_congr rfl
  intro t ht
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro β hβ
  exact away f α a i u v t β hβ (fun h => hd t (Finset.mem_erase.mp ht).1 (h ▸ hβ))

end
end AstraOdd

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraLaw
section
section
open Polynomial
namespace AstraOdd
noncomputable section

variable {k : Type} [Field k] [DecidableEq k] {s : ℕ} (f : Fin s → k[X]) (α : k)
    (a : Fin s → k[X]) (i : Fin s)
    {r : ℕ} {R S : Type} [CommRing R] [CommRing S]
set_option maxHeartbeats 1600000 in
def vv (v : Fin r → R) : R[X] := ∑ m, monomial m.val (v m)
set_option maxHeartbeats 1600000 in
lemma vvc (v : Fin r → R) (m : Fin r) : (vv v).coeff m = v m := by
  rw [vv,finsetSum_coeff]
  simp only [coeff_monomial,Finsupp.single_apply,Fin.val_inj,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
set_option maxHeartbeats 1600000 in
def law (φ : k →+* R) (u : R) (v : Fin r → R) (m : Fin r) :=
  v m + (u^2-1) * (φ ((f i).derivative.eval α) + φ ((a i).eval α) * (vv v).eval (φ α)) *
    φ ((((a i).eval α * (lag f α).eval α)⁻¹) * (lag f α).coeff m)
set_option maxHeartbeats 1600000 in
theorem natural (φ : k →+* R) (ψ : R →+* S) (u : R) (v : Fin r → R) :
    ψ ∘ law f α a i φ u v = law f α a i (ψ.comp φ) (ψ u) (ψ ∘ v) := by
  funext m
  have e : (vv v).map ψ = vv (ψ ∘ v) := by simp [vv,Polynomial.map_sum]
  simp [law]
  rw [← e,eval_map,eval₂_at_apply]
set_option maxHeartbeats 1600000 in
theorem law_shear (hm : α ∈ (f i).roots) (hr : (∑ t, (f t).natDegree) ≤ r)
    (u : k) (v : Fin r → k) :
    vv (law f α a i (RingHom.id k) u v) = shear f α a i u (vv v) := by
  ext n
  by_cases hn : n < r
  · let m : Fin r := ⟨n,hn⟩
    change (vv _).coeff m = (shear ..).coeff m
    rw [vvc,shear,coeff_add,vvc,coeff_C_mul]
    simp only [law,G,RingHom.id_apply,div_eq_mul_inv]
    ring
  · have e : (lag f α).coeff n = 0 :=
      coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (deg f α (mem f α i hm)) (hr.trans (le_of_not_gt hn)))
    have h (w : Fin r → k) : (vv w).coeff n = 0 := by
      rw [vv,finsetSum_coeff]
      exact Finset.sum_eq_zero fun j _ => by rw [coeff_monomial,Finsupp.single_apply,if_neg (by omega)]
    rw [h,shear,coeff_add,h,coeff_C_mul,e,mul_zero,add_zero]

end
end AstraOdd

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraAxes
section
section
open Polynomial
namespace AstraOdd
noncomputable section
variable {k : Type} [Field k] {r : ℕ} (m : Fin r) (d : Fin r → k)
abbrev J := { j : Fin r // j ≠ m }
abbrev Side {k : Type} [Field k] := MvPolynomial (J m) k
abbrev V (k : Type) [Field k] (r : ℕ) := MvPolynomial (Fin r) k
def side : Side (k:=k) m →+* V (k:=k) (r:=r) := MvPolynomial.eval₂Hom MvPolynomial.C
  fun j => MvPolynomial.X j.val - MvPolynomial.X m * MvPolynomial.C (d j.val)
def axisX (j : Fin r) : (Side (k:=k) m)[X] :=
  (if h : j = m then 0 else C (MvPolynomial.X ⟨j,h⟩)) +
    X * C (MvPolynomial.C (d j))
def axis : V (k:=k) (r:=r) →+* (Side (k:=k) m)[X] :=
  MvPolynomial.eval₂Hom (C.comp MvPolynomial.C) (axisX m d)
def revAxis : (Side (k:=k) m)[X] →+* V (k:=k) (r:=r) :=
  eval₂RingHom (side m d) (MvPolynomial.X m)
lemma axis_side (hd : d m = 1) : (axis m d).comp (side m d) = C := by
  apply MvPolynomial.ringHom_ext
  · intro c; simp [axis,side]
  · intro j
    rw [RingHom.comp_apply,side,MvPolynomial.eval₂Hom_X',map_sub,map_mul]
    simp [axis,axisX,hd,j.property]
def axisEquiv (hd : d m = 1) : V (k:=k) (r:=r) ≃+* (Side (k:=k) m)[X] := by
  refine RingEquiv.ofRingHom (axis m d) (revAxis m d) ?_ ?_
  · apply Polynomial.ringHom_ext
    · intro c
      exact (show axis m d (revAxis m d (C c)) = C c by
        rw [show revAxis m d (C c) = side m d c from eval₂_C _ _,← RingHom.comp_apply,axis_side m d hd])
    · simp [revAxis,axis,axisX,hd]
  · apply MvPolynomial.ringHom_ext
    · intro c; simp [axis,revAxis,side]
    · intro j
      by_cases e : j = m
      · subst j; simp [axis,revAxis,axisX,side,hd]
      · simp [axis,axisX,revAxis,side,e,eval₂_add,eval₂_mul]
        rw [mul_comm (MvPolynomial.C _),sub_add_cancel]

end
end AstraOdd

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraLine
section
section
open Polynomial
namespace AstraOdd
noncomputable section

variable {k : Type} [Field k] [IsAlgClosed k] [DecidableEq k] {s : ℕ}
    (f : Fin s → k[X]) (α : k) (a : Fin s → k[X]) (i : Fin s)
set_option maxHeartbeats 800000 in
theorem line (ha : (a i).eval α ≠ 0) (hd : ∀ t, t ≠ i → α ∉ (f t).roots)
    (v : k[X]) :
    ∃ c : k, ∀ t : k, norm f a (v + C t * lag f α) =
      c * (G f a v i α + ((a i).eval α * (lag f α).eval α)*t)^((f i).roots.count α) := by
  let h := (a i).eval α * (lag f α).eval α
  let b := G f a v i α
  have hn : h ≠ 0 := mul_ne_zero ha (nz f α)
  let w := v + C ((1-b)/h) * lag f α
  have hw : G f a w i α = 1 := by
    change _ + _ * (v + C ((1-b)/h) * lag f α).eval α = _
    rw [eval_add,eval_mul,eval_C,mul_add,← add_assoc]
    change b + _ = _
    rw [mul_left_comm,div_mul_cancel₀ _ hn]
    ring
  refine ⟨norm f a w,fun t => ?_⟩
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (b+h*t) (by decide : 0 < (2:ℕ))
  have e : shear f α a i u w = v + C t * lag f α := by
    rw [shear,hw,mul_one,hu]
    unfold w
    rw [add_assoc,← add_mul,← map_add]
    change v + C ((1-b)/h + (b+h*t-1)/h) * lag f α = _
    rw [← add_div,show 1-b+(b+h*t-1) = t*h by ring,mul_div_cancel_right₀ _ hn]
  rw [← e,norm_scale _ _ _ _ ha hd,hu,mul_comm]

end
end AstraOdd

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraAxisFormula
section
section
open Polynomial
namespace AstraOdd
noncomputable section

variable {k : Type} [Field k] [IsAlgClosed k] [DecidableEq k] {s r : ℕ}
    (f : Fin s → k[X]) (α : k) (a : Fin s → k[X]) (i : Fin s)
    (m : Fin r)
set_option maxHeartbeats 1000000 in
def rest (j : Fin r) : Side (k:=k) m :=
  if h : j = m then 0 else MvPolynomial.X ⟨j,h⟩
set_option maxHeartbeats 1000000 in
def dir (j : Fin r) := (lag f α).coeff j
set_option maxHeartbeats 1000000 in
lemma dir_one (hm : m.val = (lag f α).natDegree) : dir f α m = 1 := by
  have h : (lag f α).Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  rw [dir,hm]
  exact h
set_option maxHeartbeats 1000000 in
lemma axis_v (hd : (lag f α).natDegree < r) (y : J m → k) (t : k) :
    vv (fun j => MvPolynomial.eval y (rest m j) + t * dir f α j) =
    vv (fun j => MvPolynomial.eval y (rest m j)) + C t * lag f α := by
  ext n
  by_cases hn : n < r
  · let j : Fin r := ⟨n,hn⟩
    change (vv _).coeff j = (_ + _ : k[X]).coeff j
    rw [vvc,coeff_add,vvc,coeff_C_mul];rfl
  · have e : (lag f α).coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have h (w : Fin r → k) : (vv w).coeff n = 0 := by
      rw [vv,finsetSum_coeff]
      exact Finset.sum_eq_zero fun j _ => by rw [coeff_monomial,Finsupp.single_apply,ite_eq_right_iff.mpr (by intro;omega)]
    rw [h,coeff_add,h,coeff_C_mul,e,mul_zero,add_zero]
set_option maxHeartbeats 1000000 in
def baseG : Side (k:=k) m :=
  MvPolynomial.C ((f i).derivative.eval α) + MvPolynomial.C ((a i).eval α) *
    (vv (rest m)).eval (MvPolynomial.C α)
set_option maxHeartbeats 1000000 in
lemma evG (y : J m → k) :
    MvPolynomial.eval y (baseG f α a i m) =
    G f a (vv (fun j => MvPolynomial.eval y (rest m j))) i α := by
  simp [baseG,G,vv,eval_finsetSum,eval_monomial]
set_option maxHeartbeats 1000000 in
lemma evAxis (p : V k r) (y : J m → k) (t : k) :
    eval₂ (MvPolynomial.eval y) t (axis m (dir f α) p) =
    MvPolynomial.eval (fun j => MvPolynomial.eval y (rest m j) + t * dir f α j) p := by
  change ((eval₂RingHom (MvPolynomial.eval y) t).comp (axis m (dir f α))) p = _
  apply DFunLike.congr_fun
  apply MvPolynomial.ringHom_ext
  · intro c; simp [axis]
  · intro j; by_cases h : j = m <;> simp [axis,axisX,rest,eval₂_add,eval₂_mul,h] <;> ring
set_option maxHeartbeats 1000000 in
theorem factorAxis (ha : (a i).eval α ≠ 0) (hd : ∀ t, t ≠ i → α ∉ (f t).roots)
    (hr : (lag f α).natDegree < r) (p : V k r)
    (hp : ∀ v, MvPolynomial.eval v p = norm f a (vv v)) :
    ∃ c b : Side (k:=k) m, ∃ h : k, h ≠ 0 ∧ axis m (dir f α) p =
      C c * (C b + X * C (MvPolynomial.C h))^((f i).roots.count α) := by
  let h := (a i).eval α * (lag f α).eval α
  have hn : h ≠ 0 := mul_ne_zero ha (nz f α)
  let b := baseG f α a i m
  let P := axis m (dir f α) p
  let T := (1-b) * MvPolynomial.C h⁻¹
  refine ⟨P.eval T,b,h,hn,?_⟩
  apply Polynomial.ext
  intro n
  apply MvPolynomial.funext
  intro y
  rw [← coeff_map,← coeff_map]
  apply congrArg (fun z : k[X] => z.coeff n)
  apply Polynomial.funext
  intro t
  obtain ⟨c,hc⟩ := line f α a i ha hd (vv (fun j => MvPolynomial.eval y (rest m j)))
  have ee (x : k) : P.eval₂ (MvPolynomial.eval y) x = c * (MvPolynomial.eval y b + h*x)^((f i).roots.count α) := by
    unfold b
    rw [evG]
    unfold P
    rw [evAxis,hp,axis_v _ _ _ hr,hc]
  have ec : MvPolynomial.eval y (P.eval T) = c := by
    rw [← eval₂_at_apply,ee]
    have et : MvPolynomial.eval y b + h * MvPolynomial.eval y T = 1 := by
      simp only [T,map_mul,map_sub,map_one,MvPolynomial.eval_C]
      field_simp
      ring
    rw [et,one_pow,mul_one]
  rw [eval_map,eval_map,ee,eval₂_mul,eval₂_C,ec,eval₂_pow,eval₂_add,eval₂_C,eval₂_mul,eval₂_X,eval₂_C,MvPolynomial.eval_C,mul_comm h t]

end
end AstraOdd

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraNormAxis
section
section
open Polynomial
namespace AstraOdd
noncomputable section
variable {k : Type} [Field k] {R : Type} [CommRing R] (φ : k →+* R) (b : R) (h : k)
def normAxis (hn : h ≠ 0) : R[X] ≃+* R[X] := by
  let v := eval₂RingHom (C : R →+* R[X]) ((X-C b)*C (φ h⁻¹))
  let w := eval₂RingHom (C : R →+* R[X]) (C b+X*C (φ h))
  refine RingEquiv.ofRingHom v w ?_ ?_
  · apply Polynomial.ringHom_ext
    · intro y; simp [v,w]
    · simp only [RingHom.comp_apply,v,w,coe_eval₂RingHom,eval₂_X,eval₂_C,eval₂_add,eval₂_mul,RingHom.id_apply]
      rw [mul_assoc,← C_mul,← map_mul,inv_mul_cancel₀ hn,map_one,map_one,mul_one]
      ring
  · apply Polynomial.ringHom_ext
    · intro y; simp [v,w]
    · simp only [RingHom.comp_apply,v,w,coe_eval₂RingHom,eval₂_X,eval₂_C,eval₂_sub,eval₂_mul,RingHom.id_apply]
      rw [add_sub_cancel_left,mul_assoc,← C_mul,← map_mul,mul_inv_cancel₀ hn,map_one,map_one,mul_one]
lemma normAxis_C (hn : h ≠ 0) (z : R) : normAxis φ b h hn (C z) = C z := eval₂_C _ _
lemma normAxis_X (hn : h ≠ 0) : normAxis φ b h hn (C b + X*C (φ h)) = X := by
  rw [map_add,map_mul,normAxis_C,normAxis_C]
  have e : normAxis φ b h hn X = (X-C b)*C (φ h⁻¹) := eval₂_X _ _
  rw [e,mul_assoc,← C_mul,← map_mul,inv_mul_cancel₀ hn,map_one,map_one,mul_one]
  ring
theorem axisMonomial (hn : h ≠ 0) (c : R) (e : ℕ) :
    normAxis φ b h hn (C c * (C b + X * C (φ h))^e) = C c * X^e := by
  rw [map_mul,map_pow,normAxis_X,normAxis_C]

end
end AstraOdd

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraAxisPush
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial AstraK2
namespace AstraOdd
noncomputable section

variable {R S : Type} [CommRing R] [CommRing S] (ψ : R →+* S)
set_option maxHeartbeats 1200000 in
theorem pushC : IsPushout (CommRingCat.ofHom ψ)
    (CommRingCat.ofHom (C : R →+* R[X]))
    (CommRingCat.ofHom (C : S →+* S[X])) (CommRingCat.ofHom (mapRingHom ψ)) := by
  refine ⟨⟨?_⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun t => CommRingCat.ofHom (eval₂RingHom t.inl.hom (t.inr.hom X))) ?_ ?_ ?_⟩⟩
  · apply CommRingCat.hom_ext
    exact RingHom.ext fun c => (Polynomial.map_C ψ).symm
  · intro t
    apply CommRingCat.hom_ext
    exact RingHom.ext fun c => eval₂_C _ _
  · intro t
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro c
      change eval₂ t.inl.hom (t.inr.hom X) ((C c).map ψ) = _
      rw [Polynomial.map_C,eval₂_C]
      exact congrArg (fun f => CommRingCat.Hom.hom f c) t.condition
    · change eval₂ t.inl.hom (t.inr.hom X) (X.map ψ) = _
      rw [Polynomial.map_X,eval₂_X]
  · intro t m h₁ h₂
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro c
      change m.hom (C c) = eval₂ t.inl.hom (t.inr.hom X) (C c)
      rw [eval₂_C]
      exact congrArg (fun f => CommRingCat.Hom.hom f c) h₁
    · change m.hom X = eval₂ t.inl.hom (t.inr.hom X) X
      rw [eval₂_X]
      have e := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h₂) (X : Polynomial R)
      change m.hom (X.map ψ) = t.inr.hom X at e
      rwa [Polynomial.map_X] at e
set_option maxHeartbeats 1200000 in
theorem axisPull :
    IsPullback (sm (mapRingHom ψ)) (sm (C : S →+* S[X])) (sm (C : R →+* R[X])) (sm ψ) := by
  apply isPullback_SpecMap_of_isPushout
  exact (pushC ψ).flip

end
end AstraOdd

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraAxisSquare
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial AstraK2 AstraGWX AstraHermite
namespace AstraOdd
noncomputable section

variable {R S k : Type} [CommRing R] [CommRing S] [Field k]
    (E : S ≃+* R[X]) (ψ : R →+* k)
set_option maxHeartbeats 1100000 in
abbrev proj := sm (E.symm.toRingHom.comp (C : R →+* R[X]))
set_option maxHeartbeats 1100000 in
abbrev fromAxis := inv (base1 k) ≫ sm (mapRingHom ψ) ≫ sm E.toRingHom
set_option maxHeartbeats 1100000 in
theorem axisSquare :
    IsPullback (fromAxis E ψ) (aC k (Fin 1)) (proj E) (sm ψ) := by
  have : IsIso (sm E.toRingHom) := by
    refine ⟨sm E.symm.toRingHom,?_,?_⟩
    · have e : E.toRingHom.comp E.symm.toRingHom = RingHom.id _ :=
        RingHom.ext fun x => E.apply_symm_apply x
      rw [← sm_comp,e]; exact Spec.map_id _
    · have e : E.symm.toRingHom.comp E.toRingHom = RingHom.id _ :=
        RingHom.ext fun x => E.symm_apply_apply x
      rw [← sm_comp,e]; exact Spec.map_id _
  have a : IsPullback (sm E.toRingHom) (sm (C : R →+* R[X])) (proj E) (𝟙 _) := by
    apply IsPullback.of_horiz_isIso
    constructor
    rw [Category.comp_id,proj,← sm_comp]
    exact congrArg sm (RingHom.ext fun x => E.apply_symm_apply _)
  have b : IsPullback (inv (base1 k)) (aC k (Fin 1)) (sm (C : k →+* k[X])) (𝟙 _) := by
    apply IsPullback.of_horiz_isIso
    constructor
    rw [← base1_over,IsIso.inv_hom_id_assoc,Category.comp_id]
  have d := b.paste_horiz ((axisPull ψ).paste_horiz a)
  rw [Category.comp_id,Category.id_comp] at d
  exact d

end
end AstraOdd

end
end
