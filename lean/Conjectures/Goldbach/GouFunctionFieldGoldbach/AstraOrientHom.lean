import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTracePower
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.BigOperators.Fin
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraAmplitude
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFiberObj
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.AffineDirectImageVanishing
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.HomSingleProjective
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.DerivedCategory.Adjunction
import Mathlib.Algebra.Category.ModuleCat.Projective

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraQuadAlg
section
section
open MvPolynomial AstraK2
namespace AstraFermat
noncomputable section

variable (k : Type) [Field k] (n : ℕ)
set_option maxHeartbeats 1250000 in
abbrev R := MvPolynomial (Fin n) k
set_option maxHeartbeats 1250000 in
def d : R k n := 1 - ∑ i : Fin n, (X i)^4
set_option maxHeartbeats 1250000 in
abbrev ideal := Ideal.span ({d k n} : Set (R k n))
set_option maxHeartbeats 1250000 in
abbrev F := R k n ⧸ ideal k n
set_option maxHeartbeats 1250000 in
abbrev mk := Ideal.Quotient.mk (ideal k n)
set_option maxHeartbeats 1250000 in
abbrev Q := B (d k n)
set_option maxHeartbeats 1250000 in
abbrev u := x (d k n)
set_option maxHeartbeats 1250000 in
abbrev T := B (u k n)
set_option maxHeartbeats 1250000 in
abbrev z := x (u k n)
set_option maxHeartbeats 1250000 in
abbrev inc := (ι (u k n)).comp (ι (d k n))
set_option maxHeartbeats 1250000 in
def rd : R k (n+1) →+* T k n := eval₂Hom ((inc k n).comp C)
  (Fin.cases (z k n) (fun i => inc k n (X i)))
set_option maxHeartbeats 1250000 in
lemma rd0 : rd k n (X 0) = z k n := by simp [rd]
set_option maxHeartbeats 1250000 in
lemma rdS (i : Fin n) : rd k n (X i.succ) = inc k n (X i) := by simp [rd]
set_option maxHeartbeats 1250000 in
lemma rdC (a : k) : rd k n (C a) = inc k n (C a) := by simp [rd]
set_option maxHeartbeats 1250000 in
lemma rdD : rd k n (d k (n+1)) = 0 := by
  have a : z k n ^ 4 = inc k n (d k n) := by
    rw [show (4:ℕ) = 2*2 from rfl,pow_mul,AstraK2.sq,← map_pow,AstraK2.sq]
    rfl
  have e : inc k n (d k n) = 1 - ∑ i : Fin n, (inc k n (X i))^4 :=
    by exact (map_sub (inc k n) 1 (∑ i : Fin n,(X i)^4)).trans (by rw [map_one,map_sum];simp)
  change rd k n (1 - ∑ i : Fin (n+1), (X i)^4) = 0
  rw [Fin.sum_univ_succ,map_sub,map_one,map_add,map_pow,rd0,a,e,map_sum]
  simp only [map_pow,rdS,sub_add_cancel,sub_self]
set_option maxHeartbeats 1250000 in
def down : F k (n+1) →+* T k n :=
  Ideal.Quotient.lift _ (rd k n) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (show d k (n+1) ∈ RingHom.ker (rd k n) from rdD k n)))
set_option maxHeartbeats 1250000 in
abbrev old := (mk k (n+1)).comp (rename (R:=k) (Fin.succ : Fin n → Fin (n+1))).toRingHom
set_option maxHeartbeats 1250000 in
abbrev var0 := mk k (n+1) (X 0)
set_option maxHeartbeats 1250000 in
lemma oldD : var0 k n ^ 4 = old k n (d k n) := by
  have h : mk k (n+1) (d k (n+1)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  rw [d,Fin.sum_univ_succ,map_sub,map_one,map_add,map_pow,map_sum,sub_eq_zero] at h
  rw [d,map_sub,map_one,map_sum,eq_sub_iff_add_eq]
  simpa only [var0,old,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
    map_pow,rename_X] using h.symm
set_option maxHeartbeats 1250000 in
def side : Q k n →+* F k (n+1) := AdjoinRoot.lift (f:=pol (d k n)) (old k n) (var0 k n ^ 2)
  (by simp [pol,← pow_mul,oldD])
set_option maxHeartbeats 1250000 in
lemma side0 : side k n (u k n) = var0 k n ^ 2 := AdjoinRoot.lift_root _
set_option maxHeartbeats 1250000 in
lemma sideC (w) : side k n (ι (d k n) w) = old k n w := AdjoinRoot.lift_of _
set_option maxHeartbeats 1250000 in
def up : T k n →+* F k (n+1) := AdjoinRoot.lift (f:=pol (u k n)) (side k n) (var0 k n)
  (by simp [pol,side0])
set_option maxHeartbeats 1250000 in
lemma up0 : up k n (z k n) = var0 k n := AdjoinRoot.lift_root _
set_option maxHeartbeats 1250000 in
lemma upC (w) : up k n (ι (u k n) w) = side k n w := AdjoinRoot.lift_of _
set_option maxHeartbeats 1250000 in
lemma upInc (w) : up k n (inc k n w) = old k n w := by rw [inc,RingHom.comp_apply,upC,sideC]
set_option maxHeartbeats 1250000 in
lemma downOld : (down k n).comp (old k n) = inc k n := by
  change (rd k n).comp (rename (R:=k) (Fin.succ : Fin n → Fin (n+1))).toRingHom = _
  apply MvPolynomial.ringHom_ext
  · intro a; simp [rdC]
  · intro i; simp [rdS]
set_option maxHeartbeats 1250000 in
lemma down0 : down k n (var0 k n) = z k n := rd0 k n
set_option maxHeartbeats 1250000 in
def fourEquiv : F k (n+1) ≃+* T k n := by
  refine RingEquiv.ofRingHom (down k n) (up k n) ?_ ?_
  · apply AdjoinRoot.ringHom_ext
    · apply AdjoinRoot.ringHom_ext
      · apply RingHom.ext
        intro w
        change down k n (up k n (inc k n w)) = inc k n w
        rw [upInc]
        exact DFunLike.congr_fun (downOld k n) w
      · change down k n (up k n (ι (u k n) (u k n))) = ι (u k n) (u k n)
        rw [upC,side0,map_pow,down0,AstraK2.sq]
    · change down k n (up k n (z k n)) = z k n
      rw [up0,down0]
  · refine RingHom.ext fun w => ?_
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective w
    have e : (up k n).comp (rd k n) = mk k (n+1) := by
      apply MvPolynomial.ringHom_ext
      · intro a;rw [RingHom.comp_apply,rdC,upInc];simp [old]
      · intro i
        cases i using Fin.cases with
        | zero => rw [RingHom.comp_apply,rd0,up0]
        | succ i => rw [RingHom.comp_apply,rdS,upInc];simp [old]
    exact DFunLike.congr_fun e p

end
end AstraFermat

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraQuadBranch
section
section
open MvPolynomial AstraK2
namespace AstraFermat
noncomputable section

variable (k : Type) [Field k] (n : ℕ)
set_option maxHeartbeats 1000000 in
lemma mkD : mk k n (d k n) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
set_option maxHeartbeats 1000000 in
def zeroQ : Q k n →+* F k n := AdjoinRoot.lift (f:=pol (d k n)) (mk k n) 0
  (by simp [pol,mkD])
set_option maxHeartbeats 1000000 in
lemma zeroQ_u : zeroQ k n (u k n) = 0 := AdjoinRoot.lift_root _
set_option maxHeartbeats 1000000 in
lemma zeroQ_inc : (zeroQ k n).comp (ι (d k n)) = mk k n := AdjoinRoot.lift_comp_of _
set_option maxHeartbeats 1000000 in
lemma zeroQ_sur : Function.Surjective (zeroQ k n) := by
  intro w
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective w
  exact ⟨ι (d k n) v,DFunLike.congr_fun (zeroQ_inc k n) v⟩
set_option maxHeartbeats 1000000 in
lemma kerF (p : Ideal (R k n)) : RingHom.ker (mk k n) ≤ p ↔ d k n ∈ p := by
  rw [mk,Ideal.mk_ker,ideal,Ideal.span_singleton_le_iff_mem]
set_option maxHeartbeats 1000000 in
lemma kerQ (p : Ideal (Q k n)) : RingHom.ker (zeroQ k n) ≤ p ↔ u k n ∈ p := by
  refine ⟨fun h => h (show u k n ∈ RingHom.ker (zeroQ k n) from zeroQ_u k n),?_⟩
  intro hp
  let t := Ideal.Quotient.mk p
  let r := t.comp (ι (d k n))
  have hu : t (u k n) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hp
  have hd : r (d k n) = 0 := by
    change t (ι (d k n) (d k n)) = _
    rw [← AstraK2.sq,map_pow,hu,zero_pow (by decide)]
  let v := Ideal.Quotient.lift (ideal k n) r
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (show d k n ∈ RingHom.ker r from hd)))
  have hv : v.comp (zeroQ k n) = t := by
    apply AdjoinRoot.ringHom_ext
    · rw [RingHom.comp_assoc,zeroQ_inc];rfl
    · change v (zeroQ k n (u k n)) = t (u k n)
      rw [zeroQ_u,map_zero,hu]
  intro w hw
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change t w = 0
  rw [← hv,RingHom.comp_apply,show zeroQ k n w = 0 from hw,map_zero]

end
end AstraFermat

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraQuadGeom
section
section
open CategoryTheory AlgebraicGeometry MvPolynomial AstraK2 AstraGWX AstraHermite
namespace AstraFermat
noncomputable section

variable (k : Type) [Field k] (n : ℕ)
set_option maxHeartbeats 1500000 in
abbrev b := sm (mk k n)
set_option maxHeartbeats 1500000 in
abbrev b' := sm (zeroQ k n)
set_option maxHeartbeats 1500000 in
abbrev p := sm (ι (d k n))
set_option maxHeartbeats 1500000 in
abbrev p' := sm (ι (u k n))
set_option maxHeartbeats 1500000 in
abbrev a := aC k (Fin n)
set_option maxHeartbeats 1500000 in
abbrev f := b k n ≫ a k n
set_option maxHeartbeats 1500000 in
abbrev q := p k n ≫ a k n
set_option maxHeartbeats 1500000 in
abbrev t := p' k n ≫ q k n
set_option maxHeartbeats 1500000 in
instance : IsClosedImmersion (b k n) := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
set_option maxHeartbeats 1500000 in
instance : IsClosedImmersion (b' k n) := IsClosedImmersion.spec_of_surjective _ (zeroQ_sur k n)
set_option maxHeartbeats 1500000 in
lemma b_range (w : PrimeSpectrum (R k n)) : w ∈ Set.range (b k n).base ↔ d k n ∈ w.asIdeal := by
  change w ∈ Set.range (PrimeSpectrum.comap (mk k n)) ↔ _
  rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective]
  exact kerF k n w.asIdeal
set_option maxHeartbeats 1500000 in
lemma b'_range (w : PrimeSpectrum (Q k n)) : w ∈ Set.range (b' k n).base ↔ u k n ∈ w.asIdeal := by
  change w ∈ Set.range (PrimeSpectrum.comap (zeroQ k n)) ↔ _
  rw [range_comap_of_surjective _ _ (zeroQ_sur k n)]
  exact kerQ k n w.asIdeal
set_option maxHeartbeats 1500000 in
lemma branchComp : b' k n ≫ q k n = f k n := by
  rw [q,← Category.assoc,b',p,← sm_comp,zeroQ_inc]
set_option maxHeartbeats 1500000 in
instance empty : IsEmpty (sp (F k 0)) := by
  constructor
  intro w
  let y : PrimeSpectrum (R k 0) := b k 0 w
  have h := (b_range k 0 y).mp ⟨w,rfl⟩
  have h1 : (1 : R k 0) ∈ y.asIdeal := by simpa [d] using h
  exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
set_option maxHeartbeats 1500000 in
instance cF : HasCompactification (f k n) := by
  have := ftC k (Fin n)
  exact HasCompactification.of_isQuasiAffine _
set_option maxHeartbeats 1500000 in
instance cQ : HasCompactification (q k n) := by
  have := ftC k (Fin n)
  exact HasCompactification.of_isQuasiAffine _
set_option maxHeartbeats 1500000 in
instance cT : HasCompactification (t k n) := by
  have := ftC k (Fin n)
  exact HasCompactification.of_isQuasiAffine _
set_option maxHeartbeats 1500000 in
instance cB : HasCompactification (b' k n ≫ q k n) := by rw [branchComp];infer_instance
set_option maxHeartbeats 1500000 in
abbrev fourI := sm (fourEquiv k n).symm.toRingHom
set_option maxHeartbeats 1500000 in
instance : IsIso (fourI k n) := by
  let e := (fourEquiv k n).symm
  refine ⟨sm e.symm.toRingHom,?_,?_⟩
  · have h : e.toRingHom.comp e.symm.toRingHom = RingHom.id _ :=
      RingHom.ext fun w => e.apply_symm_apply w
    change sm e.toRingHom ≫ _ = _
    rw [← sm_comp,h];exact Spec.map_id _
  · have h : e.symm.toRingHom.comp e.toRingHom = RingHom.id _ :=
      RingHom.ext fun w => e.symm_apply_apply w
    change _ ≫ sm e.toRingHom = _
    rw [← sm_comp,h];exact Spec.map_id _
set_option maxHeartbeats 1500000 in
theorem four_over : fourI k n ≫ t k n = f k (n+1) := by
  change sm (up k n) ≫ sm (ι (u k n)) ≫ sm (ι (d k n)) ≫ sm C = sm (mk k (n+1)) ≫ sm C
  rw [← sm_comp,← sm_comp,← sm_comp,← sm_comp]
  apply congrArg sm
  apply RingHom.ext
  intro w
  change up k n (inc k n (C w)) = mk k (n+1) (C w)
  rw [upInc]
  simp [old]



end
end AstraFermat

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraOrientHom
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite
namespace AstraOrient
noncomputable section

universe gouIAstraOrientHom0u gouIAstraOrientHom0v
noncomputable local instance gouUniqueAstraOrientHomAlias1 (coeff : Type gouIAstraOrientHom0v) [Category.{gouIAstraOrientHom0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIAstraOrientHom0u + 1} coeff] {Xg Yg : Scheme.{gouIAstraOrientHom0u}} (fg : Xg ⟶ Yg) : (R((fg)_*[coeff])).CommShift ℤ :=
  astraRStarShift coeff fg
variable (Λ : Type 1) [CommRing Λ] [Finite Λ] {k : Type} [Field k] [IsAlgClosed k]
    {X : Scheme.{0}} [IsAffine X] {n : ℕ}

set_option maxHeartbeats 1300000 in
theorem ordinary (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (hd : topologicalKrullDim X ≤ (n : WithBot ℕ∞)) (i : ℤ) (hi : (n:ℤ) < i)
    (M : Sheaf X.smallEtaleTopology (ModuleCat.{1} Λ)) :
    Subsingleton ((sing Λ X).obj (𝟙_ _) ⟶ ((sing Λ X).obj M)⟦i⟧) := by
  let B := Spec (.of k)
  let P := CF Λ B (ModuleCat.of Λ Λ)
  let E := (constantSheaf B.smallEtaleTopology (ModuleCat.{1} Λ)).asEquivalence
  have : Projective P := (E.map_projective_iff (ModuleCat.of Λ Λ)).mpr
    (ModuleCat.projective_of_free (Module.Basis.singleton Unit Λ))
  let F := (f)_*[(ModuleCat.{1} Λ)]
  let z := ((sing Λ X).obj M)⟦i⟧
  let u : D((f)^*[(ModuleCat.{1} Λ)]).obj ((sing Λ B).obj P) ≅ (sing Λ X).obj (𝟙_ _) :=
    (((f)^*[(ModuleCat.{1} Λ)]).mapDerivedCategorySingleFunctor 0).app P ≪≫
      (sing Λ X).mapIso ((constantSheafCompUpperStarIso Λ f).app _ ≪≫ (unitConst Λ X).symm)
  let e := (mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{1} Λ) f).homEquiv ((sing Λ B).obj P) z
  let d := DerivedCategory.homSingleEquivOfProjective P 0 (R(F).obj z)
  have hz : IsZero ((DerivedCategory.homologyFunctor _ 0).obj (R(F).obj z)) := by
    let q := (DerivedCategory.homologyFunctor _ 0).mapIso ((R(F).commShiftIso i).app ((sing Λ X).obj M)) ≪≫
      ((DerivedCategory.homologyFunctor _ 0).shiftIso i 0 i (by omega)).app (R(F).obj ((sing Λ X).obj M)) ≪≫
      (DerivedCategory.homologyFunctor _ i).mapIso
        (F.rightDerivedFunctorPlusCompatibility.app ((DerivedCategory.Plus.singleFunctor _ 0).obj M)).symm
    exact IsZero.of_iso (hasUniformDirectImageVanishingLE_of_isAffineHom Λ f f n hd M i hi) q
  refine ⟨fun a b => ?_⟩
  apply (cancel_epi u.hom).mp
  apply e.injective
  apply d.injective
  exact hz.eq_of_tgt _ _
set_option maxHeartbeats 1300000 in
theorem openOrdinary (j : X ⟶ aff k (Fin n)) [IsOpenImmersion j]
    (i : ℤ) (hi : (n:ℤ) < i) (M : Sheaf (aff k (Fin n)).smallEtaleTopology (ModuleCat.{1} Λ)) :
    Subsingleton ((sing Λ _).obj ((j)_!open[(ModuleCat.{1} Λ)].obj (𝟙_ _)) ⟶ ((sing Λ _).obj M)⟦i⟧) := by
  have := AstraGWX.ftC k (Fin n)
  let F := (j)_!open[(ModuleCat.{1} Λ)]
  let G := (j)^*[(ModuleCat.{1} Λ)]
  let u := (F.mapDerivedCategorySingleFunctor 0).app (𝟙_ _)
  let e := (openImmersionLowerShriekUpperStarAdjunction (ModuleCat.{1} Λ) j).mapDerivedCategoryAdjunction.homEquiv
    ((sing Λ X).obj (𝟙_ _)) (((sing Λ _).obj M)⟦i⟧)
  let v := (D(G).commShiftIso i).app ((sing Λ _).obj M) ≪≫
    (shiftFunctor _ i).mapIso ((G.mapDerivedCategorySingleFunctor 0).app M)
  have := ordinary Λ (j ≫ aC k (Fin n)) (n:=n)
    (j.topologicalKrullDim_le_of_etale.trans (dimV k n).le) i hi (G.obj M)
  refine ⟨fun a b => ?_⟩
  apply (cancel_epi u.hom).mp
  apply e.injective
  apply (cancel_mono v.hom).mp
  exact this.elim _ _

end
end AstraOrient

end
end
