import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.AlgebraicGeometry.Restrict
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProjectiveSpace
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.Ring

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraForm
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace AstraClean
noncomputable section
def val {Y : Scheme} {R : Type} [CommRing R] (f : Y ⟶ Spec (.of R)) : R →+* Γ(Y,⊤) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom
def Form {k K I : Type} [Field k] [Field K] [Algebra k K] [Fintype I] 
    (u : I → K) (i : I) {Y : Scheme} (p : Y ⟶ Spec (.of (MvPolynomial (Fin 1) k))) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (ρ : k →+* R) (z : I → R)
      (a : Y ⟶ Spec (.of R)) (e : Y ⟶ Spec (.of K)),
    z i = 1 ∧ LocallyOfFiniteType (Spec.map (CommRingCat.ofHom ρ)) ∧
    IsPullback a e (Spec.map (CommRingCat.ofHom ρ)) (Spec.map (CommRingCat.ofHom (algebraMap k K))) ∧
    p ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C (σ:=Fin 1))) = a ≫ Spec.map (CommRingCat.ofHom ρ) ∧
    val p (MvPolynomial.X 0) = ∑ j, val a (z j) * val e (u j)

end
end AstraClean

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraElim
section
section
open MvPolynomial
namespace AstraElim
noncomputable section

variable {A B R : Type} [CommRing A] [CommRing B] [CommRing R] {s : ℕ}
    (P : Fin (s+1) → A) (i : Fin (s+1))
set_option maxHeartbeats 750000 in
abbrev M := MvPolynomial (Fin (s+1)) A
set_option maxHeartbeats 750000 in
def eqn : M (s:=s) (A:=A) := ∑ j, C (P j) * X j - 1
set_option maxHeartbeats 750000 in
abbrev I := Ideal.span ({eqn P} : Set (MvPolynomial (Fin (s+1)) A))
set_option maxHeartbeats 750000 in
abbrev S := MvPolynomial (Fin (s+1)) A ⧸ I P
set_option maxHeartbeats 750000 in
abbrev mk := Ideal.Quotient.mk (I P)
set_option maxHeartbeats 750000 in
abbrev ι := (mk P).comp C
set_option maxHeartbeats 750000 in
abbrev y (j : Fin (s+1)) := mk P (X j)
set_option maxHeartbeats 750000 in
lemma relation : ∑ j, ι P (P j) * y P j = 1 := by
  have e : mk P (eqn P) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr <| Ideal.subset_span (Set.mem_singleton _)
  simpa only [eqn, map_sub, map_sum, map_mul, map_one, sub_eq_zero, ι, RingHom.comp_apply, y] using e
variable (φ : A →+* B) (h : IsUnit (φ (P i)))

set_option maxHeartbeats 750000 in
def coord : Fin (s+1) → (MvPolynomial (Fin s) B) :=
  i.insertNth (C (↑(h.unit⁻¹) : B) * (1 - ∑ j : Fin s, C (φ (P (i.succAbove j))) * X j)) X
set_option maxHeartbeats 750000 in
@[simp] lemma free (j : Fin s) : coord P i φ h (i.succAbove j) = X j := by
  simp [coord]
set_option maxHeartbeats 750000 in
lemma solved : ∑ j, C (φ (P j)) * coord P i φ h j = 1 := by
  rw [Fin.sum_univ_succAbove _ i]
  simp only [free, coord, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rw [←mul_assoc, ← map_mul, h.mul_val_inv, map_one, one_mul, sub_add_cancel]
set_option maxHeartbeats 750000 in
def rep : S P →+* (MvPolynomial (Fin s) B) :=
  Ideal.Quotient.lift (I P) (eval₂Hom (C.comp φ) (coord P i φ h)) (by
    intro z hz
    obtain ⟨w,rfl⟩ := Ideal.mem_span_singleton.mp hz
    rw [map_mul]
    have e : eval₂Hom (C.comp φ) (coord P i φ h) (eqn P) = 0 := by
      simp only [eqn,map_sub,map_sum,map_mul,map_one,eval₂Hom_C,eval₂Hom_X',RingHom.comp_apply,
        solved P i φ h,sub_self]
    rw [e,zero_mul])
set_option maxHeartbeats 750000 in
@[simp] lemma repι (a : A) : rep P i φ h (ι P a) = C (φ a) := by
  exact eval₂Hom_C _ _ _
set_option maxHeartbeats 750000 in
@[simp] lemma repy (j : Fin s) : rep P i φ h (y P (i.succAbove j)) = X j := by
  change eval₂Hom (C.comp φ) (coord P i φ h) (X (i.succAbove j)) = _
  rw [eval₂Hom_X',free]
set_option maxHeartbeats 750000 in
theorem unique (f g : S P →+* R)
    (he : ∀ a, f (ι P a) = g (ι P a)) (hu : IsUnit (f (ι P (P i))))
    (hy : ∀ j, f (y P (i.succAbove j)) = g (y P (i.succAbove j))) : f = g := by
  have v (u : S P →+* R) : ∑ j, u (ι P (P j)) * u (y P j) = 1 := by
    simpa only [map_sum,map_mul,map_one] using congrArg u (relation P)
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · exact he
  · intro j
    change f (y P j) = g (y P j)
    induction j using i.succAboveCases
    · apply hu.mul_right_inj.mp
      have a := v f
      have b := v g
      rw [Fin.sum_univ_succAbove _ i] at a b
      simp only [←he,←hy] at b
      exact add_right_cancel (a.trans b.symm)
    · exact hy _


end
end AstraElim

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraElimPush
section
section
open CategoryTheory CategoryTheory.Limits MvPolynomial
namespace AstraElim
noncomputable section

variable {A B : Type} [CommRing A] [CommRing B] {s : ℕ}
    (P : Fin (s+1) → A) (i : Fin (s+1)) (φ : A →+* B) (h : IsUnit (φ (P i)))
set_option maxHeartbeats 900000 in
theorem push :
    IsPushout (CommRingCat.ofHom φ)
      (CommRingCat.ofHom (ι P))
      (CommRingCat.ofHom (C : B →+* MvPolynomial (Fin s) B))
      (CommRingCat.ofHom (rep P i φ h)) := by
  refine ⟨⟨?_⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun t => CommRingCat.ofHom (eval₂Hom t.inl.hom
      (fun j => t.inr.hom (y P (i.succAbove j))))) ?_ ?_ ?_⟩⟩
  · apply CommRingCat.hom_ext
    apply RingHom.ext; intro a
    exact (repι P i φ h a).symm
  · intro t
    apply CommRingCat.hom_ext
    apply RingHom.ext; intro a
    exact eval₂Hom_C _ _ _
  · intro t
    apply CommRingCat.hom_ext
    apply unique P i
    · intro a
      change eval₂Hom t.inl.hom _ (rep P i φ h (ι P a)) = _
      rw [repι,eval₂Hom_C]
      exact congrArg (fun f => CommRingCat.Hom.hom f a) t.condition
    · change IsUnit (eval₂Hom t.inl.hom _ (rep P i φ h (ι P (P i))))
      rw [repι,eval₂Hom_C]
      exact h.map t.inl.hom
    · intro j
      change eval₂Hom t.inl.hom _ (rep P i φ h (y P (i.succAbove j))) = _
      rw [repy,eval₂Hom_X']
  · intro t m h₁ h₂
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro a
      change m.hom (C a) = eval₂Hom t.inl.hom _ (C a)
      rw [eval₂Hom_C]
      exact congrArg (fun f => CommRingCat.Hom.hom f a) h₁
    · intro j
      change m.hom (X j) = eval₂Hom t.inl.hom _ (X j)
      rw [eval₂Hom_X']
      have e := congrArg (fun f => CommRingCat.Hom.hom f (y P (i.succAbove j))) h₂
      change m.hom (rep P i φ h (y P (i.succAbove j))) = _ at e
      rw [repy] at e
      exact e

end
end AstraElim

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraCylinder
section
section
open CategoryTheory CategoryTheory.Limits MvPolynomial
namespace AstraClean
noncomputable section


variable {I k R V : Type} [Fintype I] [DecidableEq I] [CommRing k] [CommRing R] [CommRing V]
    (ρ : k →+* R) (z : I → R) (i : I)
set_option maxHeartbeats 1150000 in
abbrev J := {j : I // j ≠ i}
set_option maxHeartbeats 1150000 in
abbrev B := MvPolynomial (J i) R
set_option maxHeartbeats 1150000 in
abbrev right := (rename (Subtype.val : J i → I) (R:=R)).toRingHom
set_option maxHeartbeats 1150000 in
def coord := ∑ j, C (z j) * X j
set_option maxHeartbeats 1150000 in
abbrev left : MvPolynomial (Fin 1) k →+* MvPolynomial I R :=
  eval₂Hom (C.comp ρ) (fun _ => coord z)
set_option maxHeartbeats 1150000 in
abbrev entry := (C (σ:=J i)).comp ρ
set_option maxHeartbeats 1150000 in
def rest : B (R:=R) i := ∑ j, C (z j.1) * X j
set_option maxHeartbeats 1150000 in
def extract (l : MvPolynomial (Fin 1) k →+* V) (r : B (R:=R) i →+* V) (j : I) : V :=
  if h : j = i then l (X 0) - r (rest z i) else r (X ⟨j,h⟩)
set_option maxHeartbeats 1150000 in
abbrev desc (l : MvPolynomial (Fin 1) k →+* V) (r : B (R:=R) i →+* V) :=
  eval₂Hom (r.comp C) (extract z i l r)
set_option maxHeartbeats 1150000 in
lemma split (hi : z i = 1) :
    coord z = X i + right (R:=R) i (rest z i) := by
  classical
  rw [coord,← Finset.add_sum_erase _ _ (Finset.mem_univ i),hi,map_one,one_mul]
  congr 1
  simp only [rest,right,map_sum,map_mul]
  symm
  apply Finset.sum_bij (fun j _ => j.1)
  · exact fun j _ => Finset.mem_erase.mpr ⟨j.2,Finset.mem_univ _⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · exact fun j h => ⟨⟨j,(Finset.mem_erase.mp h).1⟩, Finset.mem_univ _, rfl⟩
  · intro j _; change rename Subtype.val (C (z j.1)) * rename Subtype.val (X j) = _; rw [rename_C,rename_X]
set_option maxHeartbeats 1150000 in
lemma desc_right (l : MvPolynomial (Fin 1) k →+* V) (r : B (R:=R) i →+* V) :
    (desc z i l r).comp (right i) = r := by
  apply MvPolynomial.ringHom_ext
  · intro a; simp [desc,right]
  · intro j; simp [desc,right,extract,j.2]
set_option maxHeartbeats 4000000 in
theorem cylinder (hi : z i = 1) :
    IsPushout (CommRingCat.ofHom (C : k →+* MvPolynomial (Fin 1) k))
      (CommRingCat.ofHom (entry ρ i)) (CommRingCat.ofHom (left ρ z))
      (CommRingCat.ofHom (right (R:=R) i)) := by
  refine ⟨⟨?_⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun t => CommRingCat.ofHom (desc z i t.inl.hom t.inr.hom)) ?_ ?_ ?_⟩⟩
  · apply CommRingCat.hom_ext; apply RingHom.ext; intro a
    change left ρ z (C a) = right i (entry ρ i a)
    simp [left,right,entry]
  · intro t
    let l := t.inl.hom
    let r := t.inr.hom
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro a
      change desc z i l r (left ρ z (C a)) = l (C a)
      simp only [left,eval₂Hom_C,RingHom.comp_apply,desc]
      exact (congrArg (fun f => CommRingCat.Hom.hom f a) t.condition).symm
    · intro j
      change desc z i l r (left ρ z (X j)) = l (X j)
      rw [Subsingleton.elim j 0]
      change desc z i l r (eval₂Hom _ _ (X 0)) = _
      rw [eval₂Hom_X',split z i hi,map_add,← RingHom.comp_apply,desc_right]
      simp [desc,extract]
  · intro t
    exact CommRingCat.hom_ext (desc_right z i _ _)
  · intro t m h₁ h₂
    have er (a : B (R:=R) i) : m.hom (right i a) = t.inr.hom a :=
      congrArg (fun f => CommRingCat.Hom.hom f a) h₂
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro a
      simpa [right,desc] using er (C a)
    · intro j
      by_cases h : j=i
      · subst j
        have e := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h₁)
          (X 0 : MvPolynomial (Fin 1) k)
        change m.hom (left ρ z (X 0)) = t.inl.hom (X 0) at e
        rw [left,eval₂Hom_X',split z i hi,map_add,er] at e
        change m.hom (X i) = desc z i t.inl.hom t.inr.hom (X i)
        simp [desc,extract,←e]
      · change m.hom (X j) = desc z i t.inl.hom t.inr.hom (X j)
        simpa [desc,right,extract,h] using er (X ⟨j,h⟩)

end
end AstraClean

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraElimOpen
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace AstraElim
noncomputable section

set_option maxHeartbeats 770000 in
abbrev sp (A : Type) [CommRing A] := Spec (.of A)
set_option maxHeartbeats 770000 in
abbrev sm {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) :=
  Spec.map (CommRingCat.ofHom φ)
variable {A : Type} [CommRing A] {s : ℕ} (P : Fin (s+1) → A) (U : (sp A).Opens)
set_option maxHeartbeats 770000 in
def cut : Prop := ∀ x : PrimeSpectrum A, x ∈ U ↔ ∃ i, P i ∉ x.asIdeal
variable (h : cut P U)
include h in
set_option maxHeartbeats 770000 in
lemma land : Set.range (sm (ι P)) ⊆ Set.range U.ι := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨x,rfl⟩
  apply (h _).mpr
  by_contra! t
  change ∀ i, ι P (P i) ∈ (x : PrimeSpectrum (S P)).asIdeal at t
  have m : (1:S P) ∈ (x : PrimeSpectrum (S P)).asIdeal := by
    rw [←relation P]
    exact Submodule.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (t j)
  exact (x : PrimeSpectrum (S P)).isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr m)
set_option maxHeartbeats 770000 in
def proj : sp (S P) ⟶ (U : Scheme) := IsOpenImmersion.lift U.ι (sm (ι P)) (land P U h)
set_option maxHeartbeats 770000 in
lemma proj_fac : proj P U h ≫ U.ι = sm (ι P) := IsOpenImmersion.lift_fac _ _ _
set_option maxHeartbeats 770000 in
lemma proj_fac_assoc {Z : Scheme} (g : sp A ⟶ Z) :
    proj P U h ≫ U.ι ≫ g = sm (ι P) ≫ g := by
  rw [← Category.assoc, proj_fac]
variable (i : Fin (s+1))
set_option maxHeartbeats 770000 in
abbrev loc := algebraMap A (Localization.Away (P i))
set_option maxHeartbeats 770000 in
lemma rangeLoc : Set.range (sm (loc P i)) = {x : PrimeSpectrum A | P i ∉ x.asIdeal} :=
  PrimeSpectrum.localization_away_comap_range (Localization.Away (P i)) (P i)
include h in
set_option maxHeartbeats 770000 in
lemma lands : Set.range (sm (loc P i)) ⊆ Set.range U.ι := by
  rw [Scheme.Opens.range_ι,rangeLoc]
  exact fun x hx => (h x).mpr ⟨i,hx⟩
set_option maxHeartbeats 770000 in
def localize : sp (Localization.Away (P i)) ⟶ (U : Scheme) :=
  IsOpenImmersion.lift U.ι (sm (loc P i)) (lands P U h i)
set_option maxHeartbeats 770000 in
lemma loc_fac : localize P U h i ≫ U.ι = sm (loc P i) := IsOpenImmersion.lift_fac _ _ _
set_option maxHeartbeats 770000 in
lemma loc_fac_assoc {Z : Scheme} (g : sp A ⟶ Z) :
    localize P U h i ≫ U.ι ≫ g = sm (loc P i) ≫ g := by
  rw [← Category.assoc, loc_fac]
set_option maxHeartbeats 770000 in
instance : IsOpenImmersion (localize P U h i) := by
  have : IsOpenImmersion (localize P U h i ≫ U.ι) := by rw [loc_fac]; infer_instance
  exact IsOpenImmersion.of_comp _ U.ι
set_option maxHeartbeats 770000 in
theorem covers (x : (U : Scheme)) : ∃ i, x ∈ (localize P U h i).opensRange := by
  obtain ⟨i,hi⟩ := (h (U.ι x)).mp x.property
  have t : U.ι x ∈ Set.range (sm (loc P i)) := by rw [rangeLoc]; exact hi
  rw [←loc_fac P U h i] at t
  obtain ⟨u,hu⟩ := t
  exact ⟨i, u,U.ι.isOpenEmbedding.injective hu⟩


end
end AstraElim

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraQuarticChart
section
section
open CategoryTheory AlgebraicGeometry MvPolynomial
namespace AstraQuarticPencil
noncomputable section


noncomputable local instance (σg Rg : Type*) [CommSemiring Rg] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule σg Rg) :=
  MvPolynomial.gradedAlgebra
variable {σ : Type} [DecidableEq σ] (A : Type) [CommRing A] (i : σ)
set_option maxHeartbeats 1100000 in
abbrev CP := MvPolynomial {j : σ // j ≠ i} A
set_option maxHeartbeats 1100000 in
abbrev S (A : Type) [CommRing A] := Spec (.of A)
set_option maxHeartbeats 1100000 in
def chart : S (CP A i) ⟶ Proj (homogeneousSubmodule σ A) :=
  Spec.map (CommRingCat.ofHom (homogeneousLocalizationAwayXEquiv A i).toRingHom) ≫
    Proj.awayι (homogeneousSubmodule σ A) (X i) (X_mem_homogeneousSubmodule_one A i) one_pos
set_option maxHeartbeats 1100000 in
instance : IsOpenImmersion (chart A i) := by
  have : IsIso (Spec.map (CommRingCat.ofHom (homogeneousLocalizationAwayXEquiv A i).toRingHom)) :=
    (Scheme.Spec.mapIso (homogeneousLocalizationAwayXEquiv A i).toRingEquiv.toCommRingCatIso.op).isIso_hom
  unfold chart
  exact IsOpenImmersion.comp _ _
set_option maxHeartbeats 1100000 in
lemma over :
    chart A i ≫ Proj.projectiveSpaceOverAffineToSpec σ A =
      Spec.map (CommRingCat.ofHom (C : A →+* CP A i)) := by
  change (Spec.map (CommRingCat.ofHom (homogeneousLocalizationAwayXEquiv A i).toRingHom) ≫
    Proj.awayι (homogeneousSubmodule σ A) (X i) (X_mem_homogeneousSubmodule_one A i) one_pos) ≫
    (Proj.toSpecZero (homogeneousSubmodule σ A) ≫
      Spec.map (CommRingCat.ofHom (homogeneousSubmoduleZeroEquiv σ A).toRingHom)) = _
  rw [Category.assoc,Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext; intro r
  exact homogeneousLocalizationAwayXEquiv_algebraMap A i r
set_option maxHeartbeats 1100000 in
lemma pre {d : ℕ} (g : MvPolynomial σ A) (hg : g.IsHomogeneous d) (hd : 0 < d) :
    chart A i ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule σ A) g =
      PrimeSpectrum.basicOpen (dehomogenizeX A i g) := by
  rw [chart,Scheme.Hom.comp_preimage,Proj.awayι_preimage_basicOpen _
    (X_mem_homogeneousSubmodule_one A i) one_pos hg hd]
  ext1
  ext x
  let x' : PrimeSpectrum (CP A i) := x
  change (homogeneousLocalizationAwayXEquiv A i
      (HomogeneousLocalization.Away.isLocalizationElem (X_mem_homogeneousSubmodule_one A i) hg))
    ∉ x'.asIdeal ↔ x' ∈ PrimeSpectrum.basicOpen (dehomogenizeX A i g)
  rw [HomogeneousLocalization.Away.isLocalizationElem,
    homogeneousLocalizationAwayXEquiv_awayMk, pow_one]
  rfl
  exact hg
set_option maxHeartbeats 1100000 in
lemma chartRange : (chart A i).opensRange = Proj.basicOpen (homogeneousSubmodule σ A) (X i) := by
  have : IsIso (Spec.map (CommRingCat.ofHom (homogeneousLocalizationAwayXEquiv A i).toRingHom)) :=
    (Scheme.Spec.mapIso (homogeneousLocalizationAwayXEquiv A i).toRingEquiv.toCommRingCatIso.op).isIso_hom
  exact (Scheme.Hom.opensRange_comp_of_isIso (Spec.map (CommRingCat.ofHom
    (homogeneousLocalizationAwayXEquiv A i).toRingHom)) (Proj.awayι _ _
    (X_mem_homogeneousSubmodule_one A i) one_pos)).trans (Proj.opensRange_awayι ..)
set_option maxHeartbeats 1100000 in
lemma cover (x : Proj (homogeneousSubmodule σ A)) : ∃ i : σ, x ∈ Set.range (chart A i) := by
  have h := Proj.iSup_basicOpen_eq_top' (homogeneousSubmodule σ A)
    MvPolynomial.X (fun i ↦ ⟨1, MvPolynomial.isHomogeneous_X _ i⟩)
    (MvPolynomial.adjoin_range_X_eq_top σ _)
  have hx : x ∈ (⊤ : (Proj (homogeneousSubmodule σ A)).Opens) := trivial
  rw [← h,TopologicalSpace.Opens.mem_iSup] at hx
  obtain ⟨j,hj⟩ := hx
  refine ⟨j,?_⟩
  change x ∈ (chart A j).opensRange
  rwa [chartRange]


end
end AstraQuarticPencil

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraHyperForm
section
section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial AstraElim AstraQuarticPencil
namespace AstraHyper
noncomputable section


variable {I k K R W : Type} [DecidableEq I] [Fintype I] [Field k] [Field K]
  [Algebra k K] [CommRing R] [CommRing W] {Y T : Scheme.{0}}
set_option maxHeartbeats 550000 in
lemma valComp (f : Y ⟶ sp W) (e : R →+* W) (z : R) :
    AstraClean.val (f ≫ sm e) z = AstraClean.val f (e z) := by
  unfold AstraClean.val sm
  rw [Scheme.Hom.comp_appTop,←Category.assoc,←Scheme.ΓSpecIso_inv_naturality]
  rfl
set_option maxHeartbeats 550000 in
def lin (u : I → K) : MvPolynomial I K := ∑ j, C (u j) * X j
set_option maxHeartbeats 550000 in
lemma homog (u : I → K) : (lin u).IsHomogeneous 1 := by
  unfold lin
  apply MvPolynomial.IsHomogeneous.sum
  exact fun j _ => (isHomogeneous_X K j).C_mul (u j)
set_option maxHeartbeats 550000 in
abbrev z (i j : I) : CP k i := dehomogenizeX k i (X j)
omit [Fintype I] in
set_option maxHeartbeats 550000 in
lemma zmap (i j : I) : map (algebraMap k K) (z i j) = z (k:=K) i j := by
  by_cases h : j = i
  · simp [h,z]
  · simp [z,dehomogenizeX_X_of_ne _ _ h]
set_option maxHeartbeats 550000 in
def param (k : Type) [Field k] [Algebra k K] (u : I → K) (i : I) :
    MvPolynomial (Fin 1) k →+* CP K i :=
  eval₂Hom (C.comp (algebraMap k K)) (fun _ => dehomogenizeX K i (lin u))
set_option maxHeartbeats 550000 in
lemma param_X (u : I → K) (i : I) :
    param k u i (X 0) = ∑ j, z (k:=K) i j * C (u j) := by
  rw [param,eval₂Hom_X',lin,map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul,mul_comm];simp [z,dehomogenizeX]
set_option maxHeartbeats 550000 in
lemma param_C (u : I → K) (i : I) :
    sm (param k u i) ≫ sm C = sm (C : K →+* CP K i) ≫ sm (algebraMap k K) := by
  have h : (param k u i).comp C = C.comp (algebraMap k K) := RingHom.ext fun t => eval₂Hom_C _ _ _
  rw [sm,sm,sm,sm,←Spec.map_comp,←Spec.map_comp,←CommRingCat.ofHom_comp,←CommRingCat.ofHom_comp,h]
set_option maxHeartbeats 550000 in
theorem chartForm (u : I → K) (i : I) (d : T ⟶ sp (CP k i)) [IsAffine T]
    [LocallyOfFiniteType (d ≫ sm C)] (c : Y ⟶ sp (CP K i)) (g : Y ⟶ T)
    (he : g ≫ d = c ≫ sm (map (algebraMap k K)))
    (sq : IsPullback g (c ≫ sm C) (d ≫ sm C) (sm (algebraMap k K))) :
    AstraClean.Form u i (c ≫ sm (param k u i)) := by
  obtain ⟨r,hr⟩ := Spec.map_surjective (T.isoSpec.inv ≫ d)
  let ρ : k →+* Γ(T,⊤) := r.hom.comp C
  have hρ : Spec.map (CommRingCat.ofHom ρ) = T.isoSpec.inv ≫ d ≫ sm C := by
    unfold ρ
    rw [CommRingCat.ofHom_comp,Spec.map_comp]
    change Spec.map r ≫ _ = _
    rw [hr,Category.assoc]
  refine ⟨Γ(T,⊤),inferInstance,ρ,fun j => r.hom (z i j),g ≫ T.isoSpec.hom,c ≫ sm C,
    ?_,?_,?_,?_,?_⟩
  · simp [z]
  · rw [hρ];infer_instance
  · exact sq.of_iso (Iso.refl _) T.isoSpec (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp [hρ]) (by simp)
  · rw [Category.assoc,param_C,←Category.assoc,sq.w.symm,hρ,Category.assoc,Iso.hom_inv_id_assoc]
  · rw [valComp,param_X,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul,←zmap (k:=k),←valComp,←valComp,←he,←valComp _ r.hom]
    change AstraClean.val _ _ * _ = AstraClean.val (_ ≫ Spec.map r) _ * _
    rw [hr,Category.assoc,Iso.hom_inv_id_assoc]

end
end AstraHyper

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraStockHyperProj
section
section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial AstraElim
namespace AstraHyper
noncomputable section
open HomogeneousIdeal HomogeneousLocalization
noncomputable local instance (σg Rg : Type*) [CommSemiring Rg] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule σg Rg) :=
  MvPolynomial.gradedAlgebra


variable {I k K : Type} [Field k] [Field K] (a : k →+* K)
set_option maxHeartbeats 500000 in
lemma pushVar (J : Type) : IsPushout (CommRingCat.ofHom a)
    (CommRingCat.ofHom (C : k →+* MvPolynomial J k))
    (CommRingCat.ofHom (C : K →+* MvPolynomial J K)) (CommRingCat.ofHom (map a)) := by
  refine ⟨⟨?_⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun t => CommRingCat.ofHom (eval₂Hom t.inl.hom (fun j => t.inr.hom (X j)))) ?_ ?_ ?_⟩⟩
  · apply CommRingCat.hom_ext; exact RingHom.ext fun z => (map_C a z).symm
  · intro t;apply CommRingCat.hom_ext; apply RingHom.ext;intro z; exact eval₂Hom_C _ _ _
  · intro t;apply CommRingCat.hom_ext
    change (eval₂Hom t.inl.hom (fun j => t.inr.hom (X j))).comp (map a) = t.inr.hom
    apply MvPolynomial.ringHom_ext
    · intro z;rw [RingHom.comp_apply,map_C,eval₂Hom_C]
      exact congrArg (fun f => CommRingCat.Hom.hom f z) t.condition
    · intro j;rw [RingHom.comp_apply,map_X,eval₂Hom_X']
  · intro t l hl hr;apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro z;exact (congrArg (fun f => CommRingCat.Hom.hom f z) hl).trans (eval₂Hom_C _ _ _).symm
    · intro j
      have h := congrArg (fun f => CommRingCat.Hom.hom f (X j)) hr
      change l.hom (map a (X j)) = _ at h
      rw [map_X] at h
      exact h.trans (eval₂Hom_X' t.inl.hom (fun j => t.inr.hom (X j)) j).symm

set_option maxHeartbeats 500000 in
abbrev A (I k : Type) [Field k] := homogeneousSubmodule I k
set_option maxHeartbeats 500000 in
def grade (I : Type) : A I k →+*ᵍ A I K where
  __ := map a
  map_mem := fun h => MvPolynomial.IsHomogeneous.map (f:=a) h
set_option maxHeartbeats 500000 in
lemma grX (i : I) : grade a I (X i) = X i := map_X _ _
set_option maxHeartbeats 500000 in
lemma irr (I : Type) : irrelevant (A I K) ≤ (irrelevant (A I k)).map (grade a I) := by
  unfold A
  rw [← toIdeal_le_toIdeal_iff,HomogeneousIdeal.toIdeal_map,
    toIdeal_irrelevant_homogeneousSubmodule,toIdeal_irrelevant_homogeneousSubmodule]
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw [←grX a i]
  exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self _))
set_option maxHeartbeats 500000 in
abbrev pmap (I : Type) := Proj.map (grade a I) (irr a I)
set_option maxHeartbeats 500000 in
abbrev toBase (I k : Type) [Field k] := Proj.projectiveSpaceOverAffineToSpec I k
variable [DecidableEq I] (i : I)
set_option maxHeartbeats 500000 in
lemma variant (f : MvPolynomial I K) (h : f ∈ A I K 1) (he : f = X i) :
    ∃ e : Away (A I K) f →+* AstraQuarticPencil.CP K i,
      sm e ≫ Proj.awayι _ _ h one_pos = AstraQuarticPencil.chart K i ∧
      ∀ (n : ℕ) (b : MvPolynomial I K) (hb : b ∈ A I K (n • 1)),
      e (Away.mk _ h n b hb) = dehomogenizeX K i b := by
  subst f
  exact ⟨(homogeneousLocalizationAwayXEquiv K i).toRingHom,rfl,homogeneousLocalizationAwayXEquiv_awayMk K i⟩
set_option maxHeartbeats 500000 in
lemma dehom :
    (dehomogenizeX K i).toRingHom.comp (map a) =
      (map a).comp (dehomogenizeX k i).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro z;simp [dehomogenizeX]
  · intro j; by_cases h : j = i
    · simp [h]
    simp [dehomogenizeX_X_of_ne _ _ h]
set_option maxHeartbeats 500000 in
lemma chartComp : AstraQuarticPencil.chart K i ≫ pmap a I =
    sm (map a) ≫ AstraQuarticPencil.chart k i := by
  have h := X_mem_homogeneousSubmodule_one k i
  obtain ⟨e,he,H⟩ := variant i _ ((grade a I).map_mem h) (grX a i)
  have eq : e.comp (Away.map (grade a I) (X i)) =
      (map a).comp (homogeneousLocalizationAwayXEquiv k i).toRingHom := by
    apply RingHom.ext;intro x
    obtain ⟨n,b,hb,rfl⟩ := Away.mk_surjective _ h x
    erw [RingHom.comp_apply,Away.map_mk (grade a I) (X i) h n b hb,H,RingHom.comp_apply]
    change _ = map a (homogeneousLocalizationAwayXEquiv k i _)
    rw [homogeneousLocalizationAwayXEquiv_awayMk]
    exact DFunLike.congr_fun (dehom a i) b
  erw [← he, Category.assoc, pmap, Proj.awayι_comp_map (grade a I) (irr a I) one_pos (X i) h]
  rw [AstraQuarticPencil.chart, ← Category.assoc]
  conv_rhs => rw [← Category.assoc]
  erw [sm,sm,← Spec.map_comp,← Spec.map_comp,← CommRingCat.ofHom_comp,eq,CommRingCat.ofHom_comp]
set_option maxHeartbeats 500000 in
lemma chartPb : IsPullback (AstraQuarticPencil.chart K i) (sm (map a))
    (pmap a I) (AstraQuarticPencil.chart k i) := by
  refine (IsOpenImmersion.isPullback _ _ _ _ (chartComp a i) ?_).flip
  rw [AstraQuarticPencil.chartRange,AstraQuarticPencil.chartRange,pmap,Proj.map_preimage_basicOpen,grX]
set_option maxHeartbeats 500000 in
theorem projPb (I : Type) [DecidableEq I] : IsPullback (pmap a I) (toBase I K)
    (toBase I k) (sm a) := by
  let 𝒰 : (Proj (A I k)).OpenCover := Scheme.Cover.mkOfCovers I _ (AstraQuarticPencil.chart k)
    (AstraQuarticPencil.cover k)
  letI : DecidableEq 𝒰.I₀ := by
    change DecidableEq I
    infer_instance
  refine Scheme.isPullback_of_openCover_of_isPullback _ _ _ _ 𝒰 _
    (AstraQuarticPencil.chart K) (fun _ => sm (map a)) (chartPb a) ?_
  intro j
  change IsPullback (sm (map a)) (AstraQuarticPencil.chart K j ≫ toBase I K)
    (AstraQuarticPencil.chart k j ≫ toBase I k) (sm a)
  erw [toBase,toBase,AstraQuarticPencil.over K (show I from j),AstraQuarticPencil.over k (show I from j)]
  exact (isPullback_SpecMap_of_isPushout _ _ _ _ (pushVar a {i : I // i ≠ j})).flip

end
end AstraHyper

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraScalarCompact
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace AstraClean

variable {P P' X Y X' Z S S' : Scheme.{0}}
set_option maxHeartbeats 1050000 in
theorem preimageRange {f : X ⟶ S} {g : Y ⟶ S} {a : Z ⟶ X} {b : Z ⟶ Y}
    (sq : IsPullback a b f g) : Set.range b = g ⁻¹' Set.range f := by
  rw [← Scheme.Pullback.range_snd,← sq.isoPullback_hom_snd]
  change Set.range (_ ∘ sq.isoPullback.hom) = _
  have hs : Function.Surjective sq.isoPullback.hom := by
    intro x; exact ⟨sq.isoPullback.inv x,show (sq.isoPullback.inv ≫ sq.isoPullback.hom) x = x by rw [Iso.inv_hom_id];rfl⟩
  rw [Set.range_comp,Set.range_eq_univ.mpr hs,Set.image_univ];rfl
set_option maxHeartbeats 1050000 in
theorem scalarCompact {a : P ⟶ S} {a' : P' ⟶ S'} {p : P' ⟶ P} {e : S' ⟶ S}
    (sq : IsPullback p a' a e)
    (i : Y ⟶ P) [IsClosedImmersion i] (v : X ⟶ Y) [IsOpenImmersion v]
    (b : Z ⟶ Y) [IsClosedImmersion b] (hr : Set.range b = (Set.range v)ᶜ)
    {c : X' ⟶ X} {x' : X' ⟶ S'} (s : IsPullback c x' (v ≫ i ≫ a) e)
    (w : X' ⟶ P') (wc : w ≫ p = c ≫ v ≫ i) (wa : w ≫ a' = x') :
    ∃ (j : pullback (i ≫ a) e ⟶ P') (v' : X' ⟶ pullback (i ≫ a) e)
      (Z' : Scheme) (b' : Z' ⟶ pullback (i ≫ a) e) (c' : Z' ⟶ Z), 
      IsClosedImmersion j ∧ IsOpenImmersion v' ∧ IsClosedImmersion b' ∧
      IsPullback (pullback.fst (i ≫ a) e) j i p ∧ IsPullback c' (b' ≫ j) (b ≫ i) p ∧ 
      Set.range b' = (Set.range v')ᶜ ∧ v' ≫ j = w ∧ v' ≫ pullback.snd (i ≫ a) e = x' := by
  let t := IsPullback.of_hasPullback (i ≫ a) e
  let d := pullback.fst (i ≫ a) e
  let y := pullback.snd (i ≫ a) e
  let j := sq.lift (d ≫ i) y (by rw [Category.assoc];exact t.w)
  have jp : j ≫ p = d ≫ i := sq.lift_fst ..
  have ja : j ≫ a' = y := sq.lift_snd ..
  have tj : IsPullback d j i p := IsPullback.of_bot (by rw [ja];exact t) jp.symm sq
  let v' := t.lift (c ≫ v) x' (by rw [Category.assoc,s.w])
  have vd : v' ≫ d = c ≫ v := t.lift_fst ..
  have vy : v' ≫ y = x' := t.lift_snd ..
  have tv : IsPullback c v' v d := IsPullback.of_bot (by rw [vy]; exact s) vd.symm t
  have hv' : IsOpenImmersion v' := MorphismProperty.of_isPullback tv (inferInstance : IsOpenImmersion v)
  have hj : IsClosedImmersion j := MorphismProperty.of_isPullback tj (inferInstance : IsClosedImmersion i)
  have h' := IsPullback.of_hasPullback b d
  refine ⟨j,v',pullback b d,pullback.snd b d,pullback.fst b d,hj,hv',inferInstance,tj,h'.paste_vert tj,?_,?_,vy⟩
  · rw [preimageRange h',preimageRange tv,hr,Set.preimage_compl]
  · apply sq.hom_ext
    · rw [Category.assoc,jp,←Category.assoc,vd,Category.assoc,wc]
    · rw [Category.assoc,ja,vy,wa]

end AstraClean

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraStockHyperAt
section
section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial AstraElim AstraQuarticPencil
namespace AstraHyper
noncomputable section


noncomputable local instance (σg Rg : Type*) [CommSemiring Rg] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule σg Rg) :=
  MvPolynomial.gradedAlgebra
variable {I k K : Type} [DecidableEq I] [Fintype I] [Field k] [Field K] [Algebra k K]
  {Y Y' Z Z' : Scheme.{0}} (u : I → K) (i : I)
set_option maxHeartbeats 750000 in
abbrev D (I k : Type) [Field k] := Proj (A I k)
set_option maxHeartbeats 750000 in
abbrev oc (k : Type) [Field k] := PrimeSpectrum.basicOpen (X (0:Fin 1) : MvPolynomial (Fin 1) k)
set_option maxHeartbeats 750000 in
abbrev patch {T : Scheme.{0}} (b : T ⟶ D I K) := b ⁻¹ᵁ Proj.basicOpen _ (lin u)
set_option maxHeartbeats 750000 in
theorem affPatch (b : Y' ⟶ D I K) [IsClosedImmersion b] : IsAffine (patch u b) := by
  have h := Proj.isAffineOpen_basicOpen (A I K) (lin u) (homog u) one_pos
  exact h.preimage b
set_option maxHeartbeats 750000 in
abbrev step {T : Scheme.{0}} (b : T ⟶ D I K) := pullback.fst b (chart K i)
set_option maxHeartbeats 750000 in
abbrev shp {T : Scheme.{0}} (b : T ⟶ D I K) := pullback.snd b (chart K i)
set_option maxHeartbeats 750000 in
abbrev paramC (k : Type) [Field k] [Algebra k K] (b : Y' ⟶ D I K) :=
  shp i b ≫ sm (param k u i)
set_option maxHeartbeats 750000 in
lemma covers (b : Y' ⟶ D I K) (y : Y') : ∃ j, y ∈ Set.range (step j b) := by
  obtain ⟨j,h⟩ := AstraQuarticPencil.cover K (b y)
  refine ⟨j,?_⟩
  rw [step,IsOpenImmersion.range_pullbackFst]
  exact h
set_option maxHeartbeats 750000 in
lemma cutParam (b : Y' ⟶ D I K) :
    step i b ⁻¹ᵁ patch u b = paramC u i k b ⁻¹ᵁ oc k := by
  rw [step,patch,←Scheme.Hom.comp_preimage,pullback.condition,Scheme.Hom.comp_preimage,
    pre K i _ (homog u) one_pos,paramC,shp]
  have e : param k u i (X 0) = dehomogenizeX K i (lin u) := eval₂Hom_X' _ _ _
  have h := (congrArg (fun z : CP K i => PrimeSpectrum.basicOpen z) e.symm).trans
    (PrimeSpectrum.comap_basicOpen (param k u i) (X (0 : Fin 1))).symm
  exact (congrArg (fun V : (AstraQuarticPencil.S (CP K i)).Opens =>
    pullback.snd b (chart K i) ⁻¹ᵁ V) h).trans
    (Scheme.Hom.comp_preimage (pullback.snd b (chart K i)) (sm (param k u i)) (oc k)).symm
set_option maxHeartbeats 750000 in
theorem chartBoundary (k : Type) [Field k] [Algebra k K] (b : Y' ⟶ D I K) (d : Z' ⟶ Y') :
    ∃ t : pullback (d ≫ b) (chart K i) ⟶ pullback b (chart K i),
      IsPullback t (step i (d ≫ b)) (step i b) d ∧
      t ≫ paramC u i k b = paramC u i k (d ≫ b) := by
  let t := pullback.lift (f:=b) (g:=chart K i) (step i (d ≫ b) ≫ d) (shp i (d ≫ b))
    (by rw [Category.assoc];exact pullback.condition)
  refine ⟨t,IsOpenImmersion.isPullback _ _ _ _ (pullback.lift_fst _ _ _).symm ?_,?_⟩
  · unfold step
    rw [Scheme.Hom.opensRange_pullbackFst, Scheme.Hom.opensRange_pullbackFst, Scheme.Hom.comp_preimage]
  · unfold paramC shp t
    rw [pullback.lift_snd_assoc]
variable (a : Y ⟶ D I k) [IsClosedImmersion a] (b : Y' ⟶ D I K)
  (c : Y' ⟶ Y) (sq : IsPullback c b a (pmap (algebraMap k K) I))
include sq in
set_option maxHeartbeats 750000 in
theorem formAt : AstraClean.Form u i (paramC u i k b) := by
  let g := sm (map (σ:={s : I // s ≠ i}) (algebraMap k K))
  have hg : chart K i ≫ pmap (algebraMap k K) I = g ≫ chart k i := chartComp _ _
  have eq : step i b ≫ c ≫ a = (shp i b ≫ g) ≫ chart k i := by
    rw [sq.w,step,shp,←Category.assoc,pullback.condition,Category.assoc,hg,Category.assoc]
  let d := pullback.lift (f:=a) (g:=chart k i) (step i b ≫ c) (shp i b ≫ g) (by rw [Category.assoc,eq])
  have hd : d ≫ step i a = step i b ≫ c := pullback.lift_fst .. 
  have he : d ≫ shp i a = shp i b ≫ g := pullback.lift_snd ..
  have J : IsPullback d (step i b) (step i a) c := by
    refine IsOpenImmersion.isPullback _ _ _ _ hd.symm ?_
    unfold step
    rw [Scheme.Hom.opensRange_pullbackFst,Scheme.Hom.opensRange_pullbackFst,
      ←Scheme.Hom.comp_preimage,sq.w,Scheme.Hom.comp_preimage,chartRange,chartRange,pmap,
      Proj.map_preimage_basicOpen,grX]
  have JA := J.paste_vert (sq.paste_vert (projPb (algebraMap k K) I))
  have h1 : step i a ≫ a ≫ toBase I k = shp i a ≫ sm C := by
    exact ((Category.assoc (step i a) a (show D I k ⟶ Spec (.of k) from toBase I k)).symm.trans
      (congrArg (fun w : pullback a (chart k i) ⟶ D I k => w ≫ toBase I k)
        (pullback.condition (f:=a) (g:=chart k i)))).trans
      ((Category.assoc (shp i a) (chart k i) (show D I k ⟶ Spec (.of k) from toBase I k)).trans
        (congrArg (fun w : AstraQuarticPencil.S (CP k i) ⟶ Spec (.of k) => shp i a ≫ w)
          (AstraQuarticPencil.over k i)))
  have h2 : step i b ≫ b ≫ toBase I K = shp i b ≫ sm C := by
    exact ((Category.assoc (step i b) b (show D I K ⟶ Spec (.of K) from toBase I K)).symm.trans
      (congrArg (fun w : pullback b (chart K i) ⟶ D I K => w ≫ toBase I K)
        (pullback.condition (f:=b) (g:=chart K i)))).trans
      ((Category.assoc (shp i b) (chart K i) (show D I K ⟶ Spec (.of K) from toBase I K)).trans
        (congrArg (fun w : AstraQuarticPencil.S (CP K i) ⟶ Spec (.of K) => shp i b ≫ w)
          (AstraQuarticPencil.over K i)))
  rw [h1,h2] at JA
  have : IsClosedImmersion (shp i a) := inferInstanceAs (IsClosedImmersion (pullback.snd _ _))
  have : IsAffine (pullback a (chart k i) : Scheme) := isAffine_of_isAffineHom (shp i a)
  have : LocallyOfFiniteType (sm (C : k →+* CP k i)) := by
    rw [sm,HasRingHomProperty.Spec_iff (P:=@LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.2 (inferInstance : Algebra.FiniteType k (CP k i))
  exact chartForm u i (shp i a) (shp i b) d he JA

end
end AstraHyper

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraPencilBase
section
section
open CategoryTheory CategoryTheory.Limits MvPolynomial
namespace AstraPencil
noncomputable section

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {n : ℕ}
    (p : MvPolynomial (Fin n) R) (φ : R →+* A) (q : MvPolynomial (Fin n) A) (h : map φ p = q)
set_option maxHeartbeats 980000 in
abbrev I := Ideal.span ({p} : Set (MvPolynomial (Fin n) R))
set_option maxHeartbeats 980000 in
abbrev S := MvPolynomial (Fin n) R ⧸ I p
set_option maxHeartbeats 980000 in
abbrev mk := Ideal.Quotient.mk (I p)
set_option maxHeartbeats 980000 in
abbrev a := (mk p).comp C
set_option maxHeartbeats 980000 in
abbrev y (j : Fin n) := mk p (X j)
set_option maxHeartbeats 980000 in
def lift (t : MvPolynomial (Fin n) R →+* B) (z : t p = 0) : S p →+* B :=
  Ideal.Quotient.lift (I p) t (by
    intro w hw
    obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton.mp hw
    rw [map_mul,z,zero_mul])
set_option maxHeartbeats 980000 in
lemma eq_zero : mk p p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
set_option maxHeartbeats 980000 in
lemma uniq (u v : S p →+* B) (h₁ : ∀ x, u (a p x) = v (a p x))
    (h₂ : ∀ j, u (y p j) = v (y p j)) : u = v := by
  apply Ideal.Quotient.ringHom_ext
  exact MvPolynomial.ringHom_ext h₁ h₂
set_option maxHeartbeats 980000 in
def base : S p →+* S q :=
  lift p ((mk q).comp (map φ)) (by rw [RingHom.comp_apply,h,eq_zero])
set_option maxHeartbeats 980000 in
lemma base_a (x : R) : base p φ q h (a p x) = a q (φ x) := by
  change mk q (map φ (C x)) = _
  rw [map_C]
  rfl
set_option maxHeartbeats 980000 in
lemma base_y (j : Fin n) : base p φ q h (y p j) = y q j := by
  change mk q (map φ (X j)) = _
  rw [map_X]
set_option maxHeartbeats 980000 in
def cone (u : A →+* B) (v : S p →+* B) (w : ∀ x, u (φ x) = v (a p x)) :
    S q →+* B := lift q (eval₂Hom u (v ∘ y p)) (by
  have eq : (eval₂Hom u (v ∘ y p)).comp (map φ) = v.comp (mk p) := by
    apply MvPolynomial.ringHom_ext
    · intro x; rw [RingHom.comp_apply,map_C,eval₂Hom_C];exact w x
    · intro j; rw [RingHom.comp_apply,map_X,eval₂Hom_X'];rfl
  rw [←h]
  exact (DFunLike.congr_fun eq p).trans (by rw [RingHom.comp_apply,eq_zero,map_zero]))
set_option maxHeartbeats 980000 in
theorem push : IsPushout (CommRingCat.ofHom φ) (CommRingCat.ofHom (a p))
    (CommRingCat.ofHom (a q)) (CommRingCat.ofHom (base p φ q h)) := by
  refine ⟨⟨?_⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun t => CommRingCat.ofHom (cone p φ q h t.inl.hom t.inr.hom
      (fun x => congrArg (fun f => CommRingCat.Hom.hom f x) t.condition))) ?_ ?_ ?_⟩⟩
  · apply CommRingCat.hom_ext; exact RingHom.ext fun x => (base_a p φ q h x).symm
  · intro t
    apply CommRingCat.hom_ext
    apply RingHom.ext; intro x
    exact eval₂Hom_C _ _ _
  · intro t
    apply CommRingCat.hom_ext
    have w : ∀ x, t.inl.hom (φ x) = t.inr.hom (a p x) :=
      fun x => congrArg (fun f => CommRingCat.Hom.hom f x) t.condition
    apply uniq p
    · intro x
      change cone p φ q h t.inl.hom t.inr.hom w (base p φ q h (a p x)) = _
      rw [base_a]
      exact (eval₂Hom_C t.inl.hom (t.inr.hom ∘ y p) (φ x)).trans (w x)
    · intro j
      change cone p φ q h t.inl.hom t.inr.hom w (base p φ q h (y p j)) = _
      rw [base_y]
      exact eval₂Hom_X' t.inl.hom (t.inr.hom ∘ y p) j
  · intro t g h₁ h₂
    apply CommRingCat.hom_ext
    apply uniq q
    · intro x
      exact (congrArg (fun f => CommRingCat.Hom.hom f x) h₁).trans (eval₂Hom_C _ _ _).symm
    · intro j
      have r := congrArg (fun f => CommRingCat.Hom.hom f (y p j)) h₂
      change g.hom (base p φ q h (y p j)) = _ at r
      rw [base_y] at r
      exact r.trans (eval₂Hom_X' t.inl.hom (t.inr.hom ∘ y p) j).symm

end
end AstraPencil

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraElimCubic
section
section
open MvPolynomial
namespace AstraElim
noncomputable section

variable {k : Type} [Field k] {n s : ℕ} (Q : Fin (s+1) → MvPolynomial (Fin n) k)
set_option maxHeartbeats 900000 in
abbrev R (k : Type) [Field k] (n : ℕ) := MvPolynomial (Fin n) k
set_option maxHeartbeats 900000 in
abbrev flat (k : Type) [Field k] (n s : ℕ) :=
  (sumAlgEquiv k (Fin (s+1)) (Fin n)).symm.trans
   (renameEquiv k ((Equiv.sumComm _ _).trans finSumFinEquiv))
set_option maxHeartbeats 900000 in
def cubic : R k (n+(s+1)) := flat k n s (eqn Q)
set_option maxHeartbeats 900000 in
lemma flatC (p : R k n) :
    (sumAlgEquiv k (Fin (s+1)) (Fin n)).symm (C p) =
    rename (Sum.inr : Fin n → Fin (s+1) ⊕ Fin n) p := by
  have h : (sumAlgEquiv k (Fin (s+1)) (Fin n)).symm.toRingHom.comp C =
      (rename (Sum.inr : Fin n → Fin (s+1) ⊕ Fin n) (R:=k)).toRingHom := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp
  exact DFunLike.congr_fun h p
set_option maxHeartbeats 900000 in
theorem degree (h : ∀ j, (Q j).totalDegree ≤ 2) : (cubic Q).totalDegree ≤ 3 := by
  rw [cubic,flat,AlgEquiv.trans_apply,totalDegree_renameEquiv,eqn,map_sub,map_one,map_sum]
  apply (totalDegree_sub _ _).trans
  refine max_le (totalDegree_finsetSum_le fun j _ => ?_) (by simp)
  rw [map_mul,flatC,sumAlgEquiv_symm_X]
  exact (totalDegree_mul _ _).trans (Nat.add_le_add
    ((totalDegree_rename_le _ _).trans (h j)) (totalDegree_X _).le)
set_option maxHeartbeats 900000 in
abbrev V {m : ℕ} (p : R k m) := Ideal.span ({p} : Set (R k m))
set_option maxHeartbeats 900000 in
abbrev Z {m : ℕ} (p : R k m) := R k m ⧸ V p
set_option maxHeartbeats 900000 in
def flatten : S Q ≃+* Z (cubic Q) :=
  Ideal.quotientEquiv (I Q) (V (cubic Q)) (flat k n s).toRingEquiv (by
    rw [I,Ideal.map_span,Set.image_singleton];rfl)
set_option maxHeartbeats 900000 in
theorem flattenC (x : k) :
    flatten Q (ι Q (C x)) = Ideal.Quotient.mk (V (cubic Q)) (C x) := by
  change flatten Q (Ideal.Quotient.mk (I Q) (C (C x))) = _
  rw [flatten,Ideal.quotientEquiv_mk]
  simp [flat]


end
end AstraElim

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraMatrix
section
section
open MvPolynomial Matrix
namespace AstraMatrix
noncomputable section

variable {A I : Type} [CommRing A] [Fintype I] [DecidableEq I] {m : ℕ}
    (M : Matrix I I A) (b : I → A) (e : I ≃ Fin m)
set_option maxHeartbeats 1000000 in
def regular : Prop := ∀ {Ω : Type} [Field Ω] [IsAlgClosed Ω] (φ : A →+* Ω)
    (x : I → Ω), M.map φ *ᵥ x = φ ∘ b → φ M.det ≠ 0
set_option maxHeartbeats 1000000 in
abbrev R (A : Type) [CommRing A] (m : ℕ) := MvPolynomial (Fin m) A
set_option maxHeartbeats 1000000 in
def poly (i : I) : R A m := (M.map C *ᵥ (X ∘ e)) i - C (b i)
set_option maxHeartbeats 1000000 in
abbrev J := Ideal.span (Set.range (poly M b e))
set_option maxHeartbeats 1000000 in
abbrev S := R A m ⧸ J M b e
set_option maxHeartbeats 1000000 in
abbrev mk := Ideal.Quotient.mk (J M b e)
set_option maxHeartbeats 1000000 in
abbrev ι := (mk M b e).comp C
set_option maxHeartbeats 1000000 in
abbrev y := mk M b e ∘ X ∘ e
omit [DecidableEq I] in
set_option maxHeartbeats 1000000 in
lemma rel : M.map (ι M b e) *ᵥ y M b e = ι M b e ∘ b := by
  funext i
  have h : mk M b e (poly M b e i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)
  rw [poly,map_sub,sub_eq_zero,RingHom.map_mulVec] at h
  exact h
omit [DecidableEq I] in
set_option maxHeartbeats 1000000 in
lemma transfer {B : Type} [CommRing B] (φ : S M b e →+* B) :
    M.map (φ.comp (ι M b e)) *ᵥ (φ ∘ y M b e) = (φ.comp (ι M b e)) ∘ b := by
  funext i
  have h := φ.map_mulVec (M.map (ι M b e)) (y M b e) i
  rw [rel] at h
  exact h.symm
set_option maxHeartbeats 1000000 in
theorem unit (h : regular M b) : IsUnit (ι M b e M.det) := by
  by_contra hx
  obtain ⟨p,hp,t⟩ := exists_max_ideal_of_mem_nonunits hx
  let : Field (S M b e ⧸ p) := Ideal.Quotient.field _
  let B := AlgebraicClosure (S M b e ⧸ p)
  let φ := (algebraMap (S M b e ⧸ p) B).comp (Ideal.Quotient.mk p)
  apply h _ _ (transfer M b e φ)
  rw [RingHom.comp_apply]
  change algebraMap _ B (Ideal.Quotient.mk p _) = _
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr t,map_zero]

end
end AstraMatrix

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraMatrixLift
section
section
open MvPolynomial Matrix
namespace AstraMatrix
noncomputable section

variable {A I : Type} [CommRing A] [Fintype I] [DecidableEq I] {m : ℕ}
    (M : Matrix I I A) (b : I → A) (e : I ≃ Fin m)
set_option maxHeartbeats 1200000 in
abbrev L := Localization.Away M.det
set_option maxHeartbeats 1200000 in
abbrev a := algebraMap A (L M)
set_option maxHeartbeats 1200000 in
lemma isunit : IsUnit (M.map (a M)).det := by
  have h : IsUnit (a M M.det) := IsLocalization.Away.algebraMap_isUnit _
  rw [RingHom.map_det] at h
  exact h
set_option maxHeartbeats 1200000 in
def sol := (M.map (a M))⁻¹ *ᵥ (a M ∘ b)
set_option maxHeartbeats 1200000 in
lemma solved : M.map (a M) *ᵥ sol M b = a M ∘ b := by
  rw [sol,mulVec_mulVec,mul_nonsing_inv _ (isunit M),one_mulVec]
set_option maxHeartbeats 1200000 in
abbrev v := eval₂Hom (a M) (sol M b ∘ e.symm)
set_option maxHeartbeats 1200000 in
lemma applyX : v M b e ∘ X ∘ e = sol M b := by
  funext x
  simp [v]
set_option maxHeartbeats 1200000 in
lemma v_eq (i : I) : v M b e (poly M b e i) = 0 := by
  rw [poly,map_sub,RingHom.map_mulVec,applyX]
  have q : (M.map C).map (v M b e) = M.map (a M) := by ext; simp [v]
  rw [q,solved]
  simp [v]
set_option maxHeartbeats 1200000 in
def toL : S M b e →+* L M :=
  Ideal.Quotient.lift (J M b e) (v M b e) (by
    intro x hx
    suffices hg : J M b e ≤ RingHom.ker (v M b e) from RingHom.mem_ker.mp (hg hx)
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact v_eq M b e i)
set_option maxHeartbeats 1200000 in
lemma toL_comp : (toL M b e).comp (ι M b e) = a M := by
  ext x
  change v M b e (C x) = _
  rw [v,eval₂Hom_C]
variable (h : regular M b)
set_option maxHeartbeats 1200000 in
abbrev ofL : L M →+* S M b e := IsLocalization.Away.lift M.det (unit M b e h)
set_option maxHeartbeats 1200000 in
lemma ofL_comp : (ofL M b e h).comp (a M) = ι M b e :=
  IsLocalization.Away.lift_comp _ _
set_option maxHeartbeats 1200000 in
lemma uniq (φ : S M b e →+* S M b e) (ht : φ.comp (ι M b e) = ι M b e)
    (h : regular M b) : φ = RingHom.id _ := by
  have u : IsUnit (M.map (ι M b e)).det := by
    have z := unit M b e h
    rw [RingHom.map_det] at z
    exact z
  have q := transfer M b e φ
  rw [ht] at q
  have d := congrArg (fun x => (M.map (ι M b e))⁻¹ *ᵥ x) (q.trans (rel M b e).symm)
  rw [mulVec_mulVec,mulVec_mulVec,nonsing_inv_mul _ u,one_mulVec,one_mulVec] at d
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · exact DFunLike.congr_fun ht
  · intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    exact congrFun d i
set_option maxHeartbeats 1200000 in
def equiv : S M b e ≃+* L M :=
  RingEquiv.ofRingHom (toL M b e) (ofL M b e h)
   (by
     apply IsLocalization.ringHom_ext (Submonoid.powers M.det)
     change (toL M b e).comp ((ofL M b e h).comp (a M)) = a M
     rw [ofL_comp,toL_comp])
   (uniq M b e _ (by rw [RingHom.comp_assoc,toL_comp,ofL_comp]) h)

end
end AstraMatrix

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraMatrixPoly
section
section
open MvPolynomial Matrix AstraElim
namespace AstraMatrix
noncomputable section

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] {n s : ℕ}
    (M : Matrix I I (R k n)) (b : I → k) (e : I ≃ Fin (s+1))
set_option maxHeartbeats 1300000 in
def Q (j : Fin (s+1)) := flat k n s (poly M (C ∘ b) e (e.symm j))
omit [DecidableEq I] in
set_option maxHeartbeats 1300000 in
theorem quadratic (h : ∀ i j, (M i j).totalDegree ≤ 1) (j : Fin (s+1)) :
    (Q M b e j).totalDegree ≤ 2 := by
  rw [Q,flat,AlgEquiv.trans_apply,totalDegree_renameEquiv,poly,map_sub]
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · rw [mulVec,dotProduct,map_sum]
    apply totalDegree_finsetSum_le
    intro i _
    rw [map_mul,map_apply,Function.comp_apply,flatC,sumAlgEquiv_symm_X]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add
      ((totalDegree_rename_le _ _).trans (h _ i)) (totalDegree_X _).le)
  · rw [Function.comp_apply,sumAlgEquiv_symm_C_C,totalDegree_C]
    exact Nat.zero_le _
variable (h : regular M (C ∘ b))
set_option maxHeartbeats 1300000 in
abbrev E := (flat k n s).toRingEquiv
set_option maxHeartbeats 1300000 in
def hom : R k (n+(s+1)) →+* L M :=
  (equiv M (C ∘ b) e h).toRingHom.comp ((mk M (C ∘ b) e).comp (E (k:=k) (n:=n) (s:=s)).symm.toRingHom)
set_option maxHeartbeats 1300000 in
theorem sur : Function.Surjective (hom M b e h) :=
  (equiv M (C ∘ b) e h).surjective.comp
    (Ideal.Quotient.mk_surjective.comp (flat k n s).symm.surjective)
set_option maxHeartbeats 1300000 in
theorem homC (x : k) : hom M b e h (C x) = a M (C x) := by
  have z := DFunLike.congr_fun (toL_comp M (C ∘ b) e) (C x)
  unfold hom
  rw [RingHom.comp_apply,RingHom.comp_apply]
  have t : (E (k:=k) (n:=n) (s:=s)).symm.toRingHom (C x) = C (C x) := by
    apply (flat k n s).injective
    change flat k n s ((flat k n s).symm (C x)) = _
    rw [AlgEquiv.apply_symm_apply]
    simp [flat]
  rw [t]
  exact z
set_option maxHeartbeats 1300000 in
theorem ker : RingHom.ker (hom M b e h) = Ideal.span (Set.range (Q M b e)) := by
  let u := (flat k n s).toRingEquiv
  have span : Ideal.span (Set.range (Q M b e)) = (J M (C ∘ b) e).map u := by
    rw [J,Ideal.map_span,←Set.range_comp]
    have eq : Q M b e = (u ∘ poly M (C ∘ b) e) ∘ e.symm := rfl
    simp only [eq,EquivLike.range_comp]
  rw [span,←Ideal.comap_symm]
  ext p
  rw [RingHom.mem_ker,Ideal.mem_comap,←Ideal.Quotient.eq_zero_iff_mem]
  exact (map_eq_zero_iff (equiv M (C ∘ b) e h) (equiv M (C ∘ b) e h).injective)


end
end AstraMatrix

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraHyperSub
section
section
open MvPolynomial
namespace AstraHyper
noncomputable section

variable {k K : Type} [Field k] [Field K] [Algebra k K] {m : ℕ}
  (p : MvPolynomial (Fin (m+1)) k) (u : Option (Fin (m+1)) → K)
set_option maxHeartbeats 500000 in
abbrev u0 := u (some 0)
set_option maxHeartbeats 500000 in
def ℓ := C (u none) + ∑ i : Fin (m+1), C (u (some i)) * X i
set_option maxHeartbeats 500000 in
def rest := C (u none) + ∑ i : Fin m, C (u (some i.succ)) * X i
set_option maxHeartbeats 500000 in
def sub : Fin (m+1) → MvPolynomial (Fin m) K :=
  Fin.cons (-rest u * C ((u0 u)⁻¹)) X
set_option maxHeartbeats 500000 in
@[simp] lemma sub_zero : sub u 0 = -rest u * C ((u0 u)⁻¹) := by simp [sub]
set_option maxHeartbeats 500000 in
@[simp] lemma sub_succ (i : Fin m) : sub u i.succ = X i := by simp [sub]
set_option maxHeartbeats 500000 in
def σ := eval₂Hom (C : K →+* MvPolynomial (Fin m) K) (sub u)
set_option maxHeartbeats 500000 in
def q := σ u (map (algebraMap k K) p)
set_option maxHeartbeats 500000 in
@[simp] lemma σX (i : Fin (m+1)) : σ u (X i) = sub u i := eval₂Hom_X' _ _ _
set_option maxHeartbeats 500000 in
@[simp] lemma σC (z : K) : σ u (C z) = C z := eval₂Hom_C _ _ _
set_option maxHeartbeats 500000 in
lemma ℓvanish (hu : u0 u ≠ 0) : σ u (ℓ u) = 0 := by
  unfold ℓ
  rw [Fin.sum_univ_succ,map_add,map_add,map_mul,map_sum]
  simp only [σC,σX,sub_zero,sub_succ,map_mul]
  have e : C (u (some 0)) * (-rest u * C ((u0 u)⁻¹)) = -rest u := by
    rw [mul_left_comm,← map_mul,mul_inv_cancel₀ hu,map_one,mul_one]
  rw [e,rest];abel
set_option maxHeartbeats 500000 in
lemma subDeg (i : Fin (m+1)) : (sub u i).totalDegree ≤ 1 := by
  cases i using Fin.cases with
  | zero =>
    rw [sub_zero]
    apply (totalDegree_mul ..).trans
    rw [totalDegree_C,add_zero,show -rest u = C (-1:K) * rest u by simp]
    refine (totalDegree_mul ..).trans ?_
    rw [totalDegree_C,zero_add,rest]
    refine (totalDegree_add ..).trans (max_le (by simp) (totalDegree_finsetSum_le ?_))
    intro j _
    exact (totalDegree_mul ..).trans (by simp)
  | succ j => simp
set_option maxHeartbeats 500000 in
theorem deg : (q p u).totalDegree ≤ p.totalDegree := by
  let f := (σ u).comp (map (algebraMap k K))
  change (f p).totalDegree ≤ p.totalDegree
  conv_lhs => rw [p.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro v hv
  rw [monomial_eq,Finsupp.prod,map_mul,map_prod]
  refine (totalDegree_mul ..).trans ?_
  have e : ∀ z : k, f (C z) = C (algebraMap k K z) := by simp [f]
  rw [e,totalDegree_C,zero_add]
  refine (totalDegree_finsetProd ..).trans (le_trans ?_ (le_totalDegree hv))
  apply Finset.sum_le_sum
  intro i _
  rw [map_pow]
  exact (totalDegree_pow ..).trans (by simpa [f] using Nat.mul_le_mul_left (v i) (subDeg u i))


end
end AstraHyper

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraHyperPush
section
section
open CategoryTheory CategoryTheory.Limits AstraPencil MvPolynomial
namespace AstraHyper
noncomputable section


variable {k K : Type} [Field k] [Field K] [Algebra k K] {m : ℕ}
  (p : MvPolynomial (Fin (m+1)) k) (u : Option (Fin (m+1)) → K)
set_option maxHeartbeats 1100000 in
abbrev pK := map (algebraMap k K) p
set_option maxHeartbeats 1100000 in
def φ : S (pK (K:=K) p) →+* S (q p u) :=
   lift (pK p) ((mk (q p u)).comp (σ u)) (eq_zero (q p u))
set_option maxHeartbeats 1100000 in
def ψ : MvPolynomial (Fin 1) K →+* S (pK (K:=K) p) :=
   eval₂Hom (a (pK p)) (fun _ => mk (pK p) (ℓ u))
set_option maxHeartbeats 1100000 in
abbrev ζ (K : Type) [Field K] := (Polynomial.evalRingHom (0:K)).comp ((uniqueAlgEquiv K (Fin 1)).toRingEquiv).toRingHom
set_option maxHeartbeats 1100000 in
@[simp] lemma ζX (i : Fin 1) : ζ K (X i) = 0 := by simp [ζ,uniqueAlgEquiv]
set_option maxHeartbeats 1100000 in
@[simp] lemma ζC (z : K) : ζ K (C z) = z := by simp [ζ,uniqueAlgEquiv]
set_option maxHeartbeats 1100000 in
@[simp] lemma ψX (i : Fin 1) : ψ p u (X i) = mk (pK p) (ℓ u) := eval₂Hom_X' _ _ _
set_option maxHeartbeats 1100000 in
@[simp] lemma ψC (z : K) : ψ p u (C z) = a (pK p) z := eval₂Hom_C _ _ _
set_option maxHeartbeats 1100000 in
lemma φmk (w : MvPolynomial (Fin (m+1)) K) :
    φ p u (mk (pK p) w) = mk (q p u) (σ u w) := rfl
set_option maxHeartbeats 1100000 in
lemma φa (z : K) : φ p u (a (pK p) z) = a (q p u) z := by
  change φ p u (mk _ (C z)) = _
  rw [φmk,σC]
  rfl
set_option maxHeartbeats 1100000 in
lemma φy (i : Fin m) : φ p u (y (pK p) i.succ) = y (q p u) i := by
  rw [y,φmk,σX,sub_succ]
variable {B : Type} [CommRing B] (g : K →+* B) (h : S (pK (K:=K) p) →+* B)
    (e : ∀ w, g (ζ K w) = h (ψ p u w))
set_option maxHeartbeats 1100000 in
def v := eval₂Hom g (fun i : Fin m => h (y (pK p) i.succ))
include e in
set_option maxHeartbeats 1100000 in
lemma fac (hu : u0 u ≠ 0) : (v p g h).comp (σ u) = h.comp (mk (pK p)) := by
  have ec (z : K) : h (mk (pK p) (C z)) = g z := by
    change h (a (pK p) z) = g z
    simpa only [ζC,ψC] using (e (C z)).symm
  apply MvPolynomial.ringHom_ext
  · intro z; rw [RingHom.comp_apply,RingHom.comp_apply,σC,ec];exact eval₂Hom_C _ _ _
  intro i
  rw [RingHom.comp_apply,RingHom.comp_apply,σX]
  cases i using Fin.cases with
  | succ i => rw [sub_succ];exact eval₂Hom_X' _ _ _
  | zero =>
    have er : v p g h (rest u) + g (u0 u) * h (mk (pK p) (X 0)) = 0 := by
      have ex := (e (X 0)).symm
      rw [ζX,map_zero,ψX,ℓ,Fin.sum_univ_succ] at ex
      simp only [map_add,map_mul,map_sum,ec] at ex
      rw [v,rest,map_add,map_sum]
      simp only [map_mul,eval₂Hom_C,eval₂Hom_X',y]
      rw [add_assoc,add_comm _ (g (u0 u) * _)]
      exact ex
    rw [sub_zero,map_mul,map_neg,show v p g h (C _) = g ((u0 u)⁻¹) from eval₂Hom_C _ _ _,
      neg_eq_of_add_eq_zero_right er,mul_comm,←mul_assoc,←map_mul,inv_mul_cancel₀ hu,map_one,one_mul]

include e in
set_option maxHeartbeats 1100000 in
lemma van (hu : u0 u ≠ 0) : v p g h (q p u) = 0 := by
  change ((v p g h).comp (σ u)) (pK p) = _
  rw [fac p u g h e hu,RingHom.comp_apply,eq_zero,map_zero]
set_option maxHeartbeats 4000000 in
theorem pushSlice (hu : u0 u ≠ 0) : IsPushout (CommRingCat.ofHom (ζ K))
    (CommRingCat.ofHom (ψ p u)) (CommRingCat.ofHom (a (q p u))) (CommRingCat.ofHom (φ p u)) := by
  refine ⟨⟨?_⟩,⟨PushoutCocone.IsColimit.mk _
    (fun t => CommRingCat.ofHom (lift _ _ (van p u t.inl.hom t.inr.hom
      (fun x => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom t.condition) x) hu))) ?_ ?_ ?_⟩⟩
  · apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro z;change a _ (ζ K (C z)) = φ p u (ψ p u (C z))
      rw [ζC,ψC,φa]
    · intro i;change a _ (ζ K (X i)) = φ p u (ψ p u (X i))
      rw [ζX,ψX,φmk,ℓvanish u hu,map_zero,map_zero]
  · intro t
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z; exact eval₂Hom_C _ _ _
  · intro t
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    exact fac p u t.inl.hom t.inr.hom
      (fun x => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom t.condition) x) hu
  · intro t l h₁ h₂
    apply CommRingCat.hom_ext
    apply uniq (q p u)
    · intro z
      exact (congrArg (fun f => CommRingCat.Hom.hom f z) h₁).trans (eval₂Hom_C _ _ _).symm
    · intro i
      have h' := congrArg (fun f => CommRingCat.Hom.hom f (y (pK p) i.succ)) h₂
      change l.hom (φ p u (y (pK p) i.succ)) = _ at h'
      rw [φy] at h'
      exact h'.trans (eval₂Hom_X' t.inl.hom (fun s : Fin m => t.inr.hom (y (pK p) s.succ)) i).symm

end
end AstraHyper

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraHyperJac
section
section
open MvPolynomial
namespace AstraHyper
noncomputable section

set_option maxHeartbeats 850000 in
def Jac {k : Type} [Field k] {m : ℕ} (p : MvPolynomial (Fin m) k) : Prop :=
    ∀ {Ω : Type} [Field Ω] [Algebra k Ω] (x : Fin m → Ω), aeval x p = 0 → ∃ i, aeval x (pderiv i p) ≠ 0
variable {k K Ω : Type} [Field k] [Field K] [Field Ω] [Algebra k K] [Algebra K Ω] {m : ℕ}
  (p : MvPolynomial (Fin (m+1)) k) (u : Option (Fin (m+1)) → K)
set_option maxHeartbeats 850000 in
def β := (σ u).comp (map (algebraMap k K))
set_option maxHeartbeats 850000 in
@[simp] lemma βX (i : Fin (m+1)) : β (k:=k) u (X i) = sub u i := by simp [β]
set_option maxHeartbeats 850000 in
@[simp] lemma βC (z : k) : β u (C z) = C (algebraMap k K z) := by simp [β]
set_option maxHeartbeats 850000 in
lemma drest (j : Fin m) : pderiv j (rest u) = C (u (some j.succ)) := by
  rw [rest,map_add,map_sum,pderiv_C,zero_add,Finset.sum_eq_single j]
  · simp
  · intro i _ h; rw [pderiv_mul,pderiv_X_of_ne h,pderiv_C];simp
  · simp
set_option maxHeartbeats 850000 in
lemma chain (j : Fin m) :
    pderiv j (β u p) = β u (pderiv j.succ p) -
      β u (pderiv 0 p) * C (u (some j.succ)) * C ((u0 u)⁻¹) := by
  have dx (i : Fin (m+1)) : pderiv j (β (k:=k) u (X i)) =
      β u (pderiv j.succ (X i : MvPolynomial _ k)) -
      β u (pderiv 0 (X i : MvPolynomial _ k)) * C (u (some j.succ)) * C ((u0 u)⁻¹) := by
    cases i using Fin.cases with
    | zero => simp [pderiv_X_of_ne (Ne.symm (Fin.succ_ne_zero j)),drest,mul_comm]
    | succ i =>
      by_cases he : i = j
      · simp [he,pderiv_X_of_ne (Fin.succ_ne_zero j)]
      · simp [pderiv_X_of_ne (Fin.succ_ne_zero i),pderiv_X_of_ne he,pderiv_X_of_ne (show i.succ ≠ j.succ by simpa using he)]
  induction p using MvPolynomial.induction_on with
  | C z => simp
  | add r s hr hs => rw [map_add,map_add,hr,hs,map_add,map_add,map_add,map_add];ring
  | mul_X r i hr =>
    rw [map_mul,pderiv_mul,hr,dx,pderiv_mul,pderiv_mul]
    simp only [map_mul,map_add]
    ring
set_option maxHeartbeats 850000 in
def extPoint (x : Fin m → Ω) (i : Fin (m+1)) : Ω := aeval x (sub u i)
set_option maxHeartbeats 850000 in
lemma beta_eval [Algebra k Ω] [IsScalarTower k K Ω] (x : Fin m → Ω) :
    aeval x (β u p) = aeval (extPoint u x) p := by
  have e : (aeval x).toRingHom.comp (β (k:=k) u) = (aeval (R:=k) (extPoint u x)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro z; simp [IsScalarTower.algebraMap_apply k K Ω]
    · intro i; simp [extPoint]
  exact DFunLike.congr_fun e p


end
end AstraHyper

end
end
