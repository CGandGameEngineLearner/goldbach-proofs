import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraHyperJac
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraElimPoly
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraOrientHom
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.NormalEtale
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraClosedSES
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFiberGeo
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraAxisAmp
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.AffinePresentation
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraGmH
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFiberObj
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraOrientVanishing
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.ConstructibleSheaf.KernelCokernel
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSTransfer
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraQuarticNak
import Mathlib.Algebra.Polynomial.Div

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraPencilGeom
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open AstraElim
namespace AstraPencil
noncomputable section

variable {k Ω : Type} [Field k] [Field Ω] {n : ℕ} (p : MvPolynomial (Fin n) k)
set_option maxHeartbeats 1250000 in
abbrev T := Polynomial k
set_option maxHeartbeats 1250000 in
def pencil : MvPolynomial (Fin n) (T (k:=k)) :=
  (1 - C Polynomial.X) * map Polynomial.C p +
    C Polynomial.X * map Polynomial.C (AstraFermat.d k n)
set_option maxHeartbeats 1250000 in
abbrev ev (x : k) := Polynomial.evalRingHom x
set_option maxHeartbeats 1250000 in
abbrev point (x : k) := sm (ev x)
set_option maxHeartbeats 1250000 in
abbrev line (k : Type) [Field k] := sm (Polynomial.C : k →+* Polynomial k)
set_option maxHeartbeats 1250000 in
abbrev π := sm (a (pencil p))
set_option maxHeartbeats 1250000 in
instance (x : k) : IsClosedImmersion (point x) :=
  IsClosedImmersion.spec_of_surjective _ (fun z => ⟨Polynomial.C z,by simp [ev]⟩)
set_option maxHeartbeats 1250000 in
lemma overLine (x : k) : point x ≫ line k = 𝟙 _ := by
  have e : (ev x).comp Polynomial.C = RingHom.id k := by ext; simp [ev]
  rw [point,line,←sm_comp,e];exact Spec.map_id _
set_option maxHeartbeats 1250000 in
instance : LocallyOfFiniteType (π p) := by
  rw [π,sm, HasRingHomProperty.Spec_iff (P:=@LocallyOfFiniteType)]
  exact RingHom.FiniteType.comp_surjective (g := mk (pencil p))
    (RingHom.finiteType_algebraMap.2
      (inferInstance : Algebra.FiniteType (Polynomial k) (MvPolynomial (Fin n) (Polynomial k))))
    Ideal.Quotient.mk_surjective
set_option maxHeartbeats 1250000 in
instance : HasCompactification (π p) := HasCompactification.of_isQuasiAffine _
set_option maxHeartbeats 1250000 in
instance : LocallyOfFiniteType (line k) := by
  rw [line,sm, HasRingHomProperty.Spec_iff (P:=@LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.2 (inferInstance : Algebra.FiniteType k (Polynomial k))
set_option maxHeartbeats 1250000 in
instance : HasCompactification (line k) := HasCompactification.of_isQuasiAffine _
set_option maxHeartbeats 1250000 in
instance : HasCompactification (π p ≫ line k) := HasCompactification.of_isQuasiAffine _
set_option maxHeartbeats 1250000 in
lemma evalPencil (x : k) : map (ev x) (pencil p) =
    (1 - C x) * p + C x * AstraFermat.d k n := by
  have t : (ev x).comp Polynomial.C = RingHom.id k := by ext; simp [ev]
  rw [pencil,map_add,map_mul,map_mul,map_sub,map_one,map_C,map_map,map_map,t]
  simp [ev, MvPolynomial.map_id]
set_option maxHeartbeats 1250000 in
lemma evZero : map (ev 0) (pencil p) = p := by simp [evalPencil]
set_option maxHeartbeats 1250000 in
lemma evOne : map (ev 1) (pencil p) = AstraFermat.d k n := by simp [evalPencil]
set_option maxHeartbeats 1250000 in
theorem fiber (φ : Polynomial k →+* Ω) (q : MvPolynomial (Fin n) Ω) (h : map φ (pencil p) = q) :
    IsPullback (sm (base (pencil p) φ q h)) (hyp q) (π p) (sm φ) := by
  have t : hyp q = sm (a q) := by
    change sm (mk q) ≫ sm C = _
    rw [←sm_comp]
  rw [t]
  exact (isPullback_SpecMap_of_isPushout _ _ _ _ (push (pencil p) φ q h)).flip
set_option maxHeartbeats 1250000 in
abbrev z := sm (base (pencil p) (ev 0) p (evZero p))
set_option maxHeartbeats 1250000 in
abbrev o := sm (base (pencil p) (ev 1) (AstraFermat.d k n) (evOne p))
set_option maxHeartbeats 1250000 in
theorem zeroSquare : IsPullback (z p) (hyp p) (π p) (point (0:k)) := fiber p _ _ (evZero p)
set_option maxHeartbeats 1250000 in
theorem oneSquare : IsPullback (o p) (AstraFermat.f k n) (π p) (point (1:k)) := fiber p _ _ (evOne p)


end
end AstraPencil

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraPencilOpen
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme AstraGWX
open AstraElim
namespace AstraPencil
noncomputable section

variable {k : Type} [Field k] {n : ℕ} (p : MvPolynomial (Fin n) k)
    (U : (sp (Polynomial k)).Opens) (x : k) (h : Set.range (point x) ⊆ Set.range U.ι)
set_option maxHeartbeats 1300000 in
abbrev sec := IsOpenImmersion.lift U.ι (point x) h
set_option maxHeartbeats 1300000 in
lemma sec_fac : sec U x h ≫ U.ι = point x := IsOpenImmersion.lift_fac _ _ _
set_option maxHeartbeats 1300000 in
lemma sec_fac_assoc {Z : Scheme} (g : sp (Polynomial k) ⟶ Z) :
    sec U x h ≫ U.ι ≫ g = point x ≫ g := by
  rw [← Category.assoc, sec_fac]
set_option maxHeartbeats 1300000 in
instance : IsClosedImmersion (sec U x h) := by
  have : IsClosedImmersion (sec U x h ≫ U.ι) := by rw [sec_fac];infer_instance
  exact IsClosedImmersion.of_comp _ U.ι
set_option maxHeartbeats 1300000 in
abbrev f := π p ∣_ U
set_option maxHeartbeats 1300000 in
abbrev g := U.ι ≫ line k
set_option maxHeartbeats 1300000 in
lemma sec_g : sec U x h ≫ g U = 𝟙 _ := by rw [g,sec_fac_assoc,overLine]
set_option maxHeartbeats 1300000 in
lemma domain (W : (U : Scheme).Etale) (w : W.left) : IsDomain (W.left.presheaf.stalk w) := by
  refine (Scheme.isDomain_and_isIntegrallyClosed_stalk_of_etale_of_isDomain (W.hom ≫ U.ι) ?_ w).1
  intro t
  let e := (Spec.stalkIso (CommRingCat.of (Polynomial k)) t).commRingCatIsoToRingEquiv.symm
  exact ⟨e.symm.toMulEquiv.isDomain,IsIntegrallyClosed.of_equiv e⟩
set_option maxHeartbeats 1300000 in
instance : HasCompactification (f p U) := by
  have sq := (isPullback_morphismRestrict (π p) U).flip
  exact HasCompactification.of_isPullback sq
set_option maxHeartbeats 1300000 in
instance : HasCompactification (g U) := HasCompactification.comp_of_isOpenImmersion _ _
set_option maxHeartbeats 1300000 in
instance : HasCompactification (f p U ≫ g U) := by
  rw [g,f,morphismRestrict_ι_assoc]
  exact HasCompactification.comp_of_isOpenImmersion _ _
variable (h₀ : Set.range (point (0:k)) ⊆ Set.range U.ι)
    (h₁ : Set.range (point (1:k)) ⊆ Set.range U.ι)
set_option maxHeartbeats 1300000 in
abbrev B := complement (sec U 0 h₀)
set_option maxHeartbeats 1300000 in
theorem disj (t : sp k) : sec U 1 h₁ t ∈ B U h₀ := by
  rintro ⟨v,hv⟩
  have eq := congrArg (fun z => U.ι z) hv
  change U.ι (sec U 0 h₀ v) = U.ι (sec U 1 h₁ t) at eq
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,sec_fac,sec_fac] at eq
  have z : Polynomial.X ∈ (point (0:k) v : PrimeSpectrum (Polynomial k)).asIdeal := by
    change ev (0:k) Polynomial.X ∈ (v : PrimeSpectrum k).asIdeal
    simp [ev]
  rw [eq] at z
  change ev (1:k) Polynomial.X ∈ (t : PrimeSpectrum k).asIdeal at z
  simp [ev, ← Ideal.eq_top_iff_one, (t : PrimeSpectrum k).isPrime.ne_top] at z
set_option maxHeartbeats 1300000 in
def sectionOne : sp k ⟶ ((B U h₀) : Scheme) :=
  IsOpenImmersion.lift (B U h₀).ι (sec U 1 h₁) (by
    rw [Scheme.Opens.range_ι]; rintro _ ⟨t,rfl⟩;exact disj U h₀ h₁ t)
set_option maxHeartbeats 1300000 in
lemma sectionOne_fac : sectionOne U h₀ h₁ ≫ (B U h₀).ι = sec U 1 h₁ :=
  IsOpenImmersion.lift_fac _ _ _
include h₁ in
set_option maxHeartbeats 1300000 in
theorem irr : IrreducibleSpace ((B U h₀) : Scheme) := by
  have ir {X : Type} [TopologicalSpace X] [PreirreducibleSpace X] (V : TopologicalSpace.Opens X) (x : V) : IrreducibleSpace V := by
    have hx : (V : Set X).Nonempty := ⟨x,x.property⟩
    refine Subtype.irreducibleSpace ⟨hx,?_⟩
    rw [←isPreirreducible_iff_closure,(V.isOpen.dense hx).closure_eq]
    exact PreirreducibleSpace.isPreirreducible_univ
  have : IrreducibleSpace (U : Scheme) := ir U (sec U 1 h₁ (IsLocalRing.closedPoint _))
  exact ir (B U h₀) (sectionOne U h₀ h₁ (IsLocalRing.closedPoint _))


end
end AstraPencil

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraWeightExact
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraUCT AstraPower AstraMod AstraMod.Family
namespace AstraK2
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k]



variable {X : Scheme} (g : X ⟶ Spec (.of k)) [HasCompactification g]

set_option maxHeartbeats 950000 in
theorem weightExact (E F K : Sheaf X.smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0))) (s : ℤ) (a d : ℕ)
    (h : weight k g E a) (t : weight k g K d)
    (hex : ∀ q : ℤ, ∃ (u : ((astraH (ModuleCat.{1} (AstraPower.R 0)) g) (q-s)).obj E ⟶ ((astraH (ModuleCat.{1} (AstraPower.R 0)) g) q).obj F)
      (v : ((astraH (ModuleCat.{1} (AstraPower.R 0)) g) q).obj F ⟶ ((astraH (ModuleCat.{1} (AstraPower.R 0)) g) q).obj K) (w : u ≫ v = 0), (ShortComplex.mk u v w).Exact) :
    weight k g F (a+d) := by
  let J := (Spec (.of k)).smallEtaleTopology
  let D := (constantSheaf J (ModuleCat.{1} (AstraPower.R 0))).asEquivalence
  have : PreservesFiniteColimits ((Sheaf.Γ (Spec (.of k)).smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)))) := preservesFiniteColimits_of_natIso
    (D.toAdjunction.rightAdjointUniq (constantSheafΓAdj J (ModuleCat.{1} (AstraPower.R 0))))
  have w (q : ℤ) : Finite (geoTwo k g q F) ∧
      Nat.card (geoTwo k g q F) ≤ Nat.card (geoTwo k g (q-s) E) * Nat.card (geoTwo k g q K) := by
    obtain ⟨u,v,e,l⟩ := hex q
    have := h.1 (q-s)
    have := t.1 q
    have := finiteMid0 (((Sheaf.Γ (Spec (.of k)).smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)))).map u) (((Sheaf.Γ (Spec (.of k)).smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)))).map v)
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (l.map ((Sheaf.Γ (Spec (.of k)).smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0))))))
    exact ⟨‹Finite _›,exactBound (((Sheaf.Γ (Spec (.of k)).smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)))).map u).hom.toAddMonoidHom (((Sheaf.Γ (Spec (.of k)).smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)))).map v).hom.toAddMonoidHom
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (l.map ((Sheaf.Γ (Spec (.of k)).smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0))))))⟩
  refine ⟨fun q => (w q).1, fun S => ?_⟩
  refine (Finset.prod_le_prod (fun q _ => (w q).2)).trans ?_
  rw [Finset.prod_mul_distrib, pow_add]
  apply Nat.mul_le_mul _ (t.2 S)
  have e := h.2 (S.image (fun q => q-s))
  have inj : Function.Injective (fun q : ℤ => q-s) := by intro x y hz; change x-s = y-s at hz; omega
  rw [Finset.prod_image inj.injOn] at e
  exact e
set_option maxHeartbeats 950000 in
theorem weightLeft (T : ShortComplex (Sheaf X.smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)))) (e : T.ShortExact)
    (a d : ℕ) (h : weight k g T.X₂ a) (t : weight k g T.X₃ d) : weight k g T.X₁ (a+d) := by
  rw [Nat.add_comm a d]
  apply weightExact k g T.X₃ T.X₁ T.X₂ 1 d a t h
  intro q
  obtain ⟨u,v,w,z,uv,vw,wz,l,m,r⟩ := astraFront (ModuleCat.{1} (AstraPower.R 0)) g e q
  exact ⟨v,w,vw,m⟩
set_option maxHeartbeats 950000 in
theorem weightMid (T : ShortComplex (Sheaf X.smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)))) (e : T.ShortExact)
    (a d : ℕ) (h : weight k g T.X₁ a) (t : weight k g T.X₃ d) : weight k g T.X₂ (a+d) := by
  apply weightExact k g T.X₁ T.X₂ T.X₃ 0 a d h t
  intro q
  rw [sub_zero]
  obtain ⟨u,v,w,z,uv,vw,wz,l,m,r⟩ := astraCenter (ModuleCat.{1} (AstraPower.R 0)) g e q
  exact ⟨v,w,vw,m⟩


end
end AstraK2

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraBranchWeight
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraPower
namespace AstraK2
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k]


variable {X B Y : Scheme} (g : X ⟶ Spec (.of k)) [HasCompactification g]
    [QuasiCompact g] (b : B ⟶ X) [IsFinite b] [Mono b] [HasCompactification (b ≫ g)]
    (f : Y ⟶ X) [IsFinite f] [HasCompactification (f ≫ g)]
set_option maxHeartbeats 1350000 in
theorem openWeight (a d : ℕ) (hu : weight k g (𝟙_ _) a)
    (hb : weight k (b ≫ g) (𝟙_ _) d) :
    weight k g (((complement b).ι)_!open[(ModuleCat.{1} (AstraPower.R 0))].obj (𝟙_ _)) (a+d) := by
  let z := Functor.LaxMonoidal.ε (b)_*[(ModuleCat.{1} (AstraPower.R 0))]
  have : Epi z := closedEpi b (AstraPower.R 0)
  let sc := ShortComplex.mk (kernel.ι z) z (kernel.condition z)
  have ses : sc.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel sc (kernelIsKernel z)) inferInstance inferInstance
  exact (weightIso k g (kernelOpenAny b (AstraPower.R 0)) _).mp
    (weightLeft k g sc ses a d hu ((weightPush k g b d).mp hb))
set_option maxHeartbeats 1350000 in
theorem branch
    (hses : ∃ m : (f)_*[(ModuleCat.{1} (AstraPower.R 0))].obj (𝟙_ _) ⟶ ((complement b).ι)_!open[(ModuleCat.{1} (AstraPower.R 0))].obj (𝟙_ _),
      ∃ h : Functor.LaxMonoidal.ε (f)_*[(ModuleCat.{1} (AstraPower.R 0))] ≫ m = 0, (ShortComplex.mk _ _ h).ShortExact)
    (a d : ℕ) (hu : weight k g (𝟙_ _) a) (hb : weight k (b ≫ g) (𝟙_ _) d) :
    weight k (f ≫ g) (𝟙_ _) (2*a+d) := by
  obtain ⟨m,h,s⟩ := hses
  rw [show 2*a+d = a+(a+d) by omega]
  exact (weightPush k g f _).mpr (weightMid k g _ s a (a+d) hu (openWeight k g b a d hu hb))

end
end AstraK2

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraQuartic
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraK2 AstraGWX AstraHermite AstraBranch
namespace AstraFermat
noncomputable section

variable (k : Type) [Field k] [IsAlgClosed k] (hn : (2:k) ≠ 0)
include hn in
set_option maxHeartbeats 1550000 in
theorem step (n D : ℕ) (h : weight k (f k n) (𝟙_ _) D) :
    weight k (f k (n+1)) (𝟙_ _) (3*D+4) := by
  have hQ : weight k (q k n) (𝟙_ _) (2*1+D) :=
    branch k (a k n) (b k n) (p k n)
      (quadSES MvPolynomial.C (d k n) (b k n) (b_range k n) hn)
      1 D (ambientWeight k n hn) h
  have hB : weight k (b' k n ≫ q k n) (𝟙_ _) D := by
    have r : ∀ z : sp (F k n) ⟶ sp k, ∀ [HasCompactification z],
        z = f k n → weight k z (𝟙_ _) D := by
      intro z _ hz
      subst z
      exact h
    exact r _ (branchComp k n)
  have hT : weight k (t k n) (𝟙_ _) (2*(2*1+D)+D) :=
    branch k (q k n) (b' k n) (p' k n)
      (quadSES ((ι (d k n)).comp MvPolynomial.C) (u k n) (b' k n) (b'_range k n) hn)
      (2*1+D) D hQ hB
  rw [show 3*D+4 = 2*(2*1+D)+D by omega]
  exact weightAlong k (t k n) (fourI k n) hT (four_over k n)
include hn in
set_option maxHeartbeats 1550000 in
theorem quartic (n : ℕ) : weight k (f k n) (𝟙_ _) (2*3^n-2) := by
  induction n with
  | zero => exact weightZero k (f k 0)
  | succ n ih =>
    have h : 0 < 3^n := pow_pos (by decide) _
    rw [show 2*3^(n+1)-2 = 3*(2*3^n-2)+4 by rw [pow_succ];omega]
    exact step k hn n _ ih

end
end AstraFermat

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraPencilCompare
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale AlgebraicGeometry.Scheme
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraElim
namespace AstraPencil
noncomputable section

variable {k : Type} [Field k] [IsAlgClosed k] {n : ℕ} (p : MvPolynomial (Fin n) k)
    (U : (sp (Polynomial k)).Opens)
set_option maxHeartbeats 1550000 in
theorem restricted {D : Scheme} {u : D ⟶ sp (S (pencil p))} {b : D ⟶ sp k}
    {x : k} (h : Set.range (point x) ⊆ Set.range U.ι)
    (sq : IsPullback u b (π p) (point x)) :
    ∃ v : D ⟶ ((π p ⁻¹ᵁ U) : Scheme), IsPullback v b (f p U) (sec U x h) := by
  have r := (isPullback_morphismRestrict (π p) U).flip
  have w : u ≫ π p = (b ≫ sec U x h) ≫ U.ι := by rw [Category.assoc,sec_fac,sq.w]
  refine ⟨r.lift _ _ w,IsPullback.of_right ?_ ?_ r⟩
  · rw [r.lift_fst,sec_fac];exact sq
  · exact r.lift_snd _ _ _


set_option maxHeartbeats 1550000 in
def unitFiber {X Y : Scheme} (u : X ⟶ Y) (b : X ⟶ sp k) [HasCompactification b] (m : ℤ) :
    ToType (H_c(b)[(ModuleCat.{1} (AstraPower.R 0))](m).obj ((sing (AstraPower.R 0) X).obj ((u)^*[(ModuleCat.{1} (AstraPower.R 0))].obj (𝟙_ _)))) ≃
      AstraK2.geoTwo k b m (𝟙_ _) :=
  (((H_c(b)[(ModuleCat.{1} (AstraPower.R 0))](m)).mapIso ((sing (AstraPower.R 0) X).mapIso (Functor.Monoidal.εIso (u)^*[(ModuleCat.{1} (AstraPower.R 0))]).symm)) ≪≫
    pointAny k (AstraPower.R 0) b m (𝟙_ _)).toLinearEquiv.toEquiv
variable (h₀ : Set.range (point (0:k)) ⊆ Set.range U.ι)
    (h₁ : Set.range (point (1:k)) ⊆ Set.range U.ι)
include h₁ in
set_option maxHeartbeats 1550000 in
theorem compare (hn : (2:k) ≠ 0) (m : ℤ)
    (hf : ∀ i : ℤ, i < m → IsZero ((astraH (ModuleCat.{1} (AstraPower.R 0)) (f p U) i).obj (𝟙_ _)))
    (hz : IsZero ((astraH (ModuleCat.{1} (AstraPower.R 0)) (f p U ≫ g U) m).obj (𝟙_ _)))
    [IsLocallyConstantSheaf (((B U h₀).ι)^*[(ModuleCat.{1} (AstraPower.R 0))].obj ((astraH (ModuleCat.{1} (AstraPower.R 0)) (f p U) m).obj (𝟙_ _)))] :
    Nat.card (AstraK2.geoTwo k (hyp p) m (𝟙_ _)) ≤
      Nat.card (AstraK2.geoTwo k (AstraFermat.f k n) m (𝟙_ _)) := by
  obtain ⟨v,sq⟩ := restricted p U h₀ (zeroSquare p)
  obtain ⟨u,t⟩ := restricted p U h₁ (oneSquare p)
  rw [←sectionOne_fac U h₀ h₁] at t
  haveI := irr U h₀ h₁
  have e := unitFiber (k:=k) u (AstraFermat.f k n) m
  have r : Set.range (sec U 0 h₀).base = (Set.range (B U h₀).ι.base)ᶜ := by
    rw [Scheme.Opens.range_ι]; exact (compl_compl _).symm
  have := (AstraFermat.quartic k hn n).1 m
  rw [← Nat.card_congr (unitFiber (k:=k) v (hyp p) m), ← Nat.card_congr e]
  exact AstraDeform.onePoint (AstraPower.R 0) (f p U) (g U) (sec U 0 h₀) (sec_g U _ _) (B U h₀).ι r
    (domain U) (𝟙_ _) m hf hz sq (sectionOne U h₀ h₁) t (Finite.of_equiv _ e.symm)

end
end AstraPencil

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraElimSmooth
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AstraGWX AstraHermite
namespace AstraElim
noncomputable section


variable {k : Type} [Field k] {n s : ℕ} (Q : Fin (s+1) → R k n)
set_option maxHeartbeats 1100000 in
lemma smoothPoly (k : Type) [Field k] (n : ℕ) : SmoothOfRelativeDimension n (aC k (Fin n)) := by
  change SmoothOfRelativeDimension n
    (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k))))
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension.{0} n), CommRingCat.hom_ofHom]
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap n).2
      (isStandardSmoothOfRelativeDimension_mvPolynomial k n))
private theorem smoothRespectsIso (d : ℕ) : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension.{0} d) := by
  rw [HasRingHomProperty.eq_affineLocally (@SmoothOfRelativeDimension.{0} d)]
  exact affineLocally_respectsIso _ (HasRingHomProperty.isLocal_ringHomProperty (@SmoothOfRelativeDimension.{0} d)).respectsIso
variable (U : (aff k (Fin n)).Opens) (h : cut Q U)
set_option maxHeartbeats 1100000 in
theorem smoothProj : SmoothOfRelativeDimension s (proj Q U h) := by
  letI : IsZariskiLocalAtTarget (@SmoothOfRelativeDimension.{0} s) := HasRingHomProperty.instIsZariskiLocalAtTarget _
  letI : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension.{0} s) := smoothRespectsIso s
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension.{0} s) := smoothOfRelativeDimension_isStableUnderBaseChange s
  let v := fun i => (localize Q U h i).opensRange
  have hv : iSup v = ⊤ := by
    apply top_unique
    exact fun x _ => TopologicalSpace.Opens.mem_iSup.mpr (covers Q U h x)
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P:=@SmoothOfRelativeDimension.{0} s) (f:=proj Q U h) v hv]
  intro i
  obtain ⟨V,a,p,b,ha,hb⟩ := piece k MvPolynomial.C Q U h i
  have hs : SmoothOfRelativeDimension s p :=
    MorphismProperty.of_isPullback hb (smoothPoly k s)
  have sq := (isPullback_morphismRestrict (proj Q U h) (v i)).flip
  rw [←sq.isoIsPullback_hom_snd _ _ ha,
     MorphismProperty.cancel_left_of_respectsIso (P:=@SmoothOfRelativeDimension.{0} s)]
  exact hs
include h in
set_option maxHeartbeats 1100000 in
theorem smoothCubic : SmoothOfRelativeDimension (n+s) (hyp (cubic Q)) := by
  letI : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension.{0} (n+s)) := smoothRespectsIso (n+s)
  rw [← MorphismProperty.cancel_left_of_respectsIso (P:=@SmoothOfRelativeDimension.{0} (n+s)) (iFlat Q),
    iFlat_over,←proj_fac Q U h,Nat.add_comm]
  have := smoothProj Q U h
  have := smoothPoly k n
  exact inferInstanceAs (SmoothOfRelativeDimension ((s+0)+n) ((proj Q U h ≫ U.ι) ≫ aC k (Fin n)))

end
end AstraElim

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraMatrixGeom
section
section
open CategoryTheory AlgebraicGeometry AstraGWX AstraHermite AstraElim MvPolynomial
open scoped MonoidalCategory
namespace AstraMatrix
noncomputable section

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] {n s : ℕ}
    (M : Matrix I I (R k n)) (b : I → k) (e : I ≃ Fin (s+1)) (h : regular M (C ∘ b))
    (U : (aff k (Fin n)).Opens) (d : ∀ x : PrimeSpectrum (R k n), x ∈ U ↔ M.det ∉ x.asIdeal)
set_option maxHeartbeats 1400000 in
def iso : (U : Scheme) ≅ sp (L M) :=
  IsOpenImmersion.isoOfRangeEq U.ι (sm (a M)) (by
    rw [Scheme.Opens.range_ι]
    have r : Set.range (sm (a M)) = {x : PrimeSpectrum (R k n) | M.det ∉ x.asIdeal} :=
      PrimeSpectrum.localization_away_comap_range (L M) M.det
    rw [r]
    exact Set.ext d)
set_option maxHeartbeats 1400000 in
abbrev embed := (iso M U d).hom ≫ sm (hom M b e h)
set_option maxHeartbeats 1400000 in
instance : IsClosedImmersion (sm (hom M b e h)) := IsClosedImmersion.spec_of_surjective _ (sur M b e h)
set_option maxHeartbeats 1400000 in
instance : IsClosedImmersion (embed M b e h U d) := by unfold embed;infer_instance
set_option maxHeartbeats 1400000 in
theorem overK : embed M b e h U d ≫ aC k (Fin (n+(s+1))) = U.ι ≫ aC k (Fin n) := by
  have q : sm (hom M b e h) ≫ aC k (Fin (n+(s+1))) = sm (a M) ≫ aC k (Fin n) := by
    change sm _ ≫ sm C = sm _ ≫ sm C
    rw [← sm_comp,← sm_comp]
    exact congrArg sm (RingHom.ext (homC M b e h))
  rw [embed,Category.assoc,q,← Category.assoc]
  rw [iso,IsOpenImmersion.isoOfRangeEq_hom_fac]
set_option maxHeartbeats 1400000 in
theorem cutEq : cut (Q M b e) (complement (embed M b e h U d)) := by
  have r : Set.range (embed M b e h U d).base = Set.range (sm (hom M b e h)).base := by
    apply Set.ext
    intro t
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨(iso M U d).hom x,rfl⟩
    · rintro ⟨x,rfl⟩
      refine ⟨(iso M U d).inv x,?_⟩
      change (sm (hom M b e h)) ((iso M U d).hom ((iso M U d).inv x)) = _
      apply congrArg (fun t => (sm (hom M b e h)) t)
      rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id];rfl
  intro x
  change x ∉ Set.range (embed M b e h U d).base ↔ _
  rw [r]
  change x ∉ Set.range (PrimeSpectrum.comap (hom M b e h)) ↔ _
  rw [range_comap_of_surjective _ _ (sur M b e h),ker]
  change ¬ Ideal.span (Set.range (Q M b e)) ≤ x.asIdeal ↔ _
  rw [Ideal.span_le]
  simp [Set.range_subset_iff]


end
end AstraMatrix

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraMatrixBudget
section
section
open CategoryTheory AlgebraicGeometry AstraGWX AstraHermite MvPolynomial
open scoped MonoidalCategory
namespace AstraElim
noncomputable section
def Cubics (k : Type) [Field k] [IsAlgClosed k] (N : ℕ) : Prop :=
  ∀ p : R k N, p.totalDegree ≤ 3 → SmoothOfRelativeDimension (N-1) (hyp p) →
    AstraK2.weight k (hyp p) (𝟙_ _) (6*5^N)
end
end AstraElim
namespace AstraMatrix
noncomputable section

variable {k I : Type} [Field k] [IsAlgClosed k] [Fintype I] [DecidableEq I] {n c : ℕ}
    (M : Matrix I I (R k n)) (b : I → k) (h : regular M (C ∘ b))
    (U : (aff k (Fin n)).Opens) (d : ∀ x : PrimeSpectrum (R k n), x ∈ U ↔ M.det ∉ x.asIdeal)
include h d in
set_option maxHeartbeats 1400000 in
theorem graphBudget [Nonempty I] (hc : Fintype.card I = c) (hM : ∀ i j, (M i j).totalDegree ≤ 1)
    (hn : (2:k) ≠ 0) (hk : AstraElim.Cubics k (n+2*c)) :
    ∃ (i : (U : Scheme) ⟶ aff k (Fin (n+c))) (_ : IsClosedImmersion i),
     U.ι ≫ aC k (Fin n) = i ≫ aC k (Fin (n+c)) ∧ ∀ S : Finset ℤ,
      ∏ q ∈ S, AstraK2.openCard k (n+c) (complement i) (q+1) ≤ 2^(6*5^(2*(n+c)-n)) := by
  cases c with
  | zero => exact (Fintype.card_pos.ne' hc).elim
  | succ s =>
    let e : I ≃ Fin (s+1) := Fintype.equivFinOfCardEq hc
    let i := embed M b e h U d
    refine ⟨i,inferInstance,(overK M b e h U d).symm,?_⟩
    intro S
    have he := cutEq M b e h U d
    rw [show 2*(n+(s+1))-n = n+(s+1)+(s+1) by omega]
    refine AstraElim.cubicBound (Q M b e) _ he hn ?_ S
    rw [show n+2*(s+1) = n+(s+1)+(s+1) by omega] at hk
    exact hk _ (AstraElim.degree _ (quadratic M b e hM)) (AstraElim.smoothCubic _ _ he)

end
end AstraMatrix

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSliceBudget
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale AlgebraicGeometry.Scheme
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraElim AstraK2
namespace AstraPencil
noncomputable section

set_option maxHeartbeats 1400000 in
theorem addRow (a : ℤ → ℕ) (m : ℤ) (b d : ℕ)
    (hl : ∀ i < m, a i ≤ 1) (hm : a m ≤ 2^b)
    (hh : ∀ S : Finset ℤ, (∀ i ∈ S, m < i) → (∏ i ∈ S, a i) ≤ 2^d)
    (S : Finset ℤ) : ∏ i ∈ S, a i ≤ 2^(b+d) := by
  rw [pow_add,← Finset.prod_filter_mul_prod_filter_not S (fun i => i ≤ m)]
  refine Nat.mul_le_mul ?_ (hh _ fun i hi => lt_of_not_ge (Finset.mem_filter.mp hi).2)
  by_cases h : m ∈ S
  · have hm' : m ∈ S.filter (fun i => i ≤ m) := Finset.mem_filter.mpr ⟨h,le_rfl⟩
    rw [←Finset.mul_prod_erase _ a hm']
    exact (Nat.mul_le_mul hm (Finset.prod_le_one fun i hi =>
      hl i (lt_of_le_of_ne (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2
        (Finset.mem_erase.mp hi).1))).trans (by simp)
  · exact (Finset.prod_le_one fun i hi =>
      hl i (lt_of_le_of_ne (Finset.mem_filter.mp hi).2 (fun e => h (e ▸ (Finset.mem_filter.mp hi).1)))).trans
        (Nat.one_le_pow _ _ (by omega))

variable {k : Type} [Field k] [IsAlgClosed k] {n : ℕ} (p : R k n)


set_option maxHeartbeats 1400000 in
abbrev size (q : ℤ) := Nat.card (geoTwo k (hyp p) q (𝟙_ _))
set_option maxHeartbeats 1400000 in
theorem finiteHyp (hn : (2:k) ≠ 0) (q : ℤ) : Finite (geoTwo k (hyp p) q (𝟙_ _)) := by
  have := powerExponent k hn 0
  have := ftC k (Fin n)
  have := finiteByProper k (AstraPower.R 0) (hyp p)
      (hasConstructibleDirectImages_of_isProper (𝟙 (Spec (.of k))) _) (𝟙_ _) q
  exact Finite.of_equiv _ (pointAny k (AstraPower.R 0) (hyp p) q (𝟙_ _)).toLinearEquiv.toEquiv
set_option maxHeartbeats 1400000 in
theorem middle (U : (AstraElim.sp (Polynomial k)).Opens)
    (h₀ : Set.range (point (0:k)) ⊆ Set.range U.ι)
    (h₁ : Set.range (point (1:k)) ⊆ Set.range U.ι)
    (hn : (2:k) ≠ 0) (m : ℤ)
    (hf : ∀ i : ℤ, i < m → IsZero ((astraH (ModuleCat.{1} (AstraPower.R 0)) (f p U) i).obj (𝟙_ _)))
    (hz : IsZero ((astraH (ModuleCat.{1} (AstraPower.R 0)) (f p U ≫ g U) m).obj (𝟙_ _)))
    [IsLocallyConstantSheaf (((B U h₀).ι)^*[(ModuleCat.{1} (AstraPower.R 0))].obj ((astraH (ModuleCat.{1} (AstraPower.R 0)) (f p U) m).obj (𝟙_ _)))] :
    size p m ≤ 2^(2*3^n-2) := by
  exact (compare p U h₀ h₁ hn m hf hz).trans (by
    simpa using (AstraFermat.quartic k hn n).2 {m})



end
end AstraPencil

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSliceInduction
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale AlgebraicGeometry.Scheme
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraElim
namespace AstraPencil
noncomputable section



set_option maxHeartbeats 1600000 in
def Low : Prop :=
  ∀ {k : Type} [Field k] [IsAlgClosed k] {n : ℕ} (p : R k (n+1)), (2:k) ≠ 0 →
    p.totalDegree ≤ 3 → SmoothOfRelativeDimension n (hyp p) → ∀ i : ℤ, i < n → size p i ≤ 1
set_option maxHeartbeats 1600000 in
def Control : Prop :=
  ∀ {k : Type} [Field k] [IsAlgClosed k] {n : ℕ} (p : R k (n+1)), (2:k) ≠ 0 →
    p.totalDegree ≤ 3 → SmoothOfRelativeDimension n (hyp p) →
    ∃ (U : (sp (Polynomial k)).Opens) (h₀ : Set.range (point (0:k)) ⊆ Set.range U.ι)
       (_ : Set.range (point (1:k)) ⊆ Set.range U.ι),
      (∀ i : ℤ, i < n → IsZero ((astraH (ModuleCat.{1} (AstraPower.R 0)) (f p U) i).obj (𝟙_ _))) ∧
      IsZero ((astraH (ModuleCat.{1} (AstraPower.R 0)) (f p U ≫ g U) n).obj (𝟙_ _)) ∧
      IsLocallyConstantSheaf (((B U h₀).ι)^*[(ModuleCat.{1} (AstraPower.R 0))].obj ((astraH (ModuleCat.{1} (AstraPower.R 0)) (f p U) n).obj (𝟙_ _)))
set_option maxHeartbeats 1600000 in
def TopZero : Prop :=
  ∀ {k : Type} [Field k] [IsAlgClosed k] (p : R k 1), (2:k) ≠ 0 →
    p.totalDegree ≤ 3 → SmoothOfRelativeDimension 0 (hyp p) → ∀ i : ℤ, 0 < i → size p i ≤ 1
set_option maxHeartbeats 1600000 in
def Slice : Prop :=
  ∀ {k : Type} [Field k] [IsAlgClosed k] {n : ℕ} (p : R k (n+2)), (2:k) ≠ 0 →
    p.totalDegree ≤ 3 → SmoothOfRelativeDimension (n+1) (hyp p) →
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (q : R K (n+1)), (2:K) ≠ 0 ∧
      q.totalDegree ≤ 3 ∧ SmoothOfRelativeDimension n (hyp q) ∧
      ∀ i : ℤ, (n:ℤ)+1 < i → size p i ≤ size q (i-2)
set_option maxHeartbeats 1600000 in
theorem sharp (hl : Low) (hc : Control) (ht : TopZero) (hs : Slice) (n : ℕ)
    {k : Type} [Field k] [IsAlgClosed k] (p : R k (n+1)) (hn : (2:k) ≠ 0)
    (hp : p.totalDegree ≤ 3) (hsm : SmoothOfRelativeDimension n (hyp p)) (S : Finset ℤ) :
    ∏ i ∈ S, size p i ≤ 2^(3*3^(n+1)) := by
  induction n generalizing k S with
  | zero =>
    obtain ⟨U,h₀,h₁,hf,hz,hr⟩ := hc p hn hp hsm
    refine (addRow (size p) 0 _ 0 (hl p hn hp hsm)
      (middle p U h₀ h₁ hn _ hf hz) ?_ S).trans (by norm_num)
    intro T hT
    rw [pow_zero]
    exact Finset.prod_le_one fun i hi => ht p hn hp hsm i (hT i hi)
  | succ n ih =>
    obtain ⟨U,h₀,h₁,hf,hz,hr⟩ := hc p hn hp hsm
    obtain ⟨K,_,_,q,hK,hq,hsmq,hle⟩ := hs p hn hp hsm
    refine (addRow (size p) _ _ (3*3^(n+1)) (hl p hn hp hsm)
      (middle p U h₀ h₁ hn _ hf hz) ?_ S).trans ?_
    · intro T hT
      refine (Finset.prod_le_prod (fun i hi => hle i (by simpa using (hT i hi)))).trans ?_
      have inj : Function.Injective (fun i : ℤ => i-2) := by intro i j h; dsimp at h; omega
      have w := ih q hK hq hsmq (T.image fun i => i-2)
      rwa [Finset.prod_image inj.injOn] at w
    · apply Nat.pow_le_pow_right (by omega)
      rw [pow_succ _ (n+1)]
      omega
set_option maxHeartbeats 1600000 in
theorem cubics (hl : Low) (hc : Control) (ht : TopZero) (hs : Slice)
    (k : Type) [Field k] [IsAlgClosed k] (hn : (2:k) ≠ 0) (n : ℕ) :
    Cubics k (n+1) := by
  intro p hp hsm
  refine ⟨finiteHyp p hn,fun S => (sharp hl hc ht hs n p hn hp hsm S).trans ?_⟩
  exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _))


end
end AstraPencil

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTopZero
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale AlgebraicGeometry.Scheme
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraElim
namespace AstraPencil
noncomputable section



set_option maxHeartbeats 1200000 in
theorem card_le {k : Type} [Field k] [IsAlgClosed k] {n : ℕ} (p : R k n) (i : ℤ)
    (h : IsZero ((astraH (ModuleCat.{1} (AstraPower.R 0)) (hyp p) i).obj (𝟙_ _))) : size p i ≤ 1 := by
  let G := Sheaf.Γ (Spec (.of k)).smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0))
  have b := G.map_isZero h
  have z := IsZero.iff_id_eq_zero _ |>.mp b
  letI : Subsingleton (AstraK2.geoTwo k (hyp p) i (𝟙_ _)) := by
    constructor
    intro x y
    exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom z) x).trans
      (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom z) y).symm
  exact Finite.card_le_one_iff_subsingleton.mpr inferInstance
set_option maxHeartbeats 1200000 in
theorem finite_zero {k : Type} [Field k] (p : R k 1) (hsm : SmoothOfRelativeDimension 0 (hyp p)) :
    IsFinite (hyp p) := by
  have e : hyp p = sm (a p) := by
    change sm (mk p) ≫ sm MvPolynomial.C = _
    rw [←sm_comp]
  have t := (Etale.iff_smoothOfRelativeDimension_zero _).mpr hsm
  rw [e,sm,HasRingHomProperty.Spec_iff (P:=@Etale)] at t
  have he : Algebra.Etale k (S p) := RingHom.etale_algebraMap.mp t
  have := Algebra.FormallyUnramified.finite_of_free k (S p)
  rw [e,sm,IsFinite.SpecMap_iff]
  exact (RingHom.finite_algebraMap (A := k) (B := S p)).mpr this
set_option maxHeartbeats 1200000 in
theorem topZero : TopZero := by
  intro k _ _ p _ _ hsm i hi
  have := finite_zero p hsm
  apply card_le
  let E := ((hyp p)_*[(ModuleCat.{1} (AstraPower.R 0))]).obj (𝟙_ _)
  exact IsZero.of_iso (DerivedCategory.isZero_of_isLE ((sing (AstraPower.R 0) _).obj E) 0 i hi)
    ((DerivedCategory.homologyFunctor _ i).mapIso (propPush (AstraPower.R 0) (hyp p) (𝟙_ _)))

end
end AstraPencil

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraPunctured
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale AlgebraicGeometry.Scheme
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraElim
namespace AstraPencil
noncomputable section



set_option maxHeartbeats 1800000 in
theorem lisseClosed (Y : Scheme) :
    AstraGWX.Closed (fun F : Sheaf Y.smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)) => IsFiniteLocallyConstantSheaf F) :=
  ⟨fun f _ _ => IsFiniteLocallyConstantSheaf.kernel f,
    fun f _ _ => IsFiniteLocallyConstantSheaf.cokernel f,
    fun _ he _ _ => IsFiniteLocallyConstantSheaf.of_shortExact he⟩
variable {X Y Z S : Scheme} (g : Y ⟶ S) [IsProper g]
    (b : Z ⟶ Y) [IsClosedImmersion b] (j : X ⟶ Y) [IsOpenImmersion j] [QuasiCompact j]
    (hr : Set.range b.base = (Set.range j.base)ᶜ)
include hr in
set_option maxHeartbeats 1800000 in
theorem punctured [HasCompactification (j ≫ g)]
    (hg : ∀ q : ℤ, IsFiniteLocallyConstantSheaf ((astraH (ModuleCat.{1} (AstraPower.R 0)) g q).obj (𝟙_ _)))
    (hb : ∀ q : ℤ, IsFiniteLocallyConstantSheaf ((astraH (ModuleCat.{1} (AstraPower.R 0)) (b ≫ g) q).obj (𝟙_ _)))
    (q : ℤ) :
    IsFiniteLocallyConstantSheaf ((astraH (ModuleCat.{1} (AstraPower.R 0)) (j ≫ g) q).obj (𝟙_ _)) := by
  obtain ⟨v⟩ := finTotal (AstraPower.R 0) b g (𝟙_ _)
  have hz (i : ℤ) : IsFiniteLocallyConstantSheaf ((astraH (ModuleCat.{1} (AstraPower.R 0)) g i).obj ((b)_*[(ModuleCat.{1} (AstraPower.R 0))].obj (𝟙_ _))) := by
    have := hb i
    exact IsFiniteLocallyConstantSheaf.of_iso (F := (astraH (ModuleCat.{1} (AstraPower.R 0)) (b ≫ g) i).obj (𝟙_ _))
      ((DerivedCategory.homologyFunctor _ i).mapIso v)
  let d := Functor.LaxMonoidal.ε (b)_*[(ModuleCat.{1} (AstraPower.R 0))]
  have : Epi d := closedEpi b (AstraPower.R 0)
  let sc := ShortComplex.mk (kernel.ι d) d (kernel.condition d)
  have ses : sc.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel sc (kernelIsKernel d)) inferInstance inferInstance
  have r : Set.range j.base = Set.range (complement b).ι.base := by
    rw [Scheme.Opens.range_ι]
    change _ = (Set.range b.base)ᶜ
    rw [hr,compl_compl]
  have hk : IsFiniteLocallyConstantSheaf ((astraH (ModuleCat.{1} (AstraPower.R 0)) g q).obj (kernel d)) :=
    (astraFront (ModuleCat.{1} (AstraPower.R 0)) g ses q).center (lisseClosed S) (hg _) (hz _) (hg _) (hz _)
  obtain ⟨o⟩ := openTotal (AstraPower.R 0) j g (𝟙_ _)
  exact IsFiniteLocallyConstantSheaf.of_iso
    ((astraH (ModuleCat.{1} (AstraPower.R 0)) g q).mapIso (kernelJ b (AstraPower.R 0) j r) ≪≫ (DerivedCategory.homologyFunctor _ q).mapIso o.symm)

end
end AstraPencil

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraPencilApply
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale AlgebraicGeometry.Scheme
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraElim
namespace AstraPencil
noncomputable section



set_option maxHeartbeats 1550000 in
def CompactPair {X S : Scheme} (d : X ⟶ S) : Prop :=
  ∃ (Y Z : Scheme) (g : Y ⟶ S) (j : X ⟶ Y) (b : Z ⟶ Y),
    IsOpenImmersion j ∧ IsClosedImmersion b ∧ Set.range b.base = (Set.range j.base)ᶜ ∧
    j ≫ g = d ∧ IsProper g ∧ Smooth g ∧ Smooth (b ≫ g)
set_option maxHeartbeats 1550000 in
theorem onGood {k : Type} [Field k] [IsAlgClosed k] {X S : Scheme}
    (a : S ⟶ Spec (.of k)) [LocallyOfFiniteType a] [QuasiCompact a]
    (hn : (2:k) ≠ 0) (d : X ⟶ S) [HasCompactification d] [QuasiCompact d]
    (h : CompactPair d) (q : ℤ) : IsFiniteLocallyConstantSheaf ((astraH (ModuleCat.{1} (AstraPower.R 0)) d q).obj (𝟙_ _)) := by
  obtain ⟨Y,Z,e,j,b,hj,hb,hr,rfl,he,hs,ht⟩ := h
  have : QuasiCompact j := QuasiCompact.of_comp j e
  exact punctured e b j hr (properAll a e hn) (properAll a (b ≫ e) hn) q
variable {k : Type} [Field k] [IsAlgClosed k] {n : ℕ}
    (p : R k n) (U : (sp (Polynomial k)).Opens)
    (h₀ : Set.range (point (0:k)) ⊆ Set.range U.ι)
set_option maxHeartbeats 1550000 in
theorem lisseOn (hn : (2:k) ≠ 0) (h : CompactPair (f p U ∣_ B U h₀)) (q : ℤ) :
    IsLocallyConstantSheaf (((B U h₀).ι)^*[(ModuleCat.{1} (AstraPower.R 0))].obj ((astraH (ModuleCat.{1} (AstraPower.R 0)) (f p U) q).obj (𝟙_ _))) := by
  let v := (B U h₀).ι
  let d := f p U ∣_ B U h₀
  have sq := (isPullback_morphismRestrict (f p U) (B U h₀)).flip
  have : HasCompactification d := HasCompactification.of_isPullback sq
  have : QuasiCompact (f p U) :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) (isPullback_morphismRestrict (π p) U).flip
      (inferInstance : QuasiCompact (π p))
  have : QuasiCompact d := MorphismProperty.of_isPullback (P := @QuasiCompact) sq this
  obtain ⟨i⟩ := fiberObj (AstraPower.R 0) sq (𝟙_ _) q
  have l := onGood (v ≫ g U) hn d h q
  exact IsLocallyConstantSheaf.of_iso (F := (astraH (ModuleCat.{1} (AstraPower.R 0)) d q).obj (𝟙_ _))
    ((astraH (ModuleCat.{1} (AstraPower.R 0)) d q).mapIso (Functor.Monoidal.εIso _) ≪≫ i.symm)


end
end AstraPencil

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraQuarticPB
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AstraPencil
namespace AstraQuarticPencil
noncomputable section

variable {S T X Y : Scheme.{0}}
set_option maxHeartbeats 1200000 in
lemma rangePB {u : X ⟶ Y} {v : X ⟶ T} {f : Y ⟶ S} {g : T ⟶ S}
    (sq : IsPullback u v f g) : Set.range v = g ⁻¹' Set.range f := by
  rw [← Scheme.Pullback.range_snd, ← sq.isoPullback_hom_snd]
  change Set.range ((pullback.snd f g) ∘ sq.isoPullback.hom) = _
  rw [Set.range_comp,Set.range_eq_univ.mpr (show Function.Surjective sq.isoPullback.hom from sq.isoPullback.hom.homeomorph.surjective),Set.image_univ]
set_option maxHeartbeats 1200000 in
lemma pairPB {u : X ⟶ Y} {v : X ⟶ T} {f : Y ⟶ S} {g : T ⟶ S}
    (sq : IsPullback u v f g) (h : CompactPair f) : CompactPair v := by
  obtain ⟨P,Z,d,j,b,hj,hb,hr,he,hd,hs,ht⟩ := h
  let e := pullback.fst d g
  let w := pullback.snd d g
  let j' : X ⟶ pullback d g := pullback.lift (u ≫ j) v (by rw [Category.assoc,he,sq.w])
  have h₀ : IsPullback e w d g := IsPullback.of_hasPullback d g
  have hj'e : u ≫ j = j' ≫ e := (pullback.lift_fst _ _ _).symm
  have hj'w : j' ≫ w = v := pullback.lift_snd _ _ _
  have hj' : IsPullback u j' j e := (h₀.paste_vert_iff hj'e).mp (by rwa [he,hj'w])
  have hb' := (IsPullback.of_hasPullback b e).paste_vert h₀
  refine ⟨_,_,w,j',pullback.snd b e,
    MorphismProperty.of_isPullback (P:=@IsOpenImmersion) hj' hj,inferInstance,?_,hj'w,
    MorphismProperty.of_isPullback (P:=@IsProper) h₀ hd,
    MorphismProperty.of_isPullback (P:=@Smooth) h₀ hs,
    MorphismProperty.of_isPullback (P:=@Smooth) hb' ht⟩
  change Set.range b = (Set.range j)ᶜ at hr
  rw [Scheme.Pullback.range_snd,rangePB hj',hr]
  rfl
set_option maxHeartbeats 1200000 in
lemma pairIso {f : Y ⟶ S} {u : X ⟶ Y} [IsIso u] (h : CompactPair f) :
    CompactPair (u ≫ f) := by
  obtain ⟨P,Z,d,j,b,hj,hb,hr,he,hd,hs,ht⟩ := h
  refine ⟨_,_,d,u ≫ j,b,inferInstance,hb,?_,by rw [Category.assoc,he],hd,hs,ht⟩
  change Set.range b = (Set.range (j ∘ u))ᶜ
  rw [Set.range_comp, Set.range_eq_univ.mpr (show Function.Surjective u from u.homeomorph.surjective),Set.image_univ]
  exact hr


end
end AstraQuarticPencil

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraCubicReduce
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale AlgebraicGeometry.Scheme
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX AstraHermite AstraElim
namespace AstraPencil
noncomputable section



set_option maxHeartbeats 1150000 in
def PencilGood : Prop :=
  ∀ {k : Type} [Field k] [IsAlgClosed k] {n : ℕ} (p : R k (n+1)), (2:k) ≠ 0 →
    p.totalDegree ≤ 3 → SmoothOfRelativeDimension n (hyp p) →
    ∃ (U : (sp (Polynomial k)).Opens) (h₀ : Set.range (point (0:k)) ⊆ Set.range U.ι)
       (_ : Set.range (point (1:k)) ⊆ Set.range U.ι), CompactPair (f p U ∣_ B U h₀)
set_option maxHeartbeats 1150000 in
def FamilyLow : Prop :=
  ∀ {k : Type} [Field k] [IsAlgClosed k] {n : ℕ} (p : R k (n+1)), (2:k) ≠ 0 →
    ∀ U : (sp (Polynomial k)).Opens,
      (∀ i : ℤ, i < n → IsZero ((astraH (ModuleCat.{1} (AstraPower.R 0)) (f p U) i).obj (𝟙_ _))) ∧
      IsZero ((astraH (ModuleCat.{1} (AstraPower.R 0)) (f p U ≫ g U) n).obj (𝟙_ _))
set_option maxHeartbeats 1150000 in
theorem control (h : FamilyLow) (hg : PencilGood) : Control := by
  intro k _ _ n p hn hd hs
  obtain ⟨U,h₀,h₁,hc⟩ := hg p hn hd hs
  exact ⟨U,h₀,h₁,(h p hn U).1,(h p hn U).2,lisseOn p U h₀ hn hc n⟩
set_option maxHeartbeats 1150000 in
theorem low (h : FamilyLow) : Low := by
  intro k _ _ n p hn _ _ i hi
  have h₀ : Set.range (point (0:k)) ⊆ Set.range (⊤ : (sp (Polynomial k)).Opens).ι := by
    rw [Scheme.Opens.range_ι]
    exact Set.subset_univ _
  obtain ⟨v,sq⟩ := restricted p ⊤ h₀ (zeroSquare p)
  obtain ⟨e⟩ := fiberObj (AstraPower.R 0) sq (𝟙_ _) i
  apply card_le
  exact IsZero.of_iso (((sec ⊤ 0 h₀)^*[(ModuleCat.{1} (AstraPower.R 0))]).map_isZero ((h p hn ⊤).1 i hi))
    ((astraH (ModuleCat.{1} (AstraPower.R 0)) (hyp p) i).mapIso (Functor.Monoidal.εIso (v)^*[(ModuleCat.{1} (AstraPower.R 0))]) ≪≫ e.symm)
set_option maxHeartbeats 1150000 in
theorem reduce (h : FamilyLow) (hg : PencilGood) (hs : Slice)
    (k : Type) [Field k] [IsAlgClosed k] (hn : (2:k) ≠ 0) (n : ℕ) :
    Cubics k (n+1) := cubics (low h) (control h hg) topZero hs k hn n



end
end AstraPencil

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraQuarticOpen
section
section
open CategoryTheory AlgebraicGeometry AstraElim AstraPencil
namespace AstraQuarticPencil
noncomputable section

variable {k : Type} [Field k] {n : ℕ}
  (p : MvPolynomial (Fin n) k)

set_option maxHeartbeats 1000000 in
lemma affine_chart : slice n 1 (q p) = pencil p := by
  rw [q, affine, pencil]
  simp [AstraFermat.d]
set_option maxHeartbeats 1000000 in
lemma range_basic (z : k) (F : Polynomial k) (h : Polynomial.eval z F ≠ 0) :
    Set.range (point z) ⊆ Set.range
      (show (sp (Polynomial k)).Opens from PrimeSpectrum.basicOpen F).ι := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨x,rfl⟩
  change ev z F ∉ (x : PrimeSpectrum k).asIdeal
  exact fun hmem => (x : PrimeSpectrum k).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem (show IsUnit (ev z F) from isUnit_iff_ne_zero.mpr h))

set_option maxHeartbeats 1000000 in
lemma outside_zero (U : (sp (Polynomial k)).Opens)
    (h₀ : Set.range (point (0:k)) ⊆ Set.range U.ι) (x : (B U h₀ : Scheme)) :
    Polynomial.X ∉ (U.ι ((B U h₀).ι x) : PrimeSpectrum (Polynomial k)).asIdeal := by
  let y : PrimeSpectrum (Polynomial k) := U.ι ((B U h₀).ι x)
  intro hx
  change Polynomial.X ∈ y.asIdeal at hx
  have le : (RingHom.ker (ev (0:k))) ≤ y.asIdeal := by
    intro F hF
    have hz : Polynomial.eval 0 F = 0 := hF
    have dvd := Polynomial.X_sub_C_dvd_sub_C_eval (p:=F) (a:=(0:k))
    rw [hz,map_zero,sub_zero,sub_zero] at dvd
    exact Ideal.mem_of_dvd _ dvd hx
  obtain ⟨v,hv⟩ : y ∈ Set.range (point (0:k)) := by
    change y ∈ Set.range (PrimeSpectrum.comap (ev (0:k)))
    rw [range_comap_of_surjective _ _
      (show Function.Surjective (ev (0:k)) from fun z => ⟨Polynomial.C z,by simp [ev]⟩)]
    exact le
  have hbad : (B U h₀).ι x ∈ Set.range (sec U (0:k) h₀) := by
    refine ⟨v,U.ι.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, sec_fac]
    exact hv
  exact (show (B U h₀).ι x ∉ Set.range (sec U (0:k) h₀) from x.property) hbad

set_option maxHeartbeats 1000000 in
theorem shrink (H : Polynomial k) (hH : Polynomial.eval 1 H = 1) :
    ∃ U : (sp (Polynomial k)).Opens, ∃ h₀ : Set.range (point (0:k)) ⊆ Set.range U.ι,
      Set.range (point (1:k)) ⊆ Set.range U.ι ∧ ∀ x : (B U h₀ : Scheme),
      Polynomial.X * H ∉ (U.ι ((B U h₀).ι x) : PrimeSpectrum (Polynomial k)).asIdeal := by
  have hn : H ≠ 0 := by intro hz; simp [hz] at hH
  obtain ⟨F,hF,hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd H hn 0
  rw [map_zero,sub_zero] at hF hnd
  have h0 : Polynomial.eval 0 F ≠ 0 := fun h =>
    hnd (by simpa [h] using Polynomial.X_sub_C_dvd_sub_C_eval (p:=F) (a:=(0:k)))
  have h1 : Polynomial.eval 1 F ≠ 0 := by
    rw [hF] at hH
    simpa using (show Polynomial.eval 1 F = 1 by simpa using hH).trans_ne one_ne_zero
  refine ⟨PrimeSpectrum.basicOpen F,range_basic _ _ h0,range_basic _ _ h1,?_⟩
  intro x
  let U : (sp (Polynomial k)).Opens := PrimeSpectrum.basicOpen F
  let y : PrimeSpectrum (Polynomial k) := U.ι ((B U (range_basic _ _ h0)).ι x)
  have hX := outside_zero U (range_basic _ _ h0) x
  have hFi : F ∉ y.asIdeal := ((B U (range_basic _ _ h0)).ι x).property
  change Polynomial.X ∉ y.asIdeal at hX
  change Polynomial.X * H ∉ y.asIdeal
  rw [hF]
  exact y.isPrime.mul_notMem hX (y.isPrime.mul_notMem (fun e => hX (y.isPrime.mem_of_pow_mem _ e)) hFi)

end
end AstraQuarticPencil

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraQuarticTransport
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial AstraElim
open AstraPencil
namespace AstraQuarticPencil
noncomputable section



variable {k : Type} [Field k] {n : ℕ} (p : MvPolynomial (Fin n) k)
    (H : Polynomial k)
set_option maxHeartbeats 1200000 in
theorem transportPair
    (hH : Polynomial.eval 1 H = 1)
    (h : CompactPair (sm (a (map (algebraMap (Polynomial k)
      (Localization.Away (Polynomial.X * H))) (pencil p))))) :
    ∃ (U : (sp (Polynomial k)).Opens) (h₀ : Set.range (point (0:k)) ⊆ Set.range U.ι)
      (_ : Set.range (point (1:k)) ⊆ Set.range U.ι), CompactPair (f p U ∣_ B U h₀) := by
  obtain ⟨U,h₀,h₁,hU⟩ := shrink H hH
  refine ⟨U,h₀,h₁,?_⟩
  let d := Polynomial.X * H
  let A := Localization.Away d
  let ρ := algebraMap (Polynomial k) A
  let w := (B U h₀).ι ≫ U.ι
  have hw : Set.range w ⊆ Set.range (sm ρ) := by
    rintro _ ⟨x,rfl⟩
    have hx : (w x : PrimeSpectrum (Polynomial k)) ∈
        Set.range (PrimeSpectrum.comap (algebraMap (Polynomial k) (Localization.Away d))) :=
      (Set.ext_iff.mp (PrimeSpectrum.localization_away_comap_range (Localization.Away d) d)
        (w x)).2 (hU x)
    exact hx
  have : IsOpenImmersion (sm ρ) :=
    IsOpenImmersion.of_isLocalization (S:=A) d
  let v := IsOpenImmersion.lift (sm ρ) w hw
  have hv : v ≫ sm ρ = w := IsOpenImmersion.lift_fac _ _ _
  have s : IsPullback (sm (base (pencil p) ρ _ rfl)) (sm (a (map ρ (pencil p)))) (π p) (sm ρ) :=
    (isPullback_SpecMap_of_isPushout _ _ _ _ (push (pencil p) ρ _ rfl)).flip
  have t : IsPullback _ (f p U ∣_ B U h₀) (π p) w :=
    (isPullback_morphismRestrict (f p U) (B U h₀)).flip.paste_horiz (isPullback_morphismRestrict (π p) U).flip
  rw [←hv] at t
  exact pairPB (t.of_right' s) h

end
end AstraQuarticPencil

end
end
