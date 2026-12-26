import Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraFiberObj
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.Coset.Card
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.LowerShriekComposition
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.SetTheory.Cardinal.Finite
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.UnitCompVanishing
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.UpperLowerStar.ConstantSheaf
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.UpperLowerStar.Forget
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.ForgetModuleCohomology
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.EtaleModuleCohomologyForget
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.EtaleSheafHExtDerivedComparison
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Sites.Kummer
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Etale.Derived.Point
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTower
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
namespace AstraGWX
universe u
noncomputable section

variable {X V : Scheme.{u}} [ConnectedSpace V]
  [HasExt.{u+1} (Sheaf V.smallEtaleTopology AddCommGrpCat.{u+1})]
variable (R : Type (u+1)) [CommRing R] (p : X ⟶ V) [HasCompactification p]



set_option maxHeartbeats 1200000 in
theorem constantTower
    (E : ℕ → Sheaf X.smallEtaleTopology (ModuleCat.{u+1} R))
    (N : ℕ) (t : ℤ)
    (h1 : ∀ F : Sheaf V.smallEtaleTopology (ModuleCat.{u+1} R),
      Sheaf.IsConstant V.smallEtaleTopology F →
      Subsingleton (Sheaf.H ((astraForget R V).obj F) 1))
    (inc : ∀ m, m < N → (E m ⟶ E (m+1)))
    (red : ∀ m, m < N → (E (m+1) ⟶ E 0))
    (zero : ∀ m (h : m < N), inc m h ≫ red m h = 0)
    (ses : ∀ m (h : m < N), (ShortComplex.mk _ _ (zero m h)).ShortExact)
    (base : ∀ q : ℤ, t ≤ q → Sheaf.IsConstant V.smallEtaleTopology
       ((astraH (ModuleCat.{u+1} R) p q).obj (E 0))) :
    ∀ m ≤ N, ∀ q : ℤ, t < q → Sheaf.IsConstant V.smallEtaleTopology
       ((astraH (ModuleCat.{u+1} R) p q).obj (E m)) := by
  intro m
  induction m with
  | zero => exact fun _ q hq => base q (by omega)
  | succ m ih =>
    intro hm q hq
    exact (astraCenter (ModuleCat.{u+1} R) p (ses m hm) q).center
      (closedEtale V R h1) (base (q-1) (by omega)) (ih (by omega) q hq)
      (base q (by omega)) (ih (by omega) (q+1) (by omega))
end
end AstraGWX


end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraPower
section
section
open CategoryTheory CategoryTheory.Limits
namespace AstraPower
noncomputable section

variable (R : Type 1) [CommRing R]
set_option maxHeartbeats 1000000 in
def tors (m : ℕ) : Submodule R R :=
  { carrier := {x | (2:R)^(m+1)*x = 0}
    , zero_mem' := mul_zero _
    , add_mem' {x y} hx hy := by change _ * (x+y) = 0; rw [mul_add,hx,hy,add_zero]
    , smul_mem' a x hx := by change _ * (a*x) = 0; rw [mul_left_comm, hx, mul_zero] }
set_option maxHeartbeats 1000000 in
def E (m : ℕ) := ModuleCat.of R (tors R m)
set_option maxHeartbeats 1000000 in
def inc (m : ℕ) : E R m ⟶ E R (m+1) :=
  ModuleCat.ofHom (Submodule.inclusion (show tors R m ≤ tors R (m+1) from by
    intro x h
    change (2:R)^(m+1+1)*x = 0
    rw [pow_succ', mul_assoc,h,mul_zero]))
set_option maxHeartbeats 1000000 in
def red (m : ℕ) : E R (m+1) ⟶ E R 0 :=
  ModuleCat.ofHom (LinearMap.codRestrict (tors R 0) ((2:R)^(m+1) • (tors R (m+1)).subtype)
    (fun x => by
      change (2:R)^(0+1)*((2:R)^(m+1)*x.val) = 0
      rw [pow_one, ← mul_assoc, ← pow_succ']
      exact x.property))
set_option maxHeartbeats 1000000 in
lemma comp (m : ℕ) : inc R m ≫ red R m = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Subtype.ext x.property
variable (N : ℕ) [CharP R (2^(N+1))] (gen : ∀ x : R, ∃ n : ℕ, (n:R) = x)
include gen in
set_option maxHeartbeats 1000000 in
lemma tors_one (x : R) (hx : (2:R)*x = 0) : ∃ y : R, (2:R)^N * y = x := by
  obtain ⟨n,rfl⟩ := gen x
  have h : 2^(N+1) ∣ 2*n := (CharP.cast_eq_zero_iff R _ _).mp (by push_cast; exact hx)
  rw [pow_succ', Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at h
  obtain ⟨a,rfl⟩ := h
  exact ⟨a, by push_cast; rfl⟩
include gen in
set_option maxHeartbeats 1000000 in
theorem seq (m : ℕ) (hm : m < N) : (ShortComplex.mk _ _ (comp R m)).ShortExact := by
  apply ModuleCat.shortComplex_shortExact
  · intro x
    change red R m x = 0 ↔ x ∈ Set.range (inc R m)
    constructor
    · intro h
      exact ⟨⟨x.val, congrArg Subtype.val h⟩,rfl⟩
    · rintro ⟨y,rfl⟩
      exact Subtype.ext y.property
  · intro x y h
    exact Subtype.ext (congrArg (fun z : tors R (m+1) => z.val) h)
  · intro x
    have hx : (2:R)*x.val = 0 := by simpa only [pow_one] using
      (show (2:R)^1*x.val = 0 from x.property)
    obtain ⟨a,ha⟩ := tors_one R N gen x.val hx
    let z := (2:R)^(N-(m+1))*a
    have hz : (2:R)^(m+1)*z = x.val := by
      unfold z
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hm, ha]
    refine ⟨⟨z,?_⟩,Subtype.ext hz⟩
    change (2:R)^(m+1+1)*z = 0
    rw [pow_succ',mul_assoc,hz,hx]

end
end AstraPower

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraPowerIso
section
section
open CategoryTheory
namespace AstraPower
noncomputable section

variable (N : ℕ)
set_option maxHeartbeats 1200000 in
abbrev Z (m : ℕ) := ULift.{1} (ZMod m)
set_option maxHeartbeats 1200000 in
abbrev R := Z (2^(N+1))
set_option maxHeartbeats 1200000 in
def φ : R N →+* Z 2 := ULift.ringEquiv.symm.toRingHom.comp
  ((ZMod.castHom (dvd_pow_self (2:ℕ) (Nat.succ_ne_zero N)) (ZMod 2)).comp ULift.ringEquiv.toRingHom)
set_option maxHeartbeats 1200000 in
lemma gen {m : ℕ} [NeZero m] (x : Z m) : ∃ n : ℕ, (n : Z m) = x := by
  refine ⟨x.down.val, ?_⟩
  apply (ULift.ringEquiv : Z m ≃+* ZMod m).injective
  rw [map_natCast]
  exact ZMod.natCast_zmod_val _
set_option maxHeartbeats 1200000 in
def B := (ModuleCat.restrictScalars.{1} (φ N)).obj (ModuleCat.of (Z 2) (Z 2))
set_option maxHeartbeats 1200000 in
def quotient : R N →ₗ[R N] B N where
  toFun x := φ N x
  map_add' x y := map_add _ _ _
  map_smul' x y := by exact map_mul (φ N) x y
set_option maxHeartbeats 1200000 in
def inclusion : R N →ₗ[R N] tors (R N) 0 :=
  LinearMap.codRestrict _ ((2:R N)^N • (LinearMap.id : R N →ₗ[R N] R N)) (fun x => by
    change (2:R N)^1*((2:R N)^N*x) = 0
    rw [pow_one, ← mul_assoc, ← pow_succ']
    have h : (2:R N)^(N+1) = 0 := by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using (CharP.cast_eq_zero (R N) (2^(N+1)))
    rw [h,zero_mul])
set_option maxHeartbeats 1200000 in
def baseIso : B N ≅ E (R N) 0 := by
  have hq : Function.Surjective (quotient N) := by
    intro y
    obtain ⟨a,ha⟩ := gen (m:=2) y
    exact ⟨a, (map_natCast (φ N) a).trans ha⟩
  have hi : Function.Surjective (inclusion N) := by
    intro x
    have hx : (2:R N)*x.val = 0 := by simpa only [pow_one] using
      (show (2:R N)^1*x.val = 0 from x.property)
    obtain ⟨y,hy⟩ := tors_one (R N) N gen x.val hx
    exact ⟨y,Subtype.ext hy⟩
  have he : LinearMap.ker (quotient N) = LinearMap.ker (inclusion N) := by
    ext x
    obtain ⟨a,rfl⟩ := gen x
    rw [LinearMap.mem_ker,LinearMap.mem_ker,Subtype.ext_iff]
    change φ N (a:R N) = 0 ↔ (2:R N)^N*(a:R N) = 0
    rw [map_natCast, CharP.cast_eq_zero_iff (Z 2) 2, ← (show ((2:ℕ) : R N) = 2 by simp),
      ← Nat.cast_pow, ← Nat.cast_mul, CharP.cast_eq_zero_iff (R N) (2^(N+1)), pow_succ,
      Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by decide : 0<2))]
  exact (((quotient N).quotKerEquivOfSurjective hq).symm.trans
    ((Submodule.quotEquivOfEq _ _ he).trans
      ((inclusion N).quotKerEquivOfSurjective hi))).toModuleIso
set_option maxHeartbeats 1200000 in
def finalIso : E (R N) N ≅ ModuleCat.of (R N) (R N) := by
  have h : Function.Bijective (tors (R N) N).subtype := by
    refine ⟨Subtype.val_injective, fun x => ⟨⟨x,?_⟩,rfl⟩⟩
    change (2:R N)^(N+1)*x = 0
    have hz : (2:R N)^(N+1) = 0 := by simpa only [Nat.cast_pow,Nat.cast_ofNat] using (CharP.cast_eq_zero (R N) (2^(N+1)))
    rw [hz,zero_mul]
  exact (LinearEquiv.ofBijective (tors (R N) N).subtype h).toModuleIso


end
end AstraPower

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraEdge
section
section
open CategoryTheory Limits Pretriangulated
open scoped CategoryTheory.Functor
namespace AstraEdge
noncomputable section
variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (R : DerivedCategory C ⥤ DerivedCategory D) [R.CommShift ℤ] [R.IsTriangulated]



set_option maxHeartbeats 1500000 in
def singleShift (M : C) (a j : ℤ) :
    ((DerivedCategory.homologyFunctor) D j).obj (R.obj (((DerivedCategory.singleFunctor) C a).obj M)) ≅
      ((DerivedCategory.homologyFunctor) D (j - a)).obj (R.obj (((DerivedCategory.singleFunctor) C 0).obj M)) :=
  ((DerivedCategory.homologyFunctor) D j).mapIso (R.mapIso (((DerivedCategory.singleFunctors C).shiftIso (-a) a 0 (by omega)).app M).symm) ≪≫
  ((DerivedCategory.homologyFunctor) D j).mapIso ((R.commShiftIso (-a)).app (((DerivedCategory.singleFunctor) C 0).obj M)) ≪≫
  (((DerivedCategory.homologyFunctor) D 0).shiftIso (-a) j (j - a) (by omega)).app (R.obj (((DerivedCategory.singleFunctor) C 0).obj M))
variable (d : ℤ)
    (ge : ∀ (K : DerivedCategory C) (m : ℤ), K.IsGE m → (R.obj K).IsGE m)
    (le : ∀ (K : DerivedCategory C) (m : ℤ), K.IsLE m → (R.obj K).IsLE (m+d))
include ge in
set_option maxHeartbeats 1500000 in
lemma lower (n : ℕ) (K : DerivedCategory C) (m i : ℤ) (hm : K.IsGE m)
    (hi : i < m + n) (hd : i < m + d)
    (ac : ∀ j : ℤ, m ≤ j → ∀ p : ℤ, p < d →
      IsZero (((DerivedCategory.homologyFunctor) D p).obj (R.obj (((DerivedCategory.singleFunctor) C 0).obj (((DerivedCategory.homologyFunctor) C j).obj K))))) :
    IsZero (((DerivedCategory.homologyFunctor) D i).obj (R.obj K)) := by
  induction n generalizing K m with
  | zero =>
    have := ge K m hm
    exact DerivedCategory.isZero_of_isGE _ m i (by omega)
  | succ n ih =>
    let t := DerivedCategory.TStructure.t (C := C)
    let T := (t.triangleLTGE (m+1)).obj K
    have hT : T ∈ distTriang _ := t.triangleLTGE_distinguished _ K
    have hRT := R.map_distinguished T hT
    have : T.obj₁.IsLE m := t.isLE_of_le _ (m+1-1) m (by omega)
    have : T.obj₁.IsGE m := (inferInstance : ((t.truncLT (m+1)).obj K).IsGE m)
    obtain ⟨A,⟨e⟩⟩ := T.obj₁.exists_iso_singleFunctor_obj_of_isGE_of_isLE m
    have : IsIso (((DerivedCategory.homologyFunctor) C m).map T.mor₁) := DerivedCategory.isIso_homologyFunctor_map_truncLTι_app K (m+1) m (by omega)
    let em := asIso (((DerivedCategory.homologyFunctor) C m).map T.mor₁)
    let eA : A ≅ ((DerivedCategory.homologyFunctor) C m).obj K := ((DerivedCategory.singleFunctorCompHomologyFunctorIso C m).app A).symm ≪≫
      ((DerivedCategory.homologyFunctor) C m).mapIso e.symm ≪≫ em
    have hz : IsZero (((DerivedCategory.homologyFunctor) D i).obj (R.obj T.obj₁)) :=
      (ac m le_rfl (i-m) (by omega)).of_iso
        (((DerivedCategory.homologyFunctor) D i).mapIso (R.mapIso (e ≪≫ ((DerivedCategory.singleFunctor) C m).mapIso eA)) ≪≫ singleShift R _ m i)
    have ht : IsZero (((DerivedCategory.homologyFunctor) D i).obj (R.obj T.obj₃)) := by
      refine ih T.obj₃ (m+1) inferInstance (by omega) (by omega) ?_
      intro j hj p hp
      have : IsIso (((DerivedCategory.homologyFunctor) C j).map T.mor₂) := DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app K (m+1) j hj
      exact (ac j (by omega) p hp).of_iso (((DerivedCategory.homologyFunctor) D p).mapIso
        (R.mapIso (((DerivedCategory.singleFunctor) C 0).mapIso (asIso (((DerivedCategory.homologyFunctor) C j).map T.mor₂)).symm)))
    have : Mono (((DerivedCategory.homologyFunctor) D i).map (R.map T.mor₂)) :=
      (((DerivedCategory.homologyFunctor) D 0).homologySequence_mono_shift_map_mor₂_iff _ hRT i).2 (hz.eq_of_src _ _)
    rw [IsZero.iff_id_eq_zero]
    exact (cancel_mono (((DerivedCategory.homologyFunctor) D i).map (R.map T.mor₂))).mp (ht.eq_of_tgt _ _)
include ge le in
set_option maxHeartbeats 1500000 in
theorem edge (K : DerivedCategory C) (q : ℤ)
    (ac : ∀ j : ℤ, q < j → ∀ p : ℤ, p < d →
      IsZero (((DerivedCategory.homologyFunctor) D p).obj (R.obj (((DerivedCategory.singleFunctor) C 0).obj (((DerivedCategory.homologyFunctor) C j).obj K))))) :
    Nonempty (((DerivedCategory.homologyFunctor) D (q+d)).obj (R.obj K) ≅
      ((DerivedCategory.homologyFunctor) D d).obj (R.obj (((DerivedCategory.singleFunctor) C 0).obj (((DerivedCategory.homologyFunctor) C q).obj K)))) := by
  let t := DerivedCategory.TStructure.t (C := C)
  let T := (t.triangleLTGE (q+1)).obj K
  have hT : T ∈ distTriang _ := t.triangleLTGE_distinguished _ K
  have hRT := R.map_distinguished T hT
  have hz (i : ℤ) (hi : i ≤ q+d) : IsZero (((DerivedCategory.homologyFunctor) D i).obj (R.obj T.obj₃)) := by
    refine lower R d ge d.toNat T.obj₃ (q+1) i inferInstance (by omega) (by omega) ?_
    intro j hj p hp
    have : IsIso (((DerivedCategory.homologyFunctor) C j).map T.mor₂) := DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app K (q+1) j hj
    exact (ac j (by omega) p hp).of_iso (((DerivedCategory.homologyFunctor) D p).mapIso
      (R.mapIso (((DerivedCategory.singleFunctor) C 0).mapIso (asIso (((DerivedCategory.homologyFunctor) C j).map T.mor₂)).symm)))
  have : Mono (((DerivedCategory.homologyFunctor) D (q+d)).map (R.map T.mor₁)) :=
    (((DerivedCategory.homologyFunctor) D 0).homologySequence_mono_shift_map_mor₁_iff _ hRT (q+d-1) (q+d) (by omega)).2
      ((hz _ (by omega)).eq_of_src _ _)
  have : Epi (((DerivedCategory.homologyFunctor) D (q+d)).map (R.map T.mor₁)) :=
    (((DerivedCategory.homologyFunctor) D 0).homologySequence_epi_shift_map_mor₁_iff _ hRT (q+d)).2 ((hz _ le_rfl).eq_of_tgt _ _)
  have : IsIso (((DerivedCategory.homologyFunctor) D (q+d)).map (R.map T.mor₁)) := isIso_of_mono_of_epi _
  let L := T.obj₁
  have : L.IsLE q := t.isLE_of_le _ (q+1-1) q (by omega)
  let U := (t.triangleLTGE q).obj L
  have hU : U ∈ distTriang _ := t.triangleLTGE_distinguished _ L
  have hRU := R.map_distinguished U hU
  have := le U.obj₁ (q-1) inferInstance
  have hv (i : ℤ) (hi : q+d ≤ i) := DerivedCategory.isZero_of_isLE (R.obj U.obj₁) (q-1+d) i (by omega)
  have : Mono (((DerivedCategory.homologyFunctor) D (q+d)).map (R.map U.mor₂)) :=
    (((DerivedCategory.homologyFunctor) D 0).homologySequence_mono_shift_map_mor₂_iff _ hRU (q+d)).2 ((hv _ le_rfl).eq_of_src _ _)
  have : Epi (((DerivedCategory.homologyFunctor) D (q+d)).map (R.map U.mor₂)) :=
    (((DerivedCategory.homologyFunctor) D 0).homologySequence_epi_shift_map_mor₂_iff _ hRU (q+d) (q+d+1) rfl).2 ((hv _ (by omega)).eq_of_tgt _ _)
  have : IsIso (((DerivedCategory.homologyFunctor) D (q+d)).map (R.map U.mor₂)) := isIso_of_mono_of_epi _
  have : U.obj₃.IsLE q := (inferInstance : ((t.truncGE q).obj L).IsLE q)
  obtain ⟨A,⟨e⟩⟩ := U.obj₃.exists_iso_singleFunctor_obj_of_isGE_of_isLE q
  have : IsIso (((DerivedCategory.homologyFunctor) C q).map U.mor₂) := DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app L q q le_rfl
  have : IsIso (((DerivedCategory.homologyFunctor) C q).map T.mor₁) := DerivedCategory.isIso_homologyFunctor_map_truncLTι_app K (q+1) q (by omega)
  let eqT := asIso (((DerivedCategory.homologyFunctor) C q).map T.mor₁)
  let eqU := asIso (((DerivedCategory.homologyFunctor) D (q+d)).map (R.map U.mor₂))
  let eA : A ≅ ((DerivedCategory.homologyFunctor) C q).obj K := ((DerivedCategory.singleFunctorCompHomologyFunctorIso C q).app A).symm ≪≫
    ((DerivedCategory.homologyFunctor) C q).mapIso e.symm ≪≫ (asIso (((DerivedCategory.homologyFunctor) C q).map U.mor₂)).symm ≪≫ eqT
  refine ⟨(asIso (((DerivedCategory.homologyFunctor) D (q+d)).map (R.map T.mor₁))).symm ≪≫ eqU ≪≫
    ((DerivedCategory.homologyFunctor) D (q+d)).mapIso (R.mapIso (e ≪≫ ((DerivedCategory.singleFunctor) C q).mapIso eA)) ≪≫ singleShift R _ q (q+d) ≪≫ ?_⟩
  rw [show q+d-q=d by omega]

end
end AstraEdge

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraExponent
section
section
open CategoryTheory CategoryTheory.Limits
namespace AstraPower
noncomputable section

variable (N : ℕ)
set_option maxHeartbeats 1600000 in
abbrev A := ModuleCat.{1} (R N)
set_option maxHeartbeats 1600000 in
theorem descent (M : A N) (h : ∀ x : M, (2:R N) • x = 0) :
    ∃ V : ModuleCat.{1} (Z 2), Nonempty ((ModuleCat.restrictScalars.{1} (φ N)).obj V ≅ M) := by
  letI : Module (ZMod 2) M := AddCommGroup.zmodModule (n:=2) (fun x => by
    simpa only [Nat.cast_smul_eq_nsmul, Nat.cast_ofNat, two_smul] using h x)
  letI : Module (Z 2) M := Module.compHom M (ULift.ringEquiv : Z 2 ≃+* ZMod 2).toRingHom
  let V := ModuleCat.of (Z 2) M
  let T := (ModuleCat.restrictScalars.{1} (φ N)).obj V
  let e : T ≃ₗ[R N] M :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro a x
        obtain ⟨n,rfl⟩ := gen a
        simp only [RingHom.id_apply,Nat.cast_smul_eq_nsmul]
        exact (Nat.cast_smul_eq_nsmul (R N) n (show M from x)).symm }
  exact ⟨V,⟨e.toModuleIso⟩⟩

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 125000 in
theorem induct (P : A N → Prop)
    (base : ∀ M : A N, (∀ x : M, (2:R N) • x = 0) → P M)
    (step : ∀ S : ShortComplex (A N), S.ShortExact → P S.X₁ → P S.X₃ → P S.X₂)
    (M : A N) : P M := by
  suffices aux : ∀ m : ℕ, ∀ V : A N, (∀ x : V, (2:R N)^(m+1) • x = 0) → P V by
    apply aux N M
    have h : (2:R N)^(N+1) = 0 := by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using (CharP.cast_eq_zero (R N) (2^(N+1)))
    simp [h]
  intro m
  induction m with
  | zero => intro V h; exact base V (fun x => by simpa only [Nat.zero_add, pow_one] using h x)
  | succ m ih =>
    intro V h
    let f := (2:R N) • (LinearMap.id : V →ₗ[R N] V)
    let i := ModuleCat.ofHom (LinearMap.ker f).subtype
    let p := ModuleCat.ofHom f.rangeRestrict
    have z : i ≫ p = 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact Subtype.ext x.property
    have hx : (ShortComplex.mk _ _ z).ShortExact := by
      apply ModuleCat.shortComplex_shortExact
      · intro x
        change p x = 0 ↔ x ∈ Set.range i
        exact ⟨fun e => ⟨⟨x,congrArg Subtype.val e⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact Subtype.ext y.property⟩
      · exact Subtype.val_injective
      · rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩
    apply step _ hx
    · apply base
      intro x
      exact Subtype.ext x.property
    · apply ih
      rintro ⟨_,y,rfl⟩
      apply Subtype.ext
      change (2:R N)^(m+1) • ((2:R N) • y) = 0
      rw [← mul_smul, ← pow_succ, h]


end
end AstraPower

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraBijection
section
section
open CategoryTheory CategoryTheory.Limits
namespace AstraPower
noncomputable section
def sesEquiv {N : ℕ} (S : ShortComplex (A N)) (h : S.ShortExact) :
    S.X₂ ≃ (S.X₃ × S.X₁) := by
  let e : S.X₂ ≃ (S.X₂ ⧸ LinearMap.ker S.g.hom) × LinearMap.ker S.g.hom :=
    AddSubgroup.addGroupEquivQuotientProdAddSubgroup
  let a := S.g.hom.quotKerEquivOfSurjective h.moduleCat_surjective_g
  have hk : LinearMap.range S.f.hom = LinearMap.ker S.g.hom :=
    (ShortComplex.moduleCat_exact_iff_range_eq_ker S).mp h.exact
  let b := (LinearEquiv.ofInjective S.f.hom h.moduleCat_injective_f).trans
    (LinearEquiv.ofEq _ _ hk)
  exact e.trans (Equiv.prodCongr a.toEquiv b.symm.toEquiv)

end
end AstraPower

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraScaled
section
section
open CategoryTheory CategoryTheory.Limits
open AstraPower
namespace AstraMod
noncomputable section
section

set_option maxHeartbeats 1400000 in
abbrev I := ULift.{1} ℤ
set_option maxHeartbeats 1400000 in
abbrev D (n : ℕ) := Z (2^n)
set_option maxHeartbeats 1400000 in
def φ (n : ℕ) : I →+* D n := (Int.castRingHom _).comp ULift.ringEquiv.toRingHom
set_option maxHeartbeats 1400000 in
def C (n : ℕ) := (ModuleCat.restrictScalars.{1} (φ n)).obj (ModuleCat.of (D n) (D n))
set_option maxHeartbeats 1400000 in
def num (n x : ℕ) : C n := (x : D n)
set_option maxHeartbeats 1400000 in
theorem allnum {n : ℕ} (x : C n) : ∃ a : ℕ, num n a = x := gen (m:=2^n) x
set_option maxHeartbeats 1400000 in
theorem num_zero (n x : ℕ) : num n x = 0 ↔ 2^n ∣ x := CharP.cast_eq_zero_iff (D n) _ _
set_option maxHeartbeats 1400000 in
theorem smulnum (n x k : ℕ) : k • num n x = num n (k*x) := by
  change k • (x : D n) = ((k*x:ℕ) : D n)
  rw [nsmul_eq_mul,Nat.cast_mul]
set_option maxHeartbeats 1400000 in
def scaled (n t k : ℕ) (h : 2^t ∣ k*2^n) : C n ⟶ C t := by
  let z : ℤ →+ D t := k • Int.castAddHom _
  have hz : z (2^n:ℕ) = 0 := by
    change k • (↑((2^n:ℕ):ℤ) : D t) = 0
    rw [Int.cast_natCast,nsmul_eq_mul,← Nat.cast_mul]
    exact (num_zero _ _).mpr h
  let u := (ZMod.lift (2^n) ⟨z,hz⟩).comp
    (ULift.ringEquiv : D n ≃+* ZMod (2^n)).toAddEquiv.toAddMonoidHom
  refine ModuleCat.homEquiv.symm ?_
  exact
    { toFun := fun x => u x
      map_add' := fun x y => map_add u x y
      map_smul' := by
        intro r x
        change u (φ n r * (show D n from x)) = φ t r * (u x)
        change u ((r.down : D n) * _) = (r.down : D t) * _
        rw [← zsmul_eq_mul,← zsmul_eq_mul,map_zsmul] }
set_option maxHeartbeats 1400000 in
theorem scaled_num (n t k : ℕ) (h : 2^t ∣ k*2^n) (x : ℕ) :
    scaled n t k h (num n x) = num t (k*x) := by
  let z : ℤ →+ D t := k • Int.castAddHom _
  have hz : z (2^n:ℕ) = 0 := by
    change k • (↑((2^n:ℕ):ℤ) : D t) = 0
    rw [Int.cast_natCast,nsmul_eq_mul,← Nat.cast_mul]
    exact (num_zero _ _).mpr h
  change ZMod.lift (2^n) ⟨z,hz⟩ (ULift.ringEquiv (x : D n)) = ((k*x:ℕ) : D t)
  rw [map_natCast, ← Int.cast_natCast (R := ZMod (2^n)) x,ZMod.lift_coe]
  change k • (↑(x:ℤ) : D t) = _
  rw [Int.cast_natCast,nsmul_eq_mul,Nat.cast_mul]

end
end
end AstraMod

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraModSeq
section
section
open CategoryTheory CategoryTheory.Limits
namespace AstraMod
noncomputable section

set_option maxHeartbeats 1400000 in
def i (m n : ℕ) := scaled n (m+n) (2^m) (by rw [pow_add])
set_option maxHeartbeats 1400000 in
def p (m n : ℕ) (h : m ≤ n) := scaled n m 1 (by rw [one_mul]; exact pow_dvd_pow _ h)
set_option maxHeartbeats 1400000 in
@[simp] lemma i_num (m n x : ℕ) : i m n (num n x) = num (m+n) (2^m*x) := scaled_num _ _ _ _ _
set_option maxHeartbeats 1400000 in
@[simp] lemma p_num (m n : ℕ) (h : m ≤ n) (x : ℕ) : p m n h (num n x) = num m x := by
  unfold p; rw [scaled_num,one_mul]
set_option maxHeartbeats 1400000 in
theorem ext {m n : ℕ} {f g : C m ⟶ C n} (h : ∀ x : ℕ, f (num m x) = g (num m x)) : f = g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := allnum x
  exact h y
set_option maxHeartbeats 1400000 in
lemma zero (m n : ℕ) : i m n ≫ p m (m+n) (by omega) = 0 := by
  apply ext
  intro x
  rw [ModuleCat.comp_apply,i_num,p_num]
  exact (num_zero _ _).mpr (dvd_mul_right _ _)
set_option maxHeartbeats 1400000 in
def S (m n : ℕ) := ShortComplex.mk _ _ (zero m n)
set_option maxHeartbeats 1400000 in
theorem ses (m n : ℕ) : (S m n).ShortExact := by
  apply ModuleCat.shortComplex_shortExact
  · intro x
    change p m (m+n) (by omega) x = 0 ↔ x ∈ Set.range (i m n)
    obtain ⟨x,rfl⟩ := allnum x
    rw [p_num,num_zero]
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨num n a,i_num _ _ _⟩
    · rintro ⟨a,h⟩
      apply (num_zero m x).mp
      rw [← p_num m (m+n) (by omega),← h]
      obtain ⟨b,rfl⟩ := allnum a
      rw [i_num,p_num,num_zero]
      exact dvd_mul_right _ _
  · change Function.Injective (i m n)
    apply (injective_iff_map_eq_zero _).mpr
    intro x
    obtain ⟨x,rfl⟩ := allnum x
    rw [i_num,num_zero,num_zero,pow_add,Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by decide))]
    exact id
  · intro x
    change ∃ y, p m (m+n) (by omega) y = x
    obtain ⟨a,rfl⟩ := allnum x
    exact ⟨num (m+n) a,p_num _ _ _ _⟩

end
end AstraMod

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraOpenPush
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
namespace AstraGWX
noncomputable section

variable (Λ : Type 1) [CommRing Λ] [Finite Λ] {X Y Z : Scheme}
    (j : X ⟶ Y) [IsOpenImmersion j] [QuasiCompact j]
    (g : Y ⟶ Z) [HasCompactification g] [QuasiCompact g]

local instance : HasCompactification j :=
  ⟨⟨⟨Y,𝟙 _,j,(Category.comp_id j).symm,inferInstance,inferInstance⟩⟩⟩
set_option maxHeartbeats 1400000 in
def openPush (M : Sheaf X.smallEtaleTopology (ModuleCat.{1} Λ)) :
    R(j)_![(ModuleCat.{1} Λ)].obj ((sing Λ X).obj M) ≅ (sing Λ Y).obj ((j)_!open[(ModuleCat.{1} Λ)].obj M) := by
  let c : Compactification j := ⟨Y,𝟙 _,j,(Category.comp_id j).symm,inferInstance,inferInstance⟩
  exact ((rightDerivedLowerShriekIso Λ c).app _).symm ≪≫
    (rightDerivedLowerStarIdIso Λ Y).app _ ≪≫
    (((j)_!open[(ModuleCat.{1} Λ)]).mapDerivedCategorySingleFunctor 0).app M
set_option maxHeartbeats 1400000 in
theorem openTotal [HasCompactification (j ≫ g)] (M : Sheaf X.smallEtaleTopology (ModuleCat.{1} Λ)) :
    Nonempty (R(j ≫ g)_![(ModuleCat.{1} Λ)].obj ((sing Λ X).obj M) ≅
      R(g)_![(ModuleCat.{1} Λ)].obj ((sing Λ Y).obj ((j)_!open[(ModuleCat.{1} Λ)].obj M))) := by
  obtain ⟨e⟩ := nonempty_iso_rightDerivedLowerShriek_comp Λ j g
  exact ⟨e.app _ ≪≫ R(g)_![(ModuleCat.{1} Λ)].mapIso (openPush Λ j M)⟩
set_option maxHeartbeats 1400000 in
theorem isoTotal (f : X ⟶ Z) [HasCompactification f] [QuasiCompact f] (i : X ⟶ Y) [IsIso i]
    (hi : i ≫ g = f) :
    Nonempty (R(f)_![(ModuleCat.{1} Λ)].obj ((sing Λ X).obj (𝟙_ _)) ≅
      R(g)_![(ModuleCat.{1} Λ)].obj ((sing Λ Y).obj (𝟙_ _))) := by
  have sq : IsPullback i f g (𝟙 Z) := IsPullback.of_horiz_isIso ⟨by rw [hi,Category.comp_id]⟩
  have := wave3_narrow_isIso_rightDerivedLowerShriekBaseChangeMap Λ sq
  let K := (sing Λ Y).obj (𝟙_ _)
  let e := (asIso (rightDerivedLowerShriekBaseChangeMap Λ sq)).app K
  let p : L((i)^*[(ModuleCat.{1} Λ)]).obj K ≅ (sing Λ X).obj (𝟙_ _) :=
    (leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{1} Λ) i).app K ≪≫
    (((i)^*[(ModuleCat.{1} Λ)]).mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (sing Λ X).mapIso (Functor.Monoidal.εIso (i)^*[(ModuleCat.{1} Λ)]).symm
  exact ⟨(R(f)_![(ModuleCat.{1} Λ)].mapIso p).symm ≪≫ e.symm ≪≫
    (leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{1} Λ) (𝟙 Z)).app _ ≪≫
    (Functor.mapDerivedCategoryNatIso (upperStarId (ModuleCat.{1} Λ) Z)).app _ ≪≫
    (Functor.mapDerivedCategoryIdIso _).app _⟩

end
end AstraGWX

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraWin
section
section
open CategoryTheory CategoryTheory.Limits
namespace AstraGWX
theorem winCases {C : Type*} [Category* C] [Abelian C]
    (A B M : ℤ → C) (h : ∀ q, Window (A (q-1)) (B (q-1)) (M q) (A q) (B q))
    (ha : ∀ q, q ≠ 2 → IsZero (A q)) (hb : ∀ q, q ≠ 0 → IsZero (B q)) :
    Nonempty (M 1 ≅ B 0) ∧ Nonempty (M 2 ≅ A 2) ∧
    ∀ q, q ≠ 1 → q ≠ 2 → IsZero (M q) := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨f,g,l,i,fg,gl,li,a,b,c⟩ := h 1
    have : Mono g := a.mono_g ((ha _ (by decide)).eq_of_src _ _)
    have : Epi g := b.epi_f ((ha _ (by decide)).eq_of_tgt _ _)
    have := isIso_of_mono_of_epi g
    exact ⟨(asIso g).symm⟩
  · obtain ⟨f,g,l,i,fg,gl,li,a,b,c⟩ := h 2
    have : Mono l := b.mono_g ((hb _ (by decide)).eq_of_src _ _)
    have : Epi l := c.epi_f ((hb _ (by decide)).eq_of_tgt _ _)
    have := isIso_of_mono_of_epi l
    exact ⟨asIso l⟩
  · intro q h1 h2
    obtain ⟨f,g,l,i,fg,gl,li,a,b,c⟩ := h q
    exact b.isZero_X₂ ((hb _ (by omega)).eq_of_src _ _) ((ha q h2).eq_of_tgt _ _)

end AstraGWX

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTwoCard
section
section
open CategoryTheory CategoryTheory.Limits
namespace AstraPower
noncomputable section
variable (N : ℕ)


def torsTwo (T : (ModuleCat.{1} (R N))) : {x : T // (2:ℕ) • x = 0} ≃ (kernel ((2:ℕ) • 𝟙 T) : (ModuleCat.{1} (R N))) := by
  refine Equiv.trans ?_ ((ModuleCat.kernelIsoKer ((2:ℕ) • 𝟙 T)).symm.toLinearEquiv.toEquiv)
  exact Equiv.subtypeEquiv (Equiv.refl _) (by intro x; simp [LinearMap.mem_ker,two_smul])
theorem twoCard (F : (ModuleCat.{1} (R N)) ⥤ (ModuleCat.{1} (R N))) [F.Additive] [PreservesFiniteLimits F]
    (h : ∀ T : (ModuleCat.{1} (R N)), Nonempty (F.obj T ≃ T)) :
    Nat.card {x : F.obj (ModuleCat.of (R N) (R N)) // (2:ℕ) • x = 0} = 2 := by
  let f := (2:ℕ) • 𝟙 (ModuleCat.of (R N) (R N))
  have ef : F.map f = (2:ℕ) • 𝟙 (F.obj (ModuleCat.of (R N) (R N))) := by simp [f,two_smul]
  rw [Nat.card_congr (torsTwo N (F.obj (ModuleCat.of (R N) (R N)))),← ef,
    Nat.card_congr (PreservesKernel.iso F f).symm.toLinearEquiv.toEquiv,
    Nat.card_congr (h _).some,Nat.card_congr (torsTwo N (ModuleCat.of (R N) (R N))).symm]
  have e : {x : (ModuleCat.of (R N) (R N)) // (2:ℕ) • x = 0} ≃ E (R N) 0 :=
    Equiv.subtypeEquiv (Equiv.refl (R N)) (by
      intro x
      change (2:ℕ) • x = 0 ↔ (2:R N)^1 * x = 0
      simp [two_smul,two_mul])
  rw [Nat.card_congr e,Nat.card_congr (baseIso N).symm.toLinearEquiv.toEquiv]
  change Nat.card (Z 2) = 2
  rw [Nat.card_congr Equiv.ulift,Nat.card_eq_fintype_card,ZMod.card]

end
end AstraPower

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.R8_Wave3AffineLineHc
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale
noncomputable section

set_option maxHeartbeats 1350000 in
def wave3Const (X : Scheme.{0}) (n : ℕ) :
    Sheaf X.smallEtaleTopology (ModuleCat.{1} (AstraPower.Z n)) :=
  (constantSheaf X.smallEtaleTopology (ModuleCat.{1} (AstraPower.Z n))).obj
     (ModuleCat.of (AstraPower.Z n) (AstraPower.Z n))
set_option maxHeartbeats 1350000 in
abbrev wave3ConstAt (X : Scheme.{0}) (n : ℕ) :=
  (DerivedCategory.singleFunctor _ 0).obj (wave3Const X n)
set_option maxHeartbeats 1350000 in
abbrev wave3ConstantSingle (X : Scheme.{0}) := wave3ConstAt X 2
set_option maxHeartbeats 1350000 in
def wave3_pullConstantSingle {Y X : Scheme.{0}} (h : X ⟶ Y) :
    D((h)^*[ModuleCat.{1} (AstraPower.Z 2)]).obj (wave3ConstantSingle Y) ≅ wave3ConstantSingle X :=
  (((h)^*[ModuleCat.{1} (AstraPower.Z 2)]).mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso
      ((constantSheafCompUpperStarIso (AstraPower.Z 2) h).app (ModuleCat.of _ (AstraPower.Z 2)))
set_option maxHeartbeats 1350000 in
theorem wave3_card_cohomology_constantZMod (X : Scheme.{0}) (n q : ℕ) :
    Nat.card ((DerivedCategory.homologyFunctor (ModuleCat.{1} (AstraPower.Z n)) (q : ℤ)).obj
      ((rightDerivedGlobalSections (ModuleCat.{1} (AstraPower.Z n)) X).obj (wave3ConstAt X n))) =
      Nat.card (Sheaf.H (X.constantZMod n) q) := by
  let Λ := AstraPower.Z n
  obtain ⟨e⟩ := Scheme.nonempty_etaleModuleCohomology_forgetIso X Λ q
  obtain ⟨e'⟩ := Scheme.nonempty_sheafH_extDerivedIso X q
  let d : (sheafForget₂ Λ X).obj (wave3Const X n) ≅ X.constantZMod n :=
    (constantSheafSheafComposeForget₂Iso Λ).app (ModuleCat.of Λ Λ)
  let c := e.app (wave3Const X n) ≪≫ (e'.app _).symm ≪≫
    (Sheaf.functorH X.smallEtaleTopology q).mapIso d
  exact Nat.card_congr ((forget AddCommGrpCat.{1}).mapIso c).toEquiv
set_option maxHeartbeats 1350000 in
private theorem retractΓ {C E D : Type*} [Category* C] [Category* E] [Category* D]
    {T : D ⥤ C} {U : D ⥤ E} {G : C ⥤ E} (e : T ⋙ G ≅ U)
    {X : C} {Y Z : D} (f : Y ⟶ Z) (s : X ⟶ T.obj Y) (h : IsIso (s ≫ T.map f)) :
    ∃ v, v ≫ U.map f = 𝟙 _ := by
  let a := inv (s ≫ T.map f) ≫ s
  have ha : a ≫ T.map f = 𝟙 _ := by simp [a]
  refine ⟨e.inv.app _ ≫ G.map a ≫ e.hom.app _, ?_⟩
  rw [Category.assoc, Category.assoc, ← e.hom.naturality f,
    ← Category.assoc (G.map a)]
  dsimp only [CategoryTheory.Functor.comp_map]
  rw [← CategoryTheory.Functor.map_comp, ha, CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app]
set_option maxHeartbeats 1350000 in
theorem wave3_restriction_has_section (A : Type*) [Category.{1} A] [Abelian A]
    [IsGrothendieckAbelian.{1} A] {X Y S : Scheme.{0}} (p : X ⟶ S) (j : Y ⟶ X) [IsIso (j ≫ p)]
    (K : DerivedCategory (Sheaf S.smallEtaleTopology A)) :
    ∃ s, s ≫ (rightDerivedGlobalSections A X).map
      ((mapDerivedUpperStarLowerStarAdjunction A j).unit.app (D((p)^*[A]).obj K)) = 𝟙 _ := by
  refine retractΓ (rightDerivedLowerStarCompRightDerivedGlobalSectionsIso A p) _
    ((mapDerivedUpperStarLowerStarAdjunction A p).unit.app K) ?_
  let i := (rightDerivedLowerStarComp A j p).app (D((j)^*[A]).obj (D((p)^*[A]).obj K))
  have e := mapDerivedUpperStarLowerStarAdjunction_unit_comp A p j K
  rw [← Category.assoc] at e
  have hv := congrArg (fun v => v ≫ i.inv) e
  dsimp only [i, Iso.app_inv] at hv
  rw [Category.assoc _ ((rightDerivedLowerStarComp A j p).hom.app _),
    Iso.hom_inv_id_app, Category.comp_id] at hv
  rw [← hv]
  infer_instance


end


end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraPureSupport
section
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry AlgebraicGeometry.Etale
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale MonoidalCategory
open AstraGWX
namespace AstraOrient
noncomputable section





variable {X Y Z : Scheme.{0}}
    (j : Y ⟶ X) [IsOpenImmersion j] (b : Z ⟶ X) [IsClosedImmersion b]
set_option maxHeartbeats 1600000 in
theorem starFiber (hr : Set.range b.base = (Set.range j.base)ᶜ)
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)))) :
    ∃ (C : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0)))) (u : C ⟶ K)
      (w : R((j)_*[(ModuleCat.{1} (AstraPower.R 0))]).obj (D((j)^*[(ModuleCat.{1} (AstraPower.R 0))]).obj K) ⟶ C⟦(1:ℤ)⟧),
      Triangle.mk u ((mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{1} (AstraPower.R 0)) j).unit.app K) w ∈ distTriang _ ∧
      IsIso ((mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{1} (AstraPower.R 0)) b).unit.app C) := by
  let adj := mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{1} (AstraPower.R 0)) j
  obtain ⟨C,u,w,ht⟩ := distinguished_cocone_triangle₁ (adj.unit.app K)
  have : IsIso adj.counit :=
    (Adjunction.Triple.mk (derivedOpenImmersionLowerShriekUpperStarAdjunction (ModuleCat.{1} (AstraPower.R 0)) j)
      adj).isIso_unit_iff_isIso_counit.1 inferInstance
  have hz : IsZero (D((j)^*[(ModuleCat.{1} (AstraPower.R 0))]).obj C) := by
    have : IsIso (D((j)^*[(ModuleCat.{1} (AstraPower.R 0))]).map (adj.unit.app K)) := by
      rw [IsIso.eq_inv_of_inv_hom_id (adj.left_triangle_components K)]
      infer_instance
    exact (Triangle.isZero₁_iff_isIso₂ _ (D((j)^*[(ModuleCat.{1} (AstraPower.R 0))]).map_distinguished _ ht)).2 this
  obtain ⟨t,h⟩ := exists_distTriang_openClosed (ModuleCat.{1} (AstraPower.R 0)) j b hr C
  exact ⟨C,u,w,ht,(Triangle.isZero₁_iff_isIso₂ _ h).mp (D((j)_!open[(ModuleCat.{1} (AstraPower.R 0))]).map_isZero hz)⟩
set_option maxHeartbeats 1600000 in
theorem purityViaSupport {k : Type} [Field k] [IsAlgClosed k]
    (i : Spec (.of k) ⟶ X) (C : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0))))
    (hi : IsIso ((mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{1} (AstraPower.R 0)) i).unit.app C))
    (he : Nonempty ((rightDerivedGlobalSections (ModuleCat.{1} (AstraPower.R 0)) X).obj C ≅
      (DerivedCategory.singleFunctor (ModuleCat.{1} (AstraPower.R 0)) 2).obj (ModuleCat.of (AstraPower.R 0) (AstraPower.R 0)))) :
    Nonempty (C ≅ R((i)_*[(ModuleCat.{1} (AstraPower.R 0))]).obj (((sing (AstraPower.R 0) _).obj (𝟙_ _))⟦(-2:ℤ)⟧)) := by
  let S := Spec (.of k)
  let F := constantSheaf S.smallEtaleTopology (ModuleCat.{1} (AstraPower.R 0))
  let G := rightDerivedGlobalSections (ModuleCat.{1} (AstraPower.R 0)) S
  let L := D((i)^*[(ModuleCat.{1} (AstraPower.R 0))]).obj C
  let d := asIso ((mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{1} (AstraPower.R 0)) i).unit.app C)
  let e : (rightDerivedGlobalSections (ModuleCat.{1} (AstraPower.R 0)) X).obj C ≅ G.obj L :=
    (rightDerivedGlobalSections (ModuleCat.{1} (AstraPower.R 0)) X).mapIso d ≪≫ (rightDerivedLowerStarCompRightDerivedGlobalSectionsIso (ModuleCat.{1} (AstraPower.R 0)) i).app _
  let p : G.obj (((sing (AstraPower.R 0) _).obj (𝟙_ _))⟦(-2:ℤ)⟧) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{1} (AstraPower.R 0)) 2).obj (ModuleCat.of (AstraPower.R 0) (AstraPower.R 0)) :=
    G.mapIso (((DerivedCategory.singleFunctors _).shiftIso (-2) 2 0 (by decide)).app _ ≪≫
      (DerivedCategory.singleFunctor _ 2).mapIso (unitConst (AstraPower.R 0) S)) ≪≫
    (rightDerivedGlobalSectionsIsoMapDerivedCategoryInv _ S).app _ ≪≫
    (F.inv.mapDerivedCategorySingleFunctor 2).app _ ≪≫
    (DerivedCategory.singleFunctor _ 2).mapIso (F.asEquivalence.unitIso.app _).symm
  have : G.IsEquivalence := isEquivalence_rightDerivedGlobalSections_of_isSepClosed
  exact ⟨d ≪≫ R((i)_*[(ModuleCat.{1} (AstraPower.R 0))]).mapIso (G.preimageIso (e.symm ≪≫ he.some ≪≫ p.symm))⟩


end
end AstraOrient

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraNil
section
section
open CategoryTheory Limits Pretriangulated
open scoped CategoryTheory.Functor
namespace AstraNil
noncomputable section
variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]


omit [Abelian C] in
set_option maxHeartbeats 1300000 in
lemma transportZero (F : C ⥤ D) {X Y : C} (f : X ⟶ X) (g : Y ⟶ Y)
    (e : X ⟶ Y) [IsIso e] (h : f ≫ e = e ≫ g) (z : F.map g = 0) :
    F.map f = 0 := by
  rw [← cancel_mono (F.map e), ← F.map_comp, h, F.map_comp, z, comp_zero, zero_comp]

omit [Abelian C] in
set_option maxHeartbeats 1300000 in
lemma passZero {F G : C ⥤ D} (e : F ≅ G) {X : C} (f : X ⟶ X) (z : G.map f = 0) :
    F.map f = 0 := by
  rw [← cancel_mono (e.hom.app X), e.hom.naturality, z, comp_zero, zero_comp]

omit [Abelian C] in
set_option maxHeartbeats 1300000 in
lemma intertwine {X Y : C} (f : X ⟶ X) (g : Y ⟶ Y) (e : X ⟶ Y)
    (h : f ≫ e = e ≫ g) (n : ℕ) :
    (End.of f ^ n).asHom ≫ e = e ≫ (End.of g ^ n).asHom := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, End.mul_asHom, End.mul_asHom]
    change (f ≫ _) ≫ e = e ≫ g ≫ _
    rw [Category.assoc, ih, ← Category.assoc f, h, Category.assoc]

omit [Abelian C] in
set_option maxHeartbeats 1300000 in
lemma transportRev (F : C ⥤ D) {X Y : C} (f : X ⟶ X) (g : Y ⟶ Y)
    (e : X ⟶ Y) [IsIso e] (h : f ≫ e = e ≫ g) (z : F.map f = 0) :
    F.map g = 0 := by
  rw [← cancel_epi (F.map e), ← F.map_comp, ← h, F.map_comp, z, zero_comp, comp_zero]

omit [Abelian C] [Abelian D] in
set_option maxHeartbeats 1300000 in
lemma square (F : C ⥤ D) {X Y : C} {f : X ⟶ X} {g : Y ⟶ Y}
    {e : X ⟶ Y} (h : f ≫ e = e ≫ g) : F.map f ≫ F.map e = F.map e ≫ F.map g :=
  (F.map_comp _ _).symm.trans ((congrArg F.map h).trans (F.map_comp _ _))

variable [HasDerivedCategory C] [HasDerivedCategory D]
    (R : DerivedCategory C ⥤ DerivedCategory D) [R.CommShift ℤ] [R.IsTriangulated]



set_option maxHeartbeats 1300000 in
def shift (a i : ℤ) :
    (DerivedCategory.singleFunctor) C a ⋙ R ⋙ (DerivedCategory.homologyFunctor) D i ≅ (DerivedCategory.singleFunctor) C 0 ⋙ R ⋙ (DerivedCategory.homologyFunctor) D (i-a) :=
  Functor.isoWhiskerRight ((DerivedCategory.singleFunctors C).shiftIso (-a) a 0 (by omega)).symm
    (R ⋙ (DerivedCategory.homologyFunctor) D i) ≪≫
  Functor.isoWhiskerLeft ((DerivedCategory.singleFunctor) C 0) (Functor.isoWhiskerRight (R.commShiftIso (-a)) ((DerivedCategory.homologyFunctor) D i) ≪≫
    Functor.isoWhiskerLeft R (((DerivedCategory.homologyFunctor) D 0).shiftIso (-a) i (i-a) (by omega)))

omit [R.IsTriangulated] in
set_option maxHeartbeats 1300000 in
lemma oneDegree (a i : ℤ) {X : DerivedCategory C} [X.IsGE a] [X.IsLE a]
    (f : X ⟶ X)
    (h : ((DerivedCategory.homologyFunctor) D (i-a)).map (R.map (((DerivedCategory.singleFunctor) C 0).map (((DerivedCategory.homologyFunctor) C a).map f))) = 0) :
    ((DerivedCategory.homologyFunctor) D i).map (R.map f) = 0 := by
  obtain ⟨A,⟨e⟩⟩ := X.exists_iso_singleFunctor_obj_of_isGE_of_isLE a
  let g := ((DerivedCategory.singleFunctor) C a).preimage (e.inv ≫ f ≫ e.hom)
  have he : e.inv ≫ f = ((DerivedCategory.singleFunctor) C a).map g ≫ e.inv := by
    dsimp only [g]; rw [Functor.map_preimage]; simp
  have h₁ : g ≫ ((DerivedCategory.singleFunctorCompHomologyFunctorIso C a).inv.app A ≫
      ((DerivedCategory.homologyFunctor) C a).map e.inv) = ((DerivedCategory.singleFunctorCompHomologyFunctorIso C a).inv.app A ≫
      ((DerivedCategory.homologyFunctor) C a).map e.inv) ≫ ((DerivedCategory.homologyFunctor) C a).map f := by
    rw [Category.assoc, ← Functor.map_comp, he, Functor.map_comp, ← Category.assoc]
    exact (congrArg (· ≫ ((DerivedCategory.homologyFunctor) C a).map e.inv)
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso C a).inv.naturality g)).trans (Category.assoc _ _ _)
  have h₂ := transportZero ((DerivedCategory.singleFunctor) C 0 ⋙ R ⋙ (DerivedCategory.homologyFunctor) D (i-a)) g (((DerivedCategory.homologyFunctor) C a).map f) _ h₁ h
  have h₃ := passZero (shift R a i) g h₂
  refine transportZero (R ⋙ (DerivedCategory.homologyFunctor) D i) f (((DerivedCategory.singleFunctor) C a).map g) e.hom ?_ h₃
  dsimp only [g]; rw [Functor.map_preimage]; simp

set_option maxHeartbeats 1300000 in
lemma nilAux (n : ℕ) (a b i : ℤ) (hn : b < a+n) (K : DerivedCategory C)
    (ha : K.IsGE a) (hb : K.IsLE b) (f : K ⟶ K)
    (h : ∀ j : ℤ, a ≤ j → j ≤ b →
      ((DerivedCategory.homologyFunctor) D (i-j)).map (R.map (((DerivedCategory.singleFunctor) C 0).map (((DerivedCategory.homologyFunctor) C j).map f))) = 0) :
    (End.of (((DerivedCategory.homologyFunctor) D i).map (R.map f)) ^ n).asHom = 0 := by
  let t := DerivedCategory.TStructure.t (C := C)
  induction n generalizing a K with
  | zero =>
    have ht := t.isZero K b a (by omega)
    exact (((DerivedCategory.homologyFunctor) D i).map_isZero (R.map_isZero ht)).eq_of_src _ _
  | succ n ih =>
    by_cases hab : a ≤ b
    · let T := (t.triangleLTGE (a+1)).obj K
      let d := (t.triangleLTGE (a+1)).map f
      have hT : T ∈ distTriang _ := t.triangleLTGE_distinguished _ K
      have hRT := R.map_distinguished T hT
      have hX := ((DerivedCategory.homologyFunctor) D 0).homologySequence_exact₂ _ hRT i
      have : T.obj₁.IsLE a := t.isLE_of_le _ (a+1-1) a (by omega)
      have : T.obj₁.IsGE a := (inferInstance : ((t.truncLT (a+1)).obj K).IsGE a)
      have : T.obj₃.IsLE b := (inferInstance : ((t.truncGE (a+1)).obj K).IsLE b)
      have h₁ : ((DerivedCategory.homologyFunctor) D i).map (R.map d.hom₁) = 0 := by
        apply oneDegree R a
        have : IsIso (((DerivedCategory.homologyFunctor) C a).map T.mor₁) :=
          DerivedCategory.isIso_homologyFunctor_map_truncLTι_app K (a+1) a (by omega)
        exact transportZero ((DerivedCategory.singleFunctor) C 0 ⋙ R ⋙ (DerivedCategory.homologyFunctor) D (i-a)) _ _
          (((DerivedCategory.homologyFunctor) C a).map T.mor₁) (square ((DerivedCategory.homologyFunctor) C a) d.comm₁.symm) (h a le_rfl hab)
      have h₃ : (End.of (((DerivedCategory.homologyFunctor) D i).map (R.map d.hom₃)) ^ n).asHom = 0 := by
        refine ih (a+1) (by omega) T.obj₃ inferInstance inferInstance d.hom₃ ?_
        intro j hj hj'
        have : IsIso (((DerivedCategory.homologyFunctor) C j).map T.mor₂) :=
          DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app K (a+1) j hj
        exact transportRev ((DerivedCategory.singleFunctor) C 0 ⋙ R ⋙ (DerivedCategory.homologyFunctor) D (i-j)) _ _
          (((DerivedCategory.homologyFunctor) C j).map T.mor₂) (square ((DerivedCategory.homologyFunctor) C j) d.comm₂.symm) (h j (by omega) hj')
      let F := R ⋙ (DerivedCategory.homologyFunctor) D i
      have c₂ := square F d.comm₂.symm
      have l : (End.of (F.map d.hom₂) ^ n).asHom ≫ F.map T.mor₂ = 0 := by
        rw [intertwine _ _ _ c₂ n]
        have z : (End.of (F.map d.hom₃) ^ n).asHom = 0 := h₃
        rw [z,comp_zero]
      have r : F.map T.mor₁ ≫ F.map d.hom₂ = 0 := by
        have z : F.map d.hom₁ = 0 := h₁
        rw [← square F d.comm₁.symm, z, zero_comp]
      rw [pow_succ', End.mul_asHom]
      exact hX.comp_eq_zero l r
    · have ht := t.isZero K b a (by omega)
      exact (((DerivedCategory.homologyFunctor) D i).map_isZero (R.map_isZero ht)).eq_of_src _ _

set_option maxHeartbeats 1300000 in
theorem nilpotent (a b i : ℤ) (K : DerivedCategory C) (ha : K.IsGE a) (hb : K.IsLE b)
    (f : K ⟶ K)
    (h : ∀ j : ℤ, a ≤ j → j ≤ b →
      ((DerivedCategory.homologyFunctor) D (i-j)).map (R.map (((DerivedCategory.singleFunctor) C 0).map (((DerivedCategory.homologyFunctor) C j).map f))) = 0) :
    (End.of (((DerivedCategory.homologyFunctor) D i).map (R.map f)) ^ ((b-a).toNat+1)).asHom = 0 :=
  nilAux R _ a b i (by omega) K ha hb f h

end
end AstraNil

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraNilPower
section
section
open CategoryTheory Limits Pretriangulated
open scoped CategoryTheory.Functor
namespace AstraNil
noncomputable section
variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]


set_option maxHeartbeats 1300000 in
lemma powDeck {X : C} {d : X ⟶ X} (hd : d ≫ d = (2:ℕ) • d) (n t : ℕ) :
    (End.of ((2^t:ℕ) • d) ^ (n+1)).asHom = (2^(n*(t+1)+t):ℕ) • d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',End.mul_asHom,ih]
    change ((2^(n*(t+1)+t):ℕ) • d) ≫ ((2^t:ℕ) • d) = _
    rw [Preadditive.nsmul_comp,Preadditive.comp_nsmul,hd,←mul_smul,←mul_smul,
      ←pow_add,←pow_succ,show (n+1)*(t+1)+t=n*(t+1)+t+t+1 by rw [Nat.succ_mul]; omega]

variable [HasDerivedCategory C] [HasDerivedCategory D]
    (R : DerivedCategory C ⥤ DerivedCategory D) [R.CommShift ℤ] [R.IsTriangulated]



set_option maxHeartbeats 1300000 in
theorem deckKilled (a b i : ℤ) (K : DerivedCategory C) (ha : K.IsGE a) (hb : K.IsLE b)
    (f : K ⟶ K) (hf : f ≫ f = (2:ℕ) • f) (t : ℕ)
    (h : ∀ j : ℤ, a ≤ j → j ≤ b →
      (2^t:ℕ) • ((DerivedCategory.homologyFunctor) D (i-j)).map (R.map (((DerivedCategory.singleFunctor) C 0).map (((DerivedCategory.homologyFunctor) C j).map f))) = 0) :
    (2^((b-a).toNat*(t+1)+t):ℕ) • ((DerivedCategory.homologyFunctor) D i).map (R.map f) = 0 := by
  have hsq : ((DerivedCategory.homologyFunctor) D i).map (R.map f) ≫ ((DerivedCategory.homologyFunctor) D i).map (R.map f) =
      (2:ℕ) • ((DerivedCategory.homologyFunctor) D i).map (R.map f) := by
    rw [← Functor.map_comp,←Functor.map_comp,hf,Functor.map_nsmul,Functor.map_nsmul]
  rw [←powDeck hsq, ←Functor.map_nsmul, ←Functor.map_nsmul]
  apply nilpotent R a b i K ha hb
  intro j hj hj'
  simpa only [Functor.map_nsmul] using h j hj hj'


end
end AstraNil

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraCompNil
section
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Etale AstraGWX
open scoped CategoryTheory.Functor AlgebraicGeometry.Etale
namespace AstraNil
noncomputable section


set_option maxHeartbeats 920000 in
lemma passTorsion {C D : Type*} [Category C] [Category D] [Preadditive D] {R S : C ⥤ D}
    (e : R ≅ S) {M : C} (z : M ⟶ M) (n : ℕ) (h : n • S.map z = 0) : n • R.map z = 0 := by
  rw [←cancel_mono (e.hom.app M),Preadditive.nsmul_comp,e.hom.naturality,
    ←Preadditive.comp_nsmul,h,comp_zero,zero_comp]

universe gouIAstraCompNil0u gouIAstraCompNil0v
noncomputable local instance (coeff : Type gouIAstraCompNil0v) [Category.{gouIAstraCompNil0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIAstraCompNil0u + 1} coeff] {Xg Yg : Scheme.{gouIAstraCompNil0u}} (fg : Xg ⟶ Yg) : (R((fg)_*[coeff])).CommShift ℤ :=
  astraRStarShift coeff fg
noncomputable local instance (coeff : Type gouIAstraCompNil0v) [Category.{gouIAstraCompNil0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIAstraCompNil0u + 1} coeff] {Xg Yg : Scheme.{gouIAstraCompNil0u}} (fg : Xg ⟶ Yg) [HasCompactification fg] : (R(fg)_![coeff]).CommShift ℤ :=
  astraRShriekShift coeff fg
noncomputable local instance (coeff : Type gouIAstraCompNil0v) [Category.{gouIAstraCompNil0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIAstraCompNil0u + 1} coeff] {Xg Yg : Scheme.{gouIAstraCompNil0u}} (fg : Xg ⟶ Yg) : (R((fg)_*[coeff])).IsTriangulated :=
  astraRStarTriangulated coeff fg
noncomputable local instance (coeff : Type gouIAstraCompNil0v) [Category.{gouIAstraCompNil0u + 1} coeff] [Abelian coeff]
    [IsGrothendieckAbelian.{gouIAstraCompNil0u + 1} coeff] {Xg Yg : Scheme.{gouIAstraCompNil0u}} (fg : Xg ⟶ Yg) [HasCompactification fg] : (R(fg)_![coeff]).IsTriangulated :=
  astraRShriekTriangulated coeff fg
variable (Λ : Type 1) [CommRing Λ] [Finite Λ] {X Y Z : Scheme} (f : X ⟶ Y) (g : Y ⟶ Z)
    [HasCompactification f] [HasCompactification g] [HasCompactification (f ≫ g)]

set_option maxHeartbeats 920000 in
theorem composite (a b q : ℤ) (F : Sheaf X.smallEtaleTopology (ModuleCat.{1} Λ))
    (ha : (R(f)_![(ModuleCat.{1} Λ)].obj ((sing Λ X).obj F)).IsGE a) (hb : (R(f)_![(ModuleCat.{1} Λ)].obj ((sing Λ X).obj F)).IsLE b)
    (d : F ⟶ F) (hd : d ≫ d = (2:ℕ) • d) (t : ℕ)
    (h : ∀ j : ℤ, a ≤ j → j ≤ b → (2^t:ℕ) • (astraH (ModuleCat.{1} Λ) g (q-j)).map ((astraH (ModuleCat.{1} Λ) f j).map d) = 0) :
    (2^((b-a).toNat*(t+1)+t):ℕ) • (astraH (ModuleCat.{1} Λ) (f ≫ g) q).map d = 0 := by
  let x := (sing Λ X).map d
  let y := R(f)_![(ModuleCat.{1} Λ)].map x
  have hsq : y ≫ y = (2:ℕ) • y := by
    unfold y x
    rw [←Functor.map_comp,←Functor.map_comp,hd,Functor.map_nsmul,Functor.map_nsmul]
  have hh := deckKilled R(g)_![(ModuleCat.{1} Λ)] a b q _ ha hb y hsq t h
  obtain ⟨e⟩ := nonempty_iso_rightDerivedLowerShriek_comp Λ f g
  exact passTorsion (Functor.isoWhiskerRight e (DerivedCategory.homologyFunctor _ q)) x _ hh


end
end AstraNil

end
end
