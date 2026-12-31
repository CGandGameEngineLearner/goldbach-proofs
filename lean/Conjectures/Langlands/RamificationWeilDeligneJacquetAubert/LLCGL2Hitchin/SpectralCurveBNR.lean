
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Category.ModuleCat.Basic




noncomputable section
open Polynomial Module
namespace LanglandsGaloisGeo.LLCGL2Hitchin

open CategoryTheory
open Module
universe u v
variable {R : Type u} [CommRing R] {P : R[X]}

/-- The coordinate ring of the affine spectral cover, with tautological root. -/
abbrev SpectralRing (P : R[X]) := AdjoinRoot P

/-- Descent into the generally noncommutative endomorphism ring. -/
def spectralAction {M : Type v} [AddCommGroup M] [Module R M]
    (T : Module.End R M) (h : aeval T P = 0) : SpectralRing P →ₐ[R] Module.End R M :=
  Ideal.Quotient.liftₐ (Ideal.span {P}) (aeval T) fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, h, zero_mul]

section
variable {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {T : Module.End R M} {U : Module.End R N} (h : aeval T P = 0)

theorem action_mk (p : R[X]) :
    spectralAction T h (AdjoinRoot.mk P p) = aeval T p := rfl

theorem action_root : spectralAction T h (AdjoinRoot.root P) = T := aeval_X T

theorem intertwine_aeval (f : M →ₗ[R] N) (hf : ∀ x, f (T x) = U (f x))
    (p : R[X]) (x : M) : f (aeval T p x) = aeval U p (f x) := by
  induction p using Polynomial.induction_on generalizing x with
  | C a => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval U), aeval_X, aeval_X,
      mul_apply_eq_comp, mul_apply_eq_comp, ih, hf]

theorem intertwine_spectral (k : aeval U P = 0) (f : M →ₗ[R] N)
    (hf : ∀ x, f (T x) = U (f x)) (s : SpectralRing P) (x : M) :
    f (spectralAction T h s x) = spectralAction U k s (f x) := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective s
  exact intertwine_aeval f hf p x

/-- The actual quotient-module structure on the original additive group. -/
abbrev spectralModule : Module (SpectralRing P) M :=
  Module.compHom M (spectralAction T h).toRingHom

theorem action_smul (r : R) (x : M) :
    spectralAction T h (algebraMap R (SpectralRing P) r) x = r • x := by
  rw [AlgHom.commutes]
  rfl
end

/-- No freeness, finiteness or separability assumption on this category. -/
structure Higgs (P : R[X]) where
  carrier : ModuleCat.{v} R
  fieldMap : Module.End R carrier
  annihilates : aeval fieldMap P = 0

namespace Higgs

local instance category (P : R[X]) : Category (Higgs.{u,v} P) where
  Hom A B := { f : A.carrier →ₗ[R] B.carrier //
    ∀ x, f (A.fieldMap x) = B.fieldMap (f x) }
  id A := ⟨LinearMap.id, fun _ => rfl⟩
  comp f g := ⟨g.val.comp f.val, fun x => by
    simp only [LinearMap.comp_apply, f.property, g.property]⟩
  id_comp _ := Subtype.ext rfl
  comp_id _ := Subtype.ext rfl
  assoc _ _ _ := Subtype.ext rfl



def toModule (A : Higgs P) : ModuleCat (SpectralRing P) :=
  letI := spectralModule A.annihilates
  ModuleCat.of _ A.carrier

def push (P : R[X]) : Higgs.{u,v} P ⥤ ModuleCat.{v} (SpectralRing P) where
  obj := toModule
  map {A B} f :=
    letI := spectralModule A.annihilates
    letI := spectralModule B.annihilates
    ModuleCat.ofHom ({
      toFun := f.val
      map_add' := f.val.map_add
      map_smul' := intertwine_spectral A.annihilates B.annihilates f.val f.property } :
        A.carrier →ₗ[SpectralRing P] B.carrier)
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

def ofModule (A : ModuleCat.{v} (SpectralRing P)) : Higgs.{u,v} P :=
  letI : Module R A := Module.compHom A (algebraMap R (SpectralRing P))
  letI : IsScalarTower R (SpectralRing P) A :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let ρ : SpectralRing P →ₐ[R] Module.End R A := Algebra.lsmul R R A
  { carrier := ModuleCat.of R A
    fieldMap := ρ (AdjoinRoot.root P)
    annihilates := by
      change aeval (ρ (AdjoinRoot.root P)) P = 0
      rw [aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero] }

def pull (P : R[X]) : ModuleCat.{v} (SpectralRing P) ⥤ Higgs.{u,v} P where
  obj := ofModule
  map f := ⟨{
    toFun := f.hom
    map_add' := f.hom.map_add
    map_smul' := fun r => f.hom.map_smul (algebraMap R (SpectralRing P) r) },
    f.hom.map_smul (AdjoinRoot.root P)⟩
  map_id _ := Subtype.ext (LinearMap.ext fun _ => rfl)
  map_comp _ _ := Subtype.ext (LinearMap.ext fun _ => rfl)

theorem recover_smul (A : ModuleCat.{v} (SpectralRing P)) (s : SpectralRing P) (x : A) :
    (s • (show toModule (ofModule A) from x) : toModule (ofModule A)) = (s • x : A) := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective s
  let _ : Module R A := Module.compHom A (algebraMap R (SpectralRing P))
  let _ : IsScalarTower R (SpectralRing P) A :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let ρ : SpectralRing P →ₐ[R] Module.End R A := Algebra.lsmul R R A
  change aeval (ρ (AdjoinRoot.root P)) p x = ρ (AdjoinRoot.mk P p) x
  rw [aeval_algHom_apply, AdjoinRoot.aeval_eq]

def unitIso (A : Higgs.{u,v} P) : A ≅ ofModule (toModule A) where
  hom := ⟨{
    toFun := id
    map_add' := fun _ _ => rfl
    map_smul' := fun r x => (action_smul A.annihilates r x).symm },
    fun x => (LinearMap.congr_fun (action_root A.annihilates) x).symm⟩
  inv := ⟨{
    toFun := id
    map_add' := fun _ _ => rfl
    map_smul' := fun r x => action_smul A.annihilates r x },
    fun x => LinearMap.congr_fun (action_root A.annihilates) x⟩
  hom_inv_id := Subtype.ext (LinearMap.ext fun _ => rfl)
  inv_hom_id := Subtype.ext (LinearMap.ext fun _ => rfl)

def counitIso (A : ModuleCat.{v} (SpectralRing P)) : toModule (ofModule A) ≅ A :=
  letI := spectralModule (ofModule A).annihilates
  {
  hom := ModuleCat.ofHom ({
    toFun := id
    map_add' := fun _ _ => rfl
    map_smul' := recover_smul A } : toModule (ofModule A) →ₗ[SpectralRing P] A)
  inv := ModuleCat.ofHom ({
    toFun := id
    map_add' := fun _ _ => rfl
    map_smul' := fun s x => (recover_smul A s x).symm } :
      A →ₗ[SpectralRing P] toModule (ofModule A))
  hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl) }

/-- Affine BNR with both functors and both natural isomorphisms explicit.
Use `let _ := Higgs.category P` to work in this category outside this file. -/
def bnr (P : R[X]) : Higgs.{u,v} P ≌ ModuleCat.{v} (SpectralRing P) :=
  CategoryTheory.Equivalence.mk (push P) (pull P)
    (NatIso.ofComponents unitIso (fun _ => Subtype.ext (LinearMap.ext fun _ => rfl)))
    (NatIso.ofComponents counitIso
      (fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)))

end Higgs
end LanglandsGaloisGeo.LLCGL2Hitchin

