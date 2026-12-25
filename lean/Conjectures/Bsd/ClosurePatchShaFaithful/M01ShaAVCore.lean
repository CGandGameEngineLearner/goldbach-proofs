import Mathlib

/-!
Faithful sugar-free, zero-instance, zero-lemma export of the core statement layer of
OAI/NumberTheory/ShaAV.lean (`SAV.AbVar`, `SAV.Place`, `SAV.Lift`, `SAV.AbVar.H1`,
`SAV.AbVar.Sha`, `SAV.ShaFinite`, `SAV.Theorem1_2`, `SAV.MW`,
`SAV.AbVar.galoisRepresentation`, `SAV.AbVar.tateShafarevich`, and
`SAV.FiniteTateShafarevich`).

Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaAV.lean
  OAI/NumberTheory/ShaAV/Finiteness.lean
  OAI/NumberTheory/ShaAV/Descent/Interfaces.lean
  OAI/NumberTheory/ShaAV/Comparator.lean
  OAI/NumberTheory/ShaAV/Statement/{AbVar,Spec,Galois,H1,Place,Finiteness}.lean

Note: Local `letI` and inline `have` terms replace upstream `instance` and helper
`lemma` declarations so zero extra theorems, lemmas, or instances are exported.
-/

noncomputable section

namespace Conjectures.Bsd.PatchShaFaithful.SAV

open AlgebraicGeometry CategoryTheory Filter Topology
open IsDedekindDomain NumberField
open scoped MonObj

/-! ## Abelian varieties and affine charts (Statement/AbVar.lean, Statement/Spec.lean) -/

/-- Abelian variety over a field `k`: proper geometrically integral group scheme over `Spec k`. -/
structure AbVar (k : Type) [Field k] where
  sch : Over (Spec (.of k))
  proper : IsProper sch.hom
  integral : GeometricallyIntegral sch.hom
  group : GrpObj sch

/-- `Spec R` viewed as a scheme over `k`. -/
abbrev spec (k R : Type) [Field k] [CommRing R] [Algebra k R] :
    Over (Spec (.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R)))

/-- `Spec` in schemes over `k`, on `k`-algebra homomorphisms. -/
def specMap {k : Type} [Field k] {R S : Type}
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S) : spec k S ⟶ spec k R :=
  (algSpec (.of k)).map (CommAlgCat.ofHom f).op

namespace AbVar

variable {k : Type} [Field k] (A : AbVar k)

def commMonObj (A : AbVar k) :
    letI : GrpObj A.sch := A.group
    IsCommMonObj A.sch :=
  letI : GrpObj A.sch := A.group
  letI : IsProper A.sch.hom := A.proper
  letI : GeometricallyIntegral A.sch.hom := A.integral
  isCommMonObj_of_isProper_of_geometricallyIntegral A.sch

/-- Points of `A` over a `k`-algebra, in additive form. -/
def Point (R : Type) [CommRing R] [Algebra k R] : Type :=
  Additive (spec k R ⟶ A.sch)

def pointAddCommGroup (R : Type) [CommRing R] [Algebra k R] : AddCommGroup (A.Point R) :=
  letI : GrpObj A.sch := A.group
  letI : MonObj A.sch := A.group.toMonObj
  letI : IsCommMonObj A.sch := A.commMonObj
  inferInstanceAs (AddCommGroup (Additive (spec k R ⟶ A.sch)))

/-- Map of point groups induced by a `k`-algebra homomorphism. -/
def map {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S) :
    @AddMonoidHom (A.Point R) (A.Point S)
      (A.pointAddCommGroup R).toAddZeroClass.toAddZero
      (A.pointAddCommGroup S).toAddZeroClass.toAddZero :=
  letI : GrpObj A.sch := A.group
  letI : MonObj A.sch := A.group.toMonObj
  letI : IsCommMonObj A.sch := A.commMonObj
  letI := A.pointAddCommGroup R
  letI := A.pointAddCommGroup S
  { toFun := fun P => Additive.ofMul (specMap f ≫ Additive.toMul P)
    map_zero' := by
      change Additive.ofMul (specMap f ≫ (1 : spec k R ⟶ A.sch)) = Additive.ofMul 1
      exact congrArg Additive.ofMul (MonObj.comp_one (M := A.sch) (specMap f))
    map_add' := fun P Q => by
      change Additive.ofMul (specMap f ≫ (Additive.toMul P * Additive.toMul Q)) =
        Additive.ofMul (specMap f ≫ Additive.toMul P * specMap f ≫ Additive.toMul Q)
      exact congrArg Additive.ofMul (MonObj.comp_mul (M := A.sch) (specMap f) (Additive.toMul P) (Additive.toMul Q)) }

end AbVar

/-! ## Absolute Galois group maps (Statement/Galois.lean) -/

/-- Absolute Galois group of a field `K` with Krull topology. -/
abbrev GK (K : Type) [Field K] := Gal(AlgebraicClosure K/K)

/-- Embedding `K →ₐ[k] L` bundled with an extension to algebraic closures. -/
structure Lift (k K L : Type) [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] where
  base : K →ₐ[k] L
  top : AlgebraicClosure K →ₐ[k] AlgebraicClosure L
  comm : ∀ x, top (algebraMap K _ x) = algebraMap L _ (base x)

/-- View an absolute Galois element as a `k`-algebra endomorphism. -/
def galHom (k : Type) [Field k] {K : Type} [Field K] [Algebra k K] (σ : GK K) :
    AlgebraicClosure K →ₐ[k] AlgebraicClosure K :=
  σ.toAlgHom.restrictScalars k

namespace Lift

/-- Choose a lift of a `k`-embedding `K →ₐ[k] L` to algebraic closures. -/
def of {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    (f : K →ₐ[k] L) : Lift k K L :=
  let ext : ∃ g : AlgebraicClosure K →ₐ[k] AlgebraicClosure L,
      ∀ x, g (algebraMap K _ x) = ((IsScalarTower.toAlgHom k L (AlgebraicClosure L)).comp f) x := by
    let f' := (IsScalarTower.toAlgHom k L (AlgebraicClosure L)).comp f
    let _ := f'.toRingHom.toAlgebra
    have : IsScalarTower k K (AlgebraicClosure L) :=
      .of_algebraMap_eq fun x => (f'.commutes x).symm
    let g : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
    exact ⟨g.restrictScalars k, g.commutes⟩
  { base := f
    top := ext.choose
    comm := ext.choose_spec }

/-- Restrict an automorphism of `AlgebraicClosure L` along `f.top`. -/
def res {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    (f : Lift k K L) : GK L →* GK K :=
  have exists_res : ∀ σ : GK L, ∃ τ : GK K, ∀ x, f.top (τ x) = σ (f.top x) := by
    intro σ
    let g : AlgebraicClosure K →ₐ[k] AlgebraicClosure L := (galHom k σ).comp f.top
    have h : ∀ x, f.top (algebraMap K _ x) = g (algebraMap K _ x) := by
      intro x
      change f.top (algebraMap K _ x) = σ (f.top (algebraMap K _ x))
      rw [f.comm, AlgEquiv.commutes]
    let _ := f.top.toRingHom.toAlgebra
    let _ := (f.top.toRingHom.comp (algebraMap K _)).toAlgebra
    have : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L) :=
      .of_algebraMap_eq fun _ => rfl
    let i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L :=
      { g.toRingHom with commutes' := fun x => (h x).symm }
    exact ⟨i.restrictNormal' (AlgebraicClosure K), i.restrictNormal_commutes _⟩
  MonoidHom.mk' (fun σ => (exists_res σ).choose) (by
    intro σ τ
    ext x
    apply f.top.injective
    have hσ := (exists_res σ).choose_spec
    have hτ := (exists_res τ).choose_spec
    have hστ := (exists_res (σ * τ)).choose_spec
    change f.top ((exists_res (σ * τ)).choose x) =
      f.top ((exists_res σ).choose ((exists_res τ).choose x))
    rw [hστ, hσ, hτ]
    rfl)

/-- Compose two lifts. -/
def comp {k K L M : Type} [Field k] [Field K] [Field L] [Field M]
    [Algebra k K] [Algebra k L] [Algebra k M]
    (g : Lift k L M) (f : Lift k K L) : Lift k K M where
  base := g.base.comp f.base
  top := g.top.comp f.top
  comm x := by rw [AlgHom.comp_apply, AlgHom.comp_apply, f.comm, g.comm]

/-- Identity lift. -/
def id (k K : Type) [Field k] [Field K] [Algebra k K] : Lift k K K where
  base := AlgHom.id _ _
  top := AlgHom.id _ _
  comm _ := rfl

end Lift

/-! ## First Galois cohomology (Statement/H1.lean) -/

namespace AbVar

variable {k : Type} [Field k] (A : AbVar k)

/-- Natural Galois action on geometric points. -/
def act {K : Type} [Field K] [Algebra k K] (σ : GK K) :
    @AddMonoidHom (A.Point (AlgebraicClosure K)) (A.Point (AlgebraicClosure K))
      (A.pointAddCommGroup (AlgebraicClosure K)).toAddZeroClass.toAddZero
      (A.pointAddCommGroup (AlgebraicClosure K)).toAddZeroClass.toAddZero :=
  A.map (galHom k σ)

/-- Continuous (locally constant) crossed homomorphisms `GK K → A(Kbar)`. -/
def Z (K : Type) [Field K] [Algebra k K] :
    @AddSubgroup (GK K → A.Point (AlgebraicClosure K))
      (by
        letI := A.pointAddCommGroup (AlgebraicClosure K)
        infer_instance) := by
  letI := A.pointAddCommGroup (AlgebraicClosure K)
  refine
    { carrier := {z | IsLocallyConstant z ∧ ∀ σ τ, z (σ * τ) = z σ + A.act σ (z τ)}
      zero_mem' := ⟨.zero, by
        intro σ τ
        change (0 : A.Point (AlgebraicClosure K)) = 0 + A.act σ 0
        rw [map_zero, add_zero]⟩, add_mem' := fun {a b} ha hb => ⟨ha.1.add hb.1, fun σ τ => by
        simp only [Pi.add_apply, ha.2, hb.2, map_add]; abel⟩
      neg_mem' := fun {a} ha => ⟨ha.1.neg, fun σ τ => by
        simp only [Pi.neg_apply, ha.2, map_neg]; abel⟩ }

/-- Coboundary map `P ↦ (σ ↦ σ P - P)`. -/
def d (K : Type) [Field K] [Algebra k K] :
    @AddMonoidHom (A.Point (AlgebraicClosure K)) (A.Z K)
      (A.pointAddCommGroup (AlgebraicClosure K)).toAddZeroClass.toAddZero
      (by
        letI := A.pointAddCommGroup (AlgebraicClosure K)
        infer_instance) := by
  letI : GrpObj A.sch := A.group
  letI : MonObj A.sch := A.group.toMonObj
  letI : IsCommMonObj A.sch := A.commMonObj
  letI := A.pointAddCommGroup (AlgebraicClosure K)
  have specMap_comp_h : ∀ {R S T : Type} [CommRing R] [Algebra k R]
      [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]
      (g : S →ₐ[k] T) (f : R →ₐ[k] S),
      specMap (g.comp f) = specMap g ≫ specMap f := by
    intro R S T _ _ _ _ _ _ g f
    ext1
    exact Spec.map_comp (CommRingCat.ofHom f.toRingHom) (CommRingCat.ofHom g.toRingHom)
  have specMap_surj_h : ∀ {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
      (f : spec k S ⟶ spec k R), ∃ g : R →ₐ[k] S, specMap g = f := by
    intro R S _ _ _ _ f
    let g : CommRingCat.of R ⟶ CommRingCat.of S := Spec.preimage f.left
    have hg : Spec.map g = f.left := Spec.map_preimage _
    have hc : CommRingCat.ofHom (algebraMap k R) ≫ g =
        CommRingCat.ofHom (algebraMap k S) := by
      apply Spec.map_injective
      rw [Spec.map_comp, hg]
      exact f.w
    refine ⟨⟨g.hom, fun x => congrArg (fun h => CommRingCat.Hom.hom h x) hc⟩, ?_⟩
    ext1
    exact hg
  have eventually_fixed_h : ∀ x : AlgebraicClosure K, ∀ᶠ σ : GK K in 𝓝 1, σ x = x := by
    intro x
    refine (krullTopology_mem_nhds_one_iff ..).mpr
      ⟨IntermediateField.adjoin K {x},
       IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x), ?_⟩
    exact fun σ h => (IntermediateField.mem_fixingSubgroup_iff ..).mp h x
      (IntermediateField.mem_adjoin_simple_self K x)
  have cont_act : ∀ P : A.Point (AlgebraicClosure K),
      IsLocallyConstant (fun σ : GK K => A.act σ P) := by
    intro P
    let p : spec k (AlgebraicClosure K) ⟶ A.sch := Additive.toMul P
    letI : Unique (spec k (AlgebraicClosure K)).left :=
      inferInstanceAs (Unique (Spec (.of (AlgebraicClosure K))))
    obtain ⟨R, fR, hfR, hx, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
      (show p.left default ∈ (⊤ : A.sch.left.Opens) from trivial)
    letI : Algebra k R := (Spec.preimage (fR ≫ A.sch.hom)).hom.toAlgebra
    have hw : fR ≫ A.sch.hom = (spec k R).hom := (Spec.map_preimage _).symm
    let i : spec k R ⟶ A.sch := Over.homMk fR hw
    haveI : IsOpenImmersion i.left := hfR
    have hrange : Set.range p.left ⊆ Set.range i.left := by
      rintro _ ⟨x, rfl⟩
      rwa [Unique.eq_default x]
    let m : spec k (AlgebraicClosure K) ⟶ spec k R :=
      Over.homMk (IsOpenImmersion.lift _ _ hrange)
        (by rw [← i.w, ← Category.assoc, IsOpenImmersion.lift_fac, p.w])
    obtain ⟨f, hf⟩ := specMap_surj_h m
    have hfac : specMap f ≫ i = p := by
      rw [hf]
      ext1
      exact IsOpenImmersion.lift_fac _ _ hrange
    have hlt_A : LocallyOfFiniteType A.sch.hom :=
      letI := A.proper; inferInstance
    have hlt_i : LocallyOfFiniteType (spec k R).hom := by
      rw [← i.w]; infer_instance
    have hft : Algebra.FiniteType k R :=
      RingHom.finiteType_algebraMap.mp (HasRingHomProperty.Spec_iff.mp hlt_i)
    obtain ⟨S, hS⟩ := hft.out
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun τ => ?_
    have h : ∀ᶠ σ : GK K in 𝓝 τ, ∀ x ∈ S, σ (f x) = τ (f x) := by
      refine (eventually_all_finset S).mpr fun x _ => ?_
      have htend : Tendsto (fun σ : GK K => τ⁻¹ * σ) (𝓝 τ) (𝓝 1) := by
        simpa using (continuous_id'.const_mul τ⁻¹).tendsto τ
      filter_upwards [htend.eventually (eventually_fixed_h (f x))] with σ hσ
      exact calc
        σ (f x) = (τ * (τ⁻¹ * σ)) (f x) := by rw [mul_inv_cancel_left]
        _ = τ (f x) := by rw [AlgEquiv.mul_apply, hσ]
    filter_upwards [h] with σ hσ
    have heq : (galHom k σ).comp f = (galHom k τ).comp f :=
      AlgHom.ext_of_adjoin_eq_top hS hσ
    change Additive.ofMul (specMap (galHom k σ) ≫ p) =
      Additive.ofMul (specMap (galHom k τ) ≫ p)
    congr 1
    rw [← hfac, ← Category.assoc, ← Category.assoc, ← specMap_comp_h, ← specMap_comp_h, heq]
  have act_mul_h : ∀ (σ τ : GK K) (P : A.Point (AlgebraicClosure K)),
      A.act (σ * τ) P = A.act σ (A.act τ P) := by
    intro σ τ P
    change specMap ((galHom k σ).comp (galHom k τ)) ≫ Additive.toMul P = _
    rw [specMap_comp_h, Category.assoc]
    rfl
  exact
    { toFun := fun P =>
        ⟨fun σ => A.act σ P - P,
         (cont_act P).comp (· - P),
         fun σ τ => by beta_reduce; rw [act_mul_h, map_sub]; abel⟩
      map_zero' := Subtype.ext (funext fun σ => by
        change A.act σ 0 - 0 = 0
        rw [map_zero, sub_zero])
      map_add' := fun P Q => Subtype.ext (funext fun σ => by
        change A.act σ (P + Q) - (P + Q) = (A.act σ P - P) + (A.act σ Q - Q)
        rw [map_add]; abel) }

/-- First Galois cohomology `H¹(K, A)` for a field extension `K/k`. -/
def H1 (K : Type) [Field K] [Algebra k K] : Type :=
  letI := A.pointAddCommGroup (AlgebraicClosure K)
  (A.Z K) ⧸ (A.d K).range

def h1AddCommGroup (K : Type) [Field K] [Algebra k K] : AddCommGroup (A.H1 K) :=
  letI := A.pointAddCommGroup (AlgebraicClosure K)
  inferInstanceAs (AddCommGroup ((A.Z K) ⧸ (A.d K).range))

/-- Class of a 1-cocycle in `H¹(K, A)`. -/
def mkClass (K : Type) [Field K] [Algebra k K] :
    @AddMonoidHom (A.Z K) (A.H1 K)
      (by
        letI := A.pointAddCommGroup (AlgebraicClosure K)
        infer_instance)
      (A.h1AddCommGroup K).toAddZeroClass.toAddZero :=
  letI := A.pointAddCommGroup (AlgebraicClosure K)
  QuotientAddGroup.mk' _

/-- Restrict a 1-cocycle along a `Lift k K L`. -/
def resZ {K L : Type} [Field K] [Field L] [Algebra k K] [Algebra k L]
    (f : Lift k K L) :
    @AddMonoidHom (A.Z K) (A.Z L)
      (by
        letI := A.pointAddCommGroup (AlgebraicClosure K)
        infer_instance)
      (by
        letI := A.pointAddCommGroup (AlgebraicClosure L)
        infer_instance) := by
  letI : GrpObj A.sch := A.group
  letI : MonObj A.sch := A.group.toMonObj
  letI : IsCommMonObj A.sch := A.commMonObj
  letI := A.pointAddCommGroup (AlgebraicClosure K)
  letI := A.pointAddCommGroup (AlgebraicClosure L)
  have cont_res : Continuous f.res := by
    refine continuous_of_continuousAt_one _ ?_
    rw [ContinuousAt, map_one]
    intro s hs
    obtain ⟨E, hE, h⟩ := (krullTopology_mem_nhds_one_iff ..).mp hs
    haveI : FiniteDimensional K E := hE
    let b := Module.finBasis K E
    have eventually_fixed_L : ∀ y : AlgebraicClosure L, ∀ᶠ σ : GK L in 𝓝 1, σ y = y := by
      intro y
      refine (krullTopology_mem_nhds_one_iff ..).mpr
        ⟨IntermediateField.adjoin L {y},
         IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y), ?_⟩
      exact fun σ hσ => (IntermediateField.mem_fixingSubgroup_iff ..).mp hσ y
        (IntermediateField.mem_adjoin_simple_self L y)
    have hevent : ∀ᶠ σ : GK L in 𝓝 1, ∀ i, σ (f.top (b i)) = f.top (b i) :=
      eventually_all.mpr fun _ => eventually_fixed_L _
    change ∀ᶠ σ in 𝓝 1, f.res σ ∈ s
    filter_upwards [hevent] with σ hσ
    have hres_spec : ∀ (σ : GK L) (x : AlgebraicClosure K),
        f.top (f.res σ x) = σ (f.top x) := by
      intro σ x
      unfold Lift.res
      exact (show ∃ τ : GK K, ∀ y, f.top (τ y) = σ (f.top y) from by
        let g : AlgebraicClosure K →ₐ[k] AlgebraicClosure L := (galHom k σ).comp f.top
        have h : ∀ y, f.top (algebraMap K _ y) = g (algebraMap K _ y) := by
          intro y
          change f.top (algebraMap K _ y) = σ (f.top (algebraMap K _ y))
          rw [f.comm, AlgEquiv.commutes]
        let _ := f.top.toRingHom.toAlgebra
        let _ := (f.top.toRingHom.comp (algebraMap K _)).toAlgebra
        have : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L) :=
          .of_algebraMap_eq fun _ => rfl
        let i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L :=
          { g.toRingHom with commutes' := fun y => (h y).symm }
        exact ⟨i.restrictNormal' (AlgebraicClosure K), i.restrictNormal_commutes _⟩).choose_spec x
    have eq : ((f.res σ).toAlgHom.comp E.val).toLinearMap = E.val.toLinearMap :=
      b.ext fun i => f.top.injective ((hres_spec σ (b i)).trans (hσ i))
    exact h ((E.mem_fixingSubgroup_iff _).mpr fun x hx => DFunLike.congr_fun eq ⟨x, hx⟩)
  have map_act_h : ∀ (σ : GK L) (P : A.Point (AlgebraicClosure K)),
      A.map f.top (A.act (f.res σ) P) = A.act σ (A.map f.top P) := by
    intro σ P
    have hres_spec : ∀ x : AlgebraicClosure K, f.top (f.res σ x) = σ (f.top x) := by
      intro x
      unfold Lift.res
      exact (show ∃ τ : GK K, ∀ y, f.top (τ y) = σ (f.top y) from by
        let g : AlgebraicClosure K →ₐ[k] AlgebraicClosure L := (galHom k σ).comp f.top
        have h : ∀ y, f.top (algebraMap K _ y) = g (algebraMap K _ y) := by
          intro y
          change f.top (algebraMap K _ y) = σ (f.top (algebraMap K _ y))
          rw [f.comm, AlgEquiv.commutes]
        let _ := f.top.toRingHom.toAlgebra
        let _ := (f.top.toRingHom.comp (algebraMap K _)).toAlgebra
        have : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L) :=
          .of_algebraMap_eq fun _ => rfl
        let i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L :=
          { g.toRingHom with commutes' := fun y => (h y).symm }
        exact ⟨i.restrictNormal' (AlgebraicClosure K), i.restrictNormal_commutes _⟩).choose_spec x
    have hcomp : f.top.comp (galHom k (f.res σ)) = (galHom k σ).comp f.top :=
      AlgHom.ext hres_spec
    have specMap_comp_h : ∀ {R S T : Type} [CommRing R] [Algebra k R]
        [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]
        (g : S →ₐ[k] T) (h' : R →ₐ[k] S),
        specMap (g.comp h') = specMap g ≫ specMap h' := by
      intro R S T _ _ _ _ _ _ g h'
      ext1
      exact Spec.map_comp (CommRingCat.ofHom h'.toRingHom) (CommRingCat.ofHom g.toRingHom)
    change specMap f.top ≫ (specMap (galHom k (f.res σ)) ≫ Additive.toMul P) =
      specMap (galHom k σ) ≫ (specMap f.top ≫ Additive.toMul P)
    rw [← Category.assoc, ← Category.assoc, ← specMap_comp_h, ← specMap_comp_h, hcomp]
  exact
    { toFun := fun z =>
        ⟨fun σ => A.map f.top (z.1 (f.res σ)),
         (z.2.1.comp_continuous cont_res).comp _,
         fun σ τ => by beta_reduce; rw [map_mul, z.2.2, map_add, map_act_h]⟩
      map_zero' := Subtype.ext (funext fun _ => (A.map f.top).map_zero)
      map_add' := fun _ _ => Subtype.ext (funext fun _ => (A.map f.top).map_add _ _) }

/-- Restriction on first Galois cohomology along a `Lift k K L`. -/
def res {K L : Type} [Field K] [Field L] [Algebra k K] [Algebra k L]
    (f : Lift k K L) :
    @AddMonoidHom (A.H1 K) (A.H1 L)
      (A.h1AddCommGroup K).toAddZeroClass.toAddZero
      (A.h1AddCommGroup L).toAddZeroClass.toAddZero := by
  letI : GrpObj A.sch := A.group
  letI : MonObj A.sch := A.group.toMonObj
  letI : IsCommMonObj A.sch := A.commMonObj
  letI := A.pointAddCommGroup (AlgebraicClosure K)
  letI := A.pointAddCommGroup (AlgebraicClosure L)
  have map_act_h : ∀ (σ : GK L) (P : A.Point (AlgebraicClosure K)),
      A.map f.top (A.act (f.res σ) P) = A.act σ (A.map f.top P) := by
    intro σ P
    have hres_spec : ∀ x : AlgebraicClosure K, f.top (f.res σ x) = σ (f.top x) := by
      intro x
      unfold Lift.res
      exact (show ∃ τ : GK K, ∀ y, f.top (τ y) = σ (f.top y) from by
        let g : AlgebraicClosure K →ₐ[k] AlgebraicClosure L := (galHom k σ).comp f.top
        have h : ∀ y, f.top (algebraMap K _ y) = g (algebraMap K _ y) := by
          intro y
          change f.top (algebraMap K _ y) = σ (f.top (algebraMap K _ y))
          rw [f.comm, AlgEquiv.commutes]
        let _ := f.top.toRingHom.toAlgebra
        let _ := (f.top.toRingHom.comp (algebraMap K _)).toAlgebra
        have : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L) :=
          .of_algebraMap_eq fun _ => rfl
        let i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L :=
          { g.toRingHom with commutes' := fun y => (h y).symm }
        exact ⟨i.restrictNormal' (AlgebraicClosure K), i.restrictNormal_commutes _⟩).choose_spec x
    have hcomp : f.top.comp (galHom k (f.res σ)) = (galHom k σ).comp f.top :=
      AlgHom.ext hres_spec
    have specMap_comp_h : ∀ {R S T : Type} [CommRing R] [Algebra k R]
        [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]
        (g : S →ₐ[k] T) (h' : R →ₐ[k] S),
        specMap (g.comp h') = specMap g ≫ specMap h' := by
      intro R S T _ _ _ _ _ _ g h'
      ext1
      exact Spec.map_comp (CommRingCat.ofHom h'.toRingHom) (CommRingCat.ofHom g.toRingHom)
    change specMap f.top ≫ (specMap (galHom k (f.res σ)) ≫ Additive.toMul P) =
      specMap (galHom k σ) ≫ (specMap f.top ≫ Additive.toMul P)
    rw [← Category.assoc, ← Category.assoc, ← specMap_comp_h, ← specMap_comp_h, hcomp]
  exact QuotientAddGroup.map _ _ (A.resZ f) (by
    rintro _ ⟨P, rfl⟩
    refine ⟨A.map f.top P, Subtype.ext (funext fun σ => ?_)⟩
    change A.act σ (A.map f.top P) - A.map f.top P =
      A.map f.top (A.act (f.res σ) P - P)
    rw [map_sub, map_act_h])

end AbVar

/-! ## Places of a number field and Sha (Statement/Place.lean, Statement/Finiteness.lean) -/

/-- Places of a number field: infinite places and nonzero prime ideals. -/
inductive Place (K : Type) [Field K] [NumberField K]
  | infinite (v : InfinitePlace K)
  | finite (v : HeightOneSpectrum (𝓞 K))

namespace Place

variable {K : Type} [Field K] [NumberField K]

/-- Completion at a place `v`. -/
def Completion : Place K → Type
  | .infinite v => v.Completion
  | .finite v => v.adicCompletion K

def normedField (v : Place K) : NormedField v.Completion :=
  match v with
  | .infinite w => inferInstanceAs (NormedField w.Completion)
  | .finite w => inferInstanceAs (NormedField (w.adicCompletion K))

def algebraK (v : Place K) :
    @Algebra K v.Completion _ (v.normedField.toField.toCommSemiring.toSemiring) :=
  match v with
  | .infinite w => inferInstanceAs (Algebra K w.Completion)
  | .finite w => inferInstanceAs (Algebra K (w.adicCompletion K))

def algebra (v : Place K) {k : Type} [Field k] [Algebra k K] :
    @Algebra k v.Completion _ (v.normedField.toField.toCommSemiring.toSemiring) :=
  match v with
  | .infinite w => inferInstanceAs (Algebra k w.Completion)
  | .finite w => inferInstanceAs (Algebra k (w.adicCompletion K))

def isScalarTower (v : Place K) {k : Type} [Field k] [Algebra k K] :
    letI := v.normedField.toField
    letI := v.algebraK
    letI := v.algebra (k := k)
    IsScalarTower k K v.Completion := by
  cases v with
  | infinite w =>
    change IsScalarTower k K w.Completion
    exact IsScalarTower.of_algebraMap_eq fun _ => rfl
  | finite w =>
    change IsScalarTower k K (w.adicCompletion K)
    exact inferInstance

/-- Choose a lift of `K → v.Completion` to algebraic closures. -/
def lift (v : Place K) (k : Type) [Field k] [Algebra k K] :
    letI := v.normedField.toField
    letI := v.algebra (k := k)
    Lift k K v.Completion :=
  letI := v.normedField.toField
  letI := v.algebraK
  letI := v.algebra (k := k)
  letI := v.isScalarTower (k := k)
  Lift.of (IsScalarTower.toAlgHom k K v.Completion)

end Place

namespace AbVar

variable {k : Type} [Field k] (A : AbVar k)
  (K : Type) [Field K] [NumberField K] [Algebra k K]

/-- Localization map `H¹(K, A) → ∏_v H¹(K_v, A)`. -/
def localization :
    @AddMonoidHom (A.H1 K) (∀ v : Place K, letI := v.normedField.toField; letI := v.algebra (k := k); A.H1 v.Completion)
      (A.h1AddCommGroup K).toAddZeroClass.toAddZero
      (by
        letI : ∀ v : Place K, AddCommGroup
          (letI := v.normedField.toField; letI := v.algebra (k := k); A.H1 v.Completion) :=
          fun v =>
            letI := v.normedField.toField
            letI := v.algebra (k := k)
            A.h1AddCommGroup v.Completion
        infer_instance) :=
  letI := A.h1AddCommGroup K
  letI : ∀ v : Place K, AddCommGroup
    (letI := v.normedField.toField; letI := v.algebra (k := k); A.H1 v.Completion) :=
    fun v =>
      letI := v.normedField.toField
      letI := v.algebra (k := k)
      A.h1AddCommGroup v.Completion
  AddMonoidHom.pi fun v =>
    letI := v.normedField.toField
    letI := v.algebra (k := k)
    A.res (v.lift k)

/-- Tate–Shafarevich group `Sha(A/K)`. -/
def Sha :
    @AddSubgroup (A.H1 K) (A.h1AddCommGroup K).toAddGroup :=
  letI := A.h1AddCommGroup K
  letI : ∀ v : Place K, AddCommGroup
    (letI := v.normedField.toField; letI := v.algebra (k := k); A.H1 v.Completion) :=
    fun v =>
      letI := v.normedField.toField
      letI := v.algebra (k := k)
      A.h1AddCommGroup v.Completion
  (A.localization K).ker

/-- Natural continuous Galois representation on discrete geometric points `A(kbar)`. -/
def galoisRepresentation (A : AbVar k) : TopRep ℤ (Field.absoluteGaloisGroup k) :=
  letI : GrpObj A.sch := A.group
  letI : MonObj A.sch := A.group.toMonObj
  letI : IsCommMonObj A.sch := A.commMonObj
  letI := A.pointAddCommGroup (AlgebraicClosure k)
  letI : TopologicalSpace (A.Point (AlgebraicClosure k)) := ⊥
  letI : DiscreteTopology (A.Point (AlgebraicClosure k)) := ⟨rfl⟩
  TopRep.of <| ContRepresentation.ofMonoidHom
    { toFun := fun σ =>
        { toLinearMap := (A.map σ.toAlgHom).toIntLinearMap
          cont := continuous_of_discreteTopology }
      map_one' := by
        ext P
        have h : specMap (AlgHom.id k (AlgebraicClosure k)) = 𝟙 _ :=
          (algSpec (.of k)).map_id (.op (CommAlgCat.of k (AlgebraicClosure k)))
        exact congrArg Additive.ofMul (by
          change specMap (AlgHom.id k (AlgebraicClosure k)) ≫ Additive.toMul P = Additive.toMul P
          rw [h, Category.id_comp])
      map_mul' := fun σ τ => by
        ext P
        have h : specMap (σ.toAlgHom.comp τ.toAlgHom) =
            specMap σ.toAlgHom ≫ specMap τ.toAlgHom :=
          (algSpec (.of k)).map_comp (CommAlgCat.ofHom σ.toAlgHom).op
            (CommAlgCat.ofHom τ.toAlgHom).op
        exact congrArg Additive.ofMul (by
          change specMap (σ.toAlgHom.comp τ.toAlgHom) ≫ Additive.toMul P =
            specMap σ.toAlgHom ≫ (specMap τ.toAlgHom ≫ Additive.toMul P)
          rw [h, Category.assoc]) }

/-- Tate–Shafarevich subgroup via Mathlib `ContinuousCohomology.tateShafarevich`
    (matching OAI/NumberTheory/ShaAV/Comparator.lean). -/
def tateShafarevich [NumberField k] (A : AbVar k) :
    AddSubgroup (continuousCohomology 1 A.galoisRepresentation) :=
  ContinuousCohomology.tateShafarevich
      (fun v : InfinitePlace k => v.Completion) A.galoisRepresentation 1 ⊓
    ContinuousCohomology.tateShafarevich
      (fun v : HeightOneSpectrum (𝓞 k) => v.adicCompletion k) A.galoisRepresentation 1

end AbVar

/-- Finiteness of `Sha(A/K)` for all abelian varieties `A/k` and finite extensions `K/k`
    (`SAV.ShaFinite` / `SAV.afterBaseChange` in OAI/NumberTheory/ShaAV/Finiteness.lean). -/
def ShaFinite : Prop :=
  ∀ {k : Type} [Field k] [NumberField k] (A : AbVar k)
    (K : Type) [Field K] [NumberField K] [Algebra k K], Finite (A.Sha K)

/-- Theorem 1.2 of ShaAV: finiteness of `Sha(A/k)` for all abelian varieties over number fields
    (`SAV.Theorem1_2` / `SAV.main` in OAI/NumberTheory/ShaAV/Finiteness.lean). -/
def Theorem1_2 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (A : AbVar k), Finite (A.Sha k)

/-- Mordell–Weil theorem for abelian varieties over number fields
    (`SAV.MW` / `SAV.mordellWeil` in OAI/NumberTheory/ShaAV/Finiteness.lean). -/
def MW : Prop :=
  ∀ {k : Type} [Field k] [NumberField k] (A : AbVar k)
    (K : Type) [Field K] [NumberField K] [Algebra k K],
    letI := A.pointAddCommGroup K
    Module.Finite ℤ (A.Point K)

/-- Finiteness of `ContinuousCohomology.tateShafarevich` for abelian varieties over number fields
    (`SAV.AbVar.finite_tateShafarevich` in OAI/NumberTheory/ShaAV/Comparator.lean). -/
def FiniteTateShafarevich : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (A : AbVar k), Finite A.tateShafarevich

end Conjectures.Bsd.PatchShaFaithful.SAV
