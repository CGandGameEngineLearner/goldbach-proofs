import New.Derivatives.Vacuum.MarkedKernelDivisionOrbit

/-! # Reduction of every section of an occupied physical prime kernel -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField New New.Space New.Raynaud
open MonoidalCategory CartesianMonoidalCategory CartierTorsionTower
open scoped Classical

namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k}
    {s : ℕ} {L : IntermediateField ℚ ℂ} [NumberField L] (G : IntegralCMStage P s L)
    (p : ℕ) [Fact p.Prime] [PadicPlace p]

local notation "𝒱" => embValRing (p := p)
local notation "𝒟" => valRingCp p

attribute [local instance] geometricChartAlgebra

/-- Every section annihilated by the occupied prime ideal specializes to zero.
The section is arbitrary and the mark supplies its own Raynaud kernel. -/
theorem IntegralCMStage.primeKernelSection_reduces_to_zero (τ : InfinitePlace (P.E s)) :
    letI := G.action
    let A := (Over.pullback (integralBase L.val.toRingHom p)).obj G.principal.group
    let w := placeOfEmb (ιₚ.comp (Φ τ))
    ∀ x : 𝟙_ _ ⟶ A, (∀ a ∈ w.asIdeal, a • x = 0) →
      specMap (IsLocalRing.residue 𝒟) ≫ specMap (algebraMap 𝒱 𝒟) ≫ x.left =
        specMap (IsLocalRing.residue 𝒟) ≫ specMap (algebraMap 𝒱 𝒟) ≫ (0 : 𝟙_ _ ⟶ A).left := by
  let := G.action
  intro A w x ann
  let base : specOver 𝒱 𝒱 ≅ 𝟙_ (Over (Spec (.of 𝒱))) := Over.isoMk (Iso.refl _) (by simp [specOver])
  obtain ⟨B,j,grp,act,Ψ,T,t,f,ker,_,square,prim,tower⟩ := G.divisionTowerAtMark p τ
  let := grp
  let := act
  have := ker.2.2.2.1
  obtain ⟨b,hb⟩ := (ker.2.2.2.2.1 (base.hom ≫ x)).mpr ((Submodule.mem_torsionBySet_iff _ _).mpr
    (fun ⟨a,ha⟩ ↦ by rw [← ModuleObj.comp_smul, ann a ha, comp_zero]))
  obtain ⟨h,rfl⟩ := specOver.map_bijective.surjective b
  have nz : specOver.map f ≠ 0 := by
    intro eq
    apply prim.ne_one (Fact.out : p.Prime).one_lt
    have read := T.read 1 (f.comp t)
    rw [← specOver.map_comp,Category.assoc,square,eq,AddMonObj.zero_comp,Ψ.map_zero_eq_one] at read
    exact read
  let emb := Algebra.ofId 𝒱 ℂ
  let inc := Algebra.ofId 𝒱 𝒟
  obtain ⟨a,l,values,scalar⟩ := ker.exists_scalar_reading nz (emb.comp h)
  obtain ⟨U,z,m,_,_,_,localChart,⟨Y,hY⟩,_⟩ := G.exists_marked_exponential_chart p
  obtain ⟨u,e,_,_,read,first,_⟩ := tower _ _ _ localChart.1 Y hY
  let red := Ideal.Quotient.mkₐ 𝒱 (IsLocalRing.maximalIdeal 𝒟)
  have baseChange : inc.comp h = u.comp l := by
    ext1 v
    apply Subtype.ext
    exact (congrArg (ιₚ (p := p)) (DFunLike.congr_fun values v)).symm.trans (read (l v)).symm
  have det : specOver.map red ≫ (specOver.map u ≫ j) = 0 :=
    first ▸ evaluation_specializes_to_zero hY e
  have killed : specOver.map red ≫ specOver.map inc ≫ base.hom ≫ x = 0 := by
    rw [← hb,← Category.assoc (specOver.map inc),specOver.map_comp,baseChange,
      ← specOver.map_comp,Category.assoc,scalar,ModuleObj.comp_smul,ModuleObj.comp_smul,det,smul_zero]
  have orig : specOver.map red ≫ specOver.map inc ≫ base.hom ≫ (0 : 𝟙_ _ ⟶ A) = 0 := by simp
  have eq := congrArg Over.Hom.left (killed.trans orig.symm)
  simp only [Over.comp_left,show base.hom.left = 𝟙 _ from rfl,Category.id_comp] at eq
  exact eq

/-- The precise residue equality for the local exponential used in evaluating
the integral adjoint unit. Annihilation is tested in the actual period lattice. -/
theorem IntegralCMStage.expMap_at_mark_reduces_to_zero (τ : InfinitePlace (P.E s))
    (u : P.Φ s × Unit → ℂ)
    (torsion : ∀ a ∈ (placeOfEmb (ιₚ.comp (Φ τ))).asIdeal, cmActionFock (P.E s) Unit a u ∈ realLattice (P.E s) Unit) :
    let A := (Over.pullback (integralBase L.val.toRingHom p)).obj G.principal.group
    let U := (G.overPlace p).choose
    specMap (IsLocalRing.residue 𝒟) ≫ specMap (algebraMap 𝒱 𝒟) ≫ (U.expMap u).left =
      specMap (IsLocalRing.residue 𝒟) ≫ specMap (algebraMap 𝒱 𝒟) ≫ (0 : 𝟙_ _ ⟶ A).left := by
  let := G.action
  intro A U
  apply G.primeKernelSection_reduces_to_zero p τ
  intro a ha
  rw [← (G.overPlace p).choose_spec.2.2.1 a u]
  exact (U.eq_zero_iff _).mp ((G.overPlace p).choose_spec.1.symm ▸ torsion a ha)

/-- Fix a second generator for the occupied prime alongside p. A division
label belongs to this kernel as soon as its two generator multiples are periods. -/
theorem IntegralCMStage.exists_generator_reduces_to_zero (τ : InfinitePlace (P.E s)) :
    let w := placeOfEmb (ιₚ.comp (Φ τ))
    let A := (Over.pullback (integralBase L.val.toRingHom p)).obj G.principal.group
    let U := (G.overPlace p).choose
    ∃ π : 𝓞 (P.E s), w.asIdeal = Ideal.span {(p : 𝓞 (P.E s)), π} ∧
      ∀ u : P.Φ s × Unit → ℂ, p • u ∈ realLattice (P.E s) Unit →
        cmActionFock (P.E s) Unit π u ∈ realLattice (P.E s) Unit →
        specMap (IsLocalRing.residue 𝒟) ≫ specMap (algebraMap 𝒱 𝒟) ≫ (U.expMap u).left =
          specMap (IsLocalRing.residue 𝒟) ≫ specMap (algebraMap 𝒱 𝒟) ≫ (0 : 𝟙_ _ ⟶ A).left := by
  let := G.action
  intro w A U
  obtain ⟨π,hπ⟩ := IsDedekindDomain.exists_eq_span_pair
    (show (p : 𝓞 (P.E s)) ∈ w.asIdeal from natCast_mem_placeOfEmb _) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  refine ⟨π,hπ,fun u hp hu ↦ ?_⟩
  let x := U.expMap u
  let J := (Submodule.span (𝓞 (P.E s)) {x}).annihilator
  have kill (v : P.Φ s × Unit → ℂ) (hv : v ∈ realLattice (P.E s) Unit) : U.expMap v = 0 :=
    (U.eq_zero_iff v).mp ((G.overPlace p).choose_spec.1.symm ▸ hv)
  have sub : w.asIdeal ≤ J := by
    rw [hπ]
    apply Ideal.span_le.mpr
    rintro a (rfl | mem)
    · exact (Submodule.mem_annihilator_span_singleton x _).mpr (by
        rw [Nat.cast_smul_eq_nsmul,← map_nsmul]
        exact kill _ hp)
    · rw [Set.mem_singleton_iff.mp mem]
      exact (Submodule.mem_annihilator_span_singleton x _).mpr
        (((G.overPlace p).choose_spec.2.2.1 π u).symm.trans (kill _ hu))
  exact G.primeKernelSection_reduces_to_zero p τ x fun a ha ↦ (Submodule.mem_annihilator_span_singleton x _).mp (sub ha)

end ERH.VacuumDescent.CubicalFibreModel
