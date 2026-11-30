import New.Derivatives.Vacuum.MarkedFormalDivisionTower

/-! # Formal division through every geometric reading of an occupied prime kernel -/

noncomputable section
open CategoryTheory AlgebraicGeometry NumberField New New.Space New.Raynaud
open CartesianMonoidalCategory CartierTorsionTower MvPowerSeries
open scoped Classical

namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k} {s p : ℕ}
    [Fact p.Prime] [PadicPlace p]

local notation "𝒱" => (embValRing (p := p))
local notation "𝒟" => (valRingCp p)

attribute [local instance] geometricChartAlgebra Ideal.Quotient.field

variable {A : Over (Spec (CommRingCat.of (embValRing (p := p))))} [IsAbelianScheme A] [ModuleObj (𝓞 (P.E s)) A]
    {B : CommAlgCat (embValRing (p := p))} {j : specOver (embValRing (p := p)) B ⟶ A}
    {w : FinPlace (P.E s)} [AddObj (specOver (embValRing (p := p)) B)]
    [ModuleObj (𝓞 (P.E s) ⧸ w.asIdeal) (specOver (embValRing (p := p)) B)]
    {ρ : 𝓞 (P.E s) ⧸ w.asIdeal →+* IsLocalRing.ResidueField (embValRing (p := p))}

/-- The geometric kernel points form one line over the residue field of the
CM order. An order scalar thus carries any given nonzero reading to any
prescribed reading, via its endomorphism of this very kernel algebra. -/
theorem IsRaynaudPrimeKernel.exists_scalar_reading (ker : IsRaynaudPrimeKernel A w p ρ B j)
    {f : B →ₐ[𝒱] ℂ} (nz : specOver.map f ≠ 0) (g : B →ₐ[𝒱] ℂ) :
    ∃ (a : 𝓞 (P.E s)) (u : B →ₐ[𝒱] B), f.comp u = g ∧ specOver.map u ≫ j = a • j := by
  let R := 𝒱
  let F := 𝓞 (P.E s) ⧸ w.asIdeal
  let H := specOver R ℂ ⟶ specOver R B
  let := ker.1
  let := ker.2.1
  let := Fintype.ofFinite (B →ₐ[R] ℂ)
  let e : (B →ₐ[R] ℂ) ≃ H := Equiv.ofBijective _ specOver.map_bijective
  let := Fintype.ofEquiv _ e
  have hc := finrank_eq_card_geometric_points (K := ℂ) R (inferInstance : Mono (𝟙 (specOver R B)))
    (fun x y z ↦ ⟨x-y+z,by simp⟩)
  let orbit (a : F) : H := a • specOver.map f
  have size : Fintype.card F = Fintype.card H := ker.2.2.2.2.2.1.symm.trans
    (hc.trans (Nat.card_eq_fintype_card.trans (Fintype.card_congr e)))
  obtain ⟨b,hb⟩ := ((Fintype.bijective_iff_injective_and_card orbit).mpr
    ⟨smul_left_injective F nz,size⟩).surjective (specOver.map g)
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨u,hu⟩ := specOver.map_bijective.surjective (Ideal.Quotient.mk w.asIdeal a • 𝟙 (specOver R B))
  refine ⟨a,u,specOver.map_bijective.injective ?_,?_⟩
  · rw [← specOver.map_comp,hu,ModuleObj.comp_smul,Category.comp_id]
    exact hb
  · rw [hu,ker.2.2.2.2.2.2.1,Category.id_comp]

variable {ι : Type} [Fintype ι] {U : A.left.Opens} {z : ι → Γ(A.left,U)}
    {Y : specOver (embValRing (p := p)) (MvPowerSeries ι (embValRing (p := p))) ⟶ A}
    {Ψ : AddChar (specOver (embValRing (p := p)) ℂ ⟶ A) ℂ}
    {T : CartierTorsionTower (S := 𝓞 (P.E s)) (embValRing (p := p)) A p Ψ} {t : T.ring 1 →ₐ[(embValRing (p := p))] B}

/-- A division tower with level one equal to the specified evaluation of
every function of the geometric kernel. -/
def HasFormalDivisionAtReading (j : specOver 𝒱 B ⟶ A) (f : B →ₐ[𝒱] ℂ)
    (hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y) : Prop :=
  let c := chartCoefficientMap (O := 𝒱) (D := 𝒟) (ι := ι)
  let Sp := fun i ↦ ((formalOrderPullback hY 𝒟 (p : 𝓞 (P.E s))) (MvPowerSeries.X i)).map (valRingCp p).subtype
  ∃ (g : B →ₐ[𝒱] 𝒟) (e : MvPowerSeries ι 𝒟 →ₐ[𝒟] 𝒟) (v : ℕ → ι → ℂ_[p]),
    (∀ a, (g a : ℂ_[p]) = ιₚ (f a)) ∧ specOver.map ((e.restrictScalars 𝒱).comp c) ≫ Y = specOver.map g ≫ j ∧
    (∀ m i, ‖v m i‖ < 1) ∧ v 0 = 0 ∧ v 1 = (fun i ↦ (e (MvPowerSeries.X i) : ℂ_[p])) ∧
      ∀ m i, Tate.Evaluation.eval (v (m+1)) (Sp i) = v m i

/-- Extend the division construction to an arbitrary prescribed geometric
reading of this kernel in the same chart as the detecting point. -/
theorem HasEvaluatedDivisionTower.atReading {f : B →ₐ[𝒱] ℂ}
    {hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y}
    (tower : HasEvaluatedDivisionTower T t j f hY) (ker : IsRaynaudPrimeKernel A w p ρ B j)
    (nz : specOver.map f ≠ 0) (above : (p : 𝓞 (P.E s)) ∈ w.asIdeal) {d : ℕ}
    (dim : SmoothOfRelativeDimension d A.hom) (et : IsEtaleChart A.hom U z) (f' : B →ₐ[𝒱] ℂ) :
    HasFormalDivisionAtReading j f' hY := by
  obtain ⟨a,u,atReading,act⟩ := ker.exists_scalar_reading nz f'
  obtain ⟨g,e,_,_,compare,point,_⟩ := tower
  let c := chartCoefficientMap (O := 𝒱) (D := 𝒟) (ι := ι)
  let e' := e.comp (formalOrderPullback hY 𝒟 a)
  let q := (e.restrictScalars 𝒱).comp c
  let q' := (e'.restrictScalars 𝒱).comp c
  have comp : q' = q.comp (substAlgHom (R := 𝒱) (hY.2.2.2 a).choose) := by
    ext1 F
    exact congrArg e (formalOrderPullback_map hY 𝒟 a F)
  have diagram : specOver.map q' ≫ Y = specOver.map (g.comp u) ≫ j := by
    rw [comp,← specOver.map_comp,Category.assoc,(hY.2.2.2 a).choose_spec,ModuleObj.comp_smul,
      ← specOver.map_comp u g,Category.assoc,act,ModuleObj.comp_smul]
    exact congrArg (a • ·) point
  have ann := (Submodule.mem_torsionBySet_iff _ _).mp ((ker.2.2.2.2.1 (specOver.map (g.comp u) ≫ j)).mp ⟨_,rfl⟩)
    ⟨(p : 𝓞 (P.E s)),above⟩
  obtain ⟨v,small,zero,one,law⟩ := exists_formalDivisionTower T hY dim et e' (by
    change p • (specOver.map q' ≫ Y) = 0
    rw [diagram,← Nat.cast_smul_eq_nsmul (𝓞 (P.E s))]
    exact ann)
  exact ⟨g.comp u,e',v,fun b ↦ by rw [← atReading]; exact compare (u b),diagram,small,zero,one,law⟩

end ERH.VacuumDescent.CubicalFibreModel
