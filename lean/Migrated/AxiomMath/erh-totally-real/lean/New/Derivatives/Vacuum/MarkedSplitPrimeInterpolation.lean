import New.Derivatives.Vacuum.MarkedSplitCartierOrder
import New.Derivatives.Vacuum.IntegralCMStageRaynaud
import New.Derivatives.Vacuum.MarkedThetaPowersCube

/-! # Interpolation of additive markings supported on a split CM tangent prime -/

noncomputable section
namespace ERH.VacuumDescent.CubicalFibreModel
open AlgebraicGeometry CategoryTheory NumberField New New.Variety New.GeneralLevelSurj
open scoped MonoidalCategory Classical

/-- Every additive family in the order-prime kernel at a marked split tangent
embedding admits a universal point over the CRT character order, with the
specified character specializations. The integral stage supplies the
Cartier generator. The resulting point is annihilated by the same prime
ideal on the entire character scheme. -/
theorem MarkedPrincipalCMStage.splitPrime_characterInterpolation
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k} {s : ℕ}
    {F : IntermediateField ℚ ℂ} [NumberField F] (G : MarkedPrincipalCMStage P s F)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (hsplit : SplitsCompletely (P.E s) p)
    (τ : InfinitePlace (P.E s)) {𝔪 : Modulus (P.E s)}
    {R_P R_C R_B : Type} [CommRing R_P] [CommRing R_C] [CommRing R_B]
    [Fintype R_P] [Fintype R_C] [Fintype R_B] [DecidableEq R_P] [DecidableEq R_C] [DecidableEq R_B]
    {e : 𝔪.ResidueRing ≃+* (R_P × R_C) × R_B} (T : CRTWeilLevelBundle (p := p) 𝔪 e) :
    let w := placeOfEmb (ιₚ.comp (Φ τ))
    let R := embValRing (p := p)
    let H := Multiplicative R_B
    let C := MonoidAlgebra R (H →* ℂˣ)
    let A := placeModel F.val.toRingHom (G.principal.model G.parallelogram) p
    letI : ModuleObj (𝓞 (P.E s)) G.principal.group := G.action
    letI : ModuleObj (𝓞 (P.E s)) A :=
      instModuleObjObjOverSchemePullback (A := G.principal.group) (integralBase F.val.toRingHom p)
    ∀ Y : R_B →+ (specOver R R ⟶ A),
      (∀ t, Y t ∈ Submodule.torsionBySet (𝓞 (P.E s)) _ w.asIdeal) →
      ∃ q : specOver R C ⟶ A, q ∈ Submodule.torsionBySet (𝓞 (P.E s)) _ w.asIdeal ∧
        ∀ h : H, specOver.map (MonoidAlgebra.lift R R _ (integralEvaluation h)) ≫ q =
          Y (Multiplicative.toAdd h) := by
  intro w R H C A
  let : ModuleObj (𝓞 (P.E s)) G.principal.group := G.action
  let : ModuleObj (𝓞 (P.E s)) A :=
    instModuleObjObjOverSchemePullback (A := G.principal.group) (integralBase F.val.toRingHom p)
  intro Y killed
  let : ModuleObj (𝓞 (P.E s)) (G.principal.model G.parallelogram).group := G.action
  let D := G.toIntegralCMStage P s
  obtain ⟨B,j,grp,modl,ker,Ψ,y,_,gen,_,_,read,_⟩ :=
    exists_markedSplitPrime_cartierGenerator (M := G.principal.model G.parallelogram) (P := P)
      G.uniformisation D.expMap_rational_labels D.relativeDimension p hsplit τ
  let := grp
  let := modl
  have rep : New.Raynaud.RepresentsIdealKernel w.asIdeal j := ker.2.2.2.2.1
  have readings (h : H) : ∃ f : B →ₐ[R] R, specOver.map f ≫ j = Y (Multiplicative.toAdd h) := by
    obtain ⟨z,hz⟩ := (rep _).mpr (killed (Multiplicative.toAdd h))
    obtain ⟨f,rfl⟩ := specOver.map_bijective.surjective z
    exact ⟨f,hz⟩
  choose f hf using readings
  let inc := specOver.map (Algebra.ofId R ℂ)
  let Pts : R_B →+ (specOver R ℂ ⟶ A) :=
    { toFun := fun h ↦ inc ≫ Y h
      map_zero' := by rw [Y.map_zero,AddMonObj.comp_zero]
      map_add' := fun a b ↦ by rw [Y.map_add,AddMonObj.comp_add] }
  let χ : H →* ℂ := {
    toFun := fun h ↦ Ψ (Pts (Multiplicative.toAdd h))
    map_one' := by rw [toAdd_one,Pts.map_zero,Ψ.map_zero_eq_one]
    map_mul' := fun h k ↦ by rw [toAdd_mul,Pts.map_add,Ψ.map_add_eq_mul] }
  have hy (h : H) : (f h y : ℂ) = (χ.toHomUnits h : ℂ) := by
    let g := (Algebra.ofId R ℂ).comp (f h)
    change g y = Ψ (inc ≫ Y (Multiplicative.toAdd h))
    rw [read,← hf,show specOver.map g = inc ≫ specOver.map (f h) from (specOver.map_comp _ _).symm,
      Category.assoc]
  have integral (b : B) (hb : b ∈ ({y} : Set B)) (z : H) :
      (Fintype.card H : ℂ)⁻¹ * ∑ h : H, (((T.η z h)⁻¹ : ℂˣ) : ℂ) * (f h b : ℂ) ∈ R := by
    have eb : b = y := Set.mem_singleton_iff.mp hb
    subst b
    apply (T.exists_interpolant_iff (fun h ↦ f h y)).mp _ z
    refine ⟨MonoidAlgebra.of R _ χ.toHomUnits,fun h ↦ Subtype.ext ?_⟩
    change ((MonoidAlgebra.lift R R _ (integralEvaluation h) (MonoidAlgebra.of R _ χ.toHomUnits)) : ℂ) = _
    rw [MonoidAlgebra.lift_of]
    exact (hy h).symm
  obtain ⟨m,hm,_⟩ := (T.kernelCoordinates_iff {y} gen f).mpr integral
  refine ⟨specOver.map m ≫ j,(rep _).mp ⟨_,rfl⟩,fun h ↦ ?_⟩
  have eq : (MonoidAlgebra.lift R R _ (integralEvaluation h)).comp m = f h := AlgHom.ext (hm h)
  rw [specOver.map_comp_assoc,eq,hf]

/-- A single universal character-scheme point interpolates any additive
family annihilated by the product of an arbitrary set of marked split
tangent primes. CRT projectors split the family on this same model. -/
theorem MarkedPrincipalCMStage.splitPrimes_characterInterpolation
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k} {s : ℕ}
    {F : IntermediateField ℚ ℂ} [NumberField F] (G : MarkedPrincipalCMStage P s F)
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (hsplit : SplitsCompletely (P.E s) p)
    (S : Finset (InfinitePlace (P.E s))) {𝔪 : Modulus (P.E s)}
    {R_P R_C R_B : Type} [CommRing R_P] [CommRing R_C] [CommRing R_B]
    [Fintype R_P] [Fintype R_C] [Fintype R_B] [DecidableEq R_P] [DecidableEq R_C] [DecidableEq R_B]
    {e : 𝔪.ResidueRing ≃+* (R_P × R_C) × R_B} (T : CRTWeilLevelBundle (p := p) 𝔪 e) :
    let W (i : InfinitePlace (P.E s)) := (placeOfEmb (ιₚ.comp (Φ i))).asIdeal
    let J := ∏ i ∈ S, W i
    let R := embValRing (p := p)
    let H := Multiplicative R_B
    let C := MonoidAlgebra R (H →* ℂˣ)
    let A := placeModel F.val.toRingHom (G.principal.model G.parallelogram) p
    letI : ModuleObj (𝓞 (P.E s)) G.principal.group := G.action
    letI : ModuleObj (𝓞 (P.E s)) A :=
      instModuleObjObjOverSchemePullback (A := G.principal.group) (integralBase F.val.toRingHom p)
    ∀ Y : R_B →+ (specOver R R ⟶ A),
      (∀ t, Y t ∈ Submodule.torsionBySet (𝓞 (P.E s)) _ J) →
      ∃ q : specOver R C ⟶ A, q ∈ Submodule.torsionBySet (𝓞 (P.E s)) _ J ∧
        ∀ h : H, specOver.map (MonoidAlgebra.lift R R _ (integralEvaluation h)) ≫ q =
          Y (Multiplicative.toAdd h) := by
  intro W J R H C A
  let : ModuleObj (𝓞 (P.E s)) G.principal.group := G.action
  let : ModuleObj (𝓞 (P.E s)) A :=
    instModuleObjObjOverSchemePullback (A := G.principal.group) (integralBase F.val.toRingHom p)
  intro Y killed
  have cop {i j : InfinitePlace (P.E s)} (ne : i ≠ j) : IsCoprime (W i) (W j) :=
    (placeOfEmb (ιₚ.comp (Φ i))).isCoprime_of_ne _ ((splitsCompletely_finPlacesAbove_props hsplit).1.ne ne)
  have memJ (a : 𝓞 (P.E s)) : a ∈ J ↔ ∀ i : S, a ∈ W i := by
    rw [show J = ∏ i ∈ S, W i from rfl,Ideal.prod_eq_iInf_of_pairwise_isCoprime (fun i _ j _ ne ↦ cop ne)]
    simp only [Submodule.mem_iInf,Subtype.forall]
  have chooseScalar (i : S) : ∃ c : 𝓞 (P.E s), ∀ j : S,
      Ideal.Quotient.mk (W j) c = if i=j then 1 else 0 := by
    obtain ⟨c,hc⟩ := Ideal.exists_forall_sub_mem_ideal
      (fun (a b : S) (hab : a ≠ b) ↦ cop (Subtype.val_injective.ne hab))
      (fun j : S ↦ if i=j then (1 : 𝓞 (P.E s)) else 0)
    exact ⟨c,fun j ↦ by simpa [apply_ite] using Ideal.Quotient.eq.mpr (hc j)⟩
  choose c hc using chooseScalar
  have acts (i : S) (a : 𝓞 (P.E s)) (ha : a ∈ W i) : a * c i ∈ J := by
    apply (memJ _).mpr
    intro j
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_mul,hc]
    by_cases eq : i=j
    · subst j
      simp [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    · simp [eq]
  have one : (∑ i, c i) - 1 ∈ J := by
    apply (memJ _).mpr
    intro j
    simp [← Ideal.Quotient.eq_zero_iff_mem,map_sum,hc]
  let Y' (i : S) := c i • Y
  have yi (i : S) (h : R_B) : Y' i h ∈ Submodule.torsionBySet (𝓞 (P.E s)) _ (W i) := by
    apply (Submodule.mem_torsionBySet_iff _ _).mpr
    intro a
    change a.val • (c i • Y h) = 0
    rw [smul_smul]
    exact (Submodule.mem_torsionBySet_iff _ _).mp (killed h) ⟨_,acts i _ a.property⟩
  have sums (h : R_B) : (∑ i, Y' i h) = Y h := by
    have eq := (Submodule.mem_torsionBySet_iff _ _).mp (killed h) ⟨_,one⟩
    change ((∑ i,c i)-1) • Y h = 0 at eq
    simpa only [Y',AddMonoidHom.smul_apply,← Finset.sum_smul] using
      (sub_eq_zero.mp (by simpa only [sub_smul,one_smul] using eq) : (∑ i,c i) • Y h = Y h)
  choose q dead read using fun i : S ↦ G.splitPrime_characterInterpolation hsplit i T (Y' i) (yi i)
  refine ⟨∑ i, q i,(Submodule.mem_torsionBySet_iff _ _).mpr (fun a ↦ ?_),fun h ↦ ?_⟩
  · rw [Finset.smul_sum]
    exact Finset.sum_eq_zero fun i _ ↦
      (Submodule.mem_torsionBySet_iff _ _).mp (dead i) ⟨a.val,(memJ _).mp a.property i⟩
  · let v := specOver.map (MonoidAlgebra.lift R R _ (integralEvaluation h))
    let ev : (specOver R C ⟶ A) →+ (specOver R R ⟶ A) :=
      { toFun := fun q ↦ v ≫ q
        map_zero' := AddMonObj.comp_zero _
        map_add' := fun _ _ ↦ AddMonObj.comp_add .. }
    change ev (∑ i,q i) = _
    rw [map_sum]
    exact (Finset.sum_congr rfl (fun i _ ↦ read i h)).trans (sums _)

end ERH.VacuumDescent.CubicalFibreModel
