import New.Derivatives.Vacuum.MarkedWeilDisplacements
import New.Derivatives.Vacuum.MarkedSplitPrimeInterpolation

/-! # The signed mixed CRT displacements as integral character-scheme points -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField New New.Space New.Variety
open New.GeneralLevelSurj New.LevelPrimeJetImage
open scoped MonoidalCategory Classical

namespace ERH.VacuumDescent.CubicalFibreModel

/-- For the actual split level CRT, the Weil displacement of every mixed row
is interpolated on the diagonalizable base. Conjugation changes the pure
dual-wild annihilator into the product of marked tangent primes. The whole
row is killed by the adjoint level scalar. The optional CM multiplier is
applied to every residue label, so unit calibration uses the same result. -/
theorem MarkedPrincipalCMStage.signedWeilWildRows
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k} {s : ℕ}
    {F : IntermediateField ℚ ℂ} [NumberField F] (G : MarkedPrincipalCMStage P s F)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] {β : 𝓞 P.F} {p₀ p₁ : ℕ}
    (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁) (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    (𝔪 : Modulus (P.E s))
    (h𝔪 : 𝔪.ideal = Ideal.span {algebraMap (𝓞 P.F) (𝓞 (P.E s)) β})
    [Fintype (𝓞 (P.E s) ⧸ levelWildIdeal P s (p := p) β)]
    [Fintype (𝓞 (P.E s) ⧸ levelTameIdeal P s β (if p = p₀ then p₁ else p₀))]
    [Fintype (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β)]
    (ξ : 𝓞 (P.E s)) :
    let O := 𝓞 (P.E s)
    let δ := algebraMap (𝓞 P.F) O β
    let M := G.principal.model G.parallelogram
    let σ := F.val.toRingHom
    let R := embValRing (p := p)
    let A := placeModel σ M p
    let H := Multiplicative (O ⧸ levelDualWildIdeal P s (p := p) β)
    let C := MonoidAlgebra R (H →* ℂˣ)
    let u := specMap (algebraMap R C)
    let Z := (Over.pullback u).obj A
    let j := pullback.fst A.hom u
    let e := levelResidueCRT P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪
    letI : ModuleObj O M.group := G.action
    letI : ModuleObj O A := instModuleObjObjOverSchemePullback (A := M.group) (integralBase σ p)
    letI : ModuleObj O Z := instModuleObjObjOverSchemePullback (A := A) u
    ∃ mark : 𝔪.ResidueRing ≃+ Submodule.torsionBySet O (𝟙_ (Over (Spec (.of R))) ⟶ A) (starIdeal 𝔪.ideal),
      (∀ r, let γ : Unit → P.E s := fun _ ↦
          -(tameRepresentative (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪 (fun _ ↦ r) ((),()))
        ValuativeArc.genericPt (O := R) ≫ (mark r).val.left ≫ pullback.fst M.group.hom (integralBase σ p) =
          (markedExpMap (M := M) G.uniformisation (realImage γ)).left) ∧
      ∀ x : Multiplicative (O ⧸ levelWildIdeal P s (p := p) β) × Multiplicative
        (O ⧸ levelTameIdeal P s β (if p = p₀ then p₁ else p₀)),
      ∃ row : 𝟙_ (Over (Spec (.of C))) ⟶ Z, star δ • row = 0 ∧
        ∀ h : H, specMap (MonoidAlgebra.lift R R _ (integralEvaluation h)).toRingHom ≫ row.left ≫ j =
          (mark (Ideal.Quotient.mk 𝔪.ideal ξ * e.symm
            ((Multiplicative.toAdd x.1,Multiplicative.toAdd x.2),Multiplicative.toAdd h))).val.left := by
  intro O δ M σ R A H C u Z j e
  let : ModuleObj O M.group := G.action
  let : ModuleObj O A := instModuleObjObjOverSchemePullback (A := M.group) (integralBase σ p)
  let : ModuleObj O Z := instModuleObjObjOverSchemePullback (A := A) u
  obtain ⟨mark,act,signed⟩ := G.integralWeilDisplacements 𝔪 p
  refine ⟨mark,fun r ↦ (signed r (mark r)).mp rfl,?_⟩
  let K := levelDualWildIdeal P s (p := p) β
  let S := (ERH.levelDefect P s (p := p) β)ᶜ
  let W (i : InfinitePlace (P.E s)) := (placeOfEmb (ιₚ.comp (Φ i))).asIdeal
  let J := ∏ i ∈ S, W i
  have hsplit : SplitsCompletely (P.E s) p := hp_lvl.elim (· ▸ hspl₀) (· ▸ hspl₁)
  have cop {i j : InfinitePlace (P.E s)} (ne : i ≠ j) :
      placeOfEmb (ιₚ.comp (Φ i)) ≠ placeOfEmb (ιₚ.comp (Φ j)) :=
    (splitsCompletely_finPlacesAbove_props hsplit).1.ne ne
  have starMem (a : O) : star a ∈ K ↔ a ∈ J := by
    change star a ∈ (∏ i ∈ S, (star (placeOfEmb (ιₚ.comp (Φ i)))).asIdeal) ↔ _
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime (fun i _ j _ n ↦
      (star (placeOfEmb (ιₚ.comp (Φ i)))).isCoprime_of_ne _ (star_injective.ne (cop n))),
      show J = ∏ i ∈ S, W i from rfl,
      Ideal.prod_eq_iInf_of_pairwise_isCoprime (fun i _ j _ n ↦ (placeOfEmb (ιₚ.comp (Φ i))).isCoprime_of_ne _ (cop n))]
    simp only [Submodule.mem_iInf]
    change (∀ i ∈ S, star a ∈ (star (placeOfEmb (ιₚ.comp (Φ i)))).asIdeal) ↔ _
    constructor
    · intro h i hi
      exact star_star a ▸ (mem_star_place.mp (h i hi))
    · intro h i hi
      exact mem_star_place.mpr (show star (star a) ∈ _ by rw [star_star]; exact h i hi)
  let d := Ideal.Quotient.mk 𝔪.ideal
  have mark0 : (mark 0).val = 0 := congrArg Subtype.val mark.map_zero
  let target : 𝔪.ResidueRing →+ (𝟙_ (Over (Spec (.of R))) ⟶ A) :=
    { toFun r := (mark (d ξ * r)).val
      map_zero' := by rw [mul_zero,mark0]
      map_add' := fun a b ↦ by rw [mul_add]; exact congrArg Subtype.val (mark.map_add _ _) }
  have dmem : δ ∈ 𝔪.ideal := h𝔪 ▸ Ideal.subset_span (Set.mem_singleton _)
  have allkill r : star δ • target r = 0 := by
    exact (Submodule.mem_torsionBySet_iff _ _).mp (mark (d ξ * r)).property
      ⟨_,mem_starIdeal_iff.mpr (show star (star δ) ∈ 𝔪.ideal by rwa [star_star])⟩
  let pure : O ⧸ K →+ 𝔪.ResidueRing :=
    { toFun h := e.symm ((0,0),h)
      map_zero' := e.symm.map_zero
      map_add' := fun a b ↦ by simpa using e.symm.map_add ((0,0),a) ((0,0),b) }
  let base : specOver R R ⟶ 𝟙_ (Over (Spec (.of R))) := CartesianMonoidalCategory.toUnit _
  have baseId : base.left = 𝟙 _ := by simp [base,specOver]
  let Y : O ⧸ K →+ (specOver R R ⟶ A) :=
    { toFun h := base ≫ target (pure h)
      map_zero' := by rw [pure.map_zero,target.map_zero,AddMonObj.comp_zero]
      map_add' := fun a b ↦ by rw [pure.map_add,target.map_add,AddMonObj.comp_add] }
  have killed h : Y h ∈ Submodule.torsionBySet O _ J := by
    apply (Submodule.mem_torsionBySet_iff _ _).mpr
    intro a
    change (a : O) • (base ≫ (mark (d ξ * pure h)).val) = 0
    rw [← ModuleObj.comp_smul]
    suffices (a : O) • (mark (d ξ * pure h)).val = 0 by rw [this,AddMonObj.comp_zero]
    have vanish : d (star a.val) * pure h = 0 := by
      apply e.injective
      rw [map_mul,show e (pure h) = ((0,0),h) from e.apply_symm_apply _,map_zero]
      have zero := Ideal.Quotient.eq_zero_iff_mem.mpr ((starMem a.val).mpr a.property)
      change ((_,_), Ideal.Quotient.mk K (star a.val)) * ((0,0),h) = 0
      refine Prod.ext (Prod.ext (mul_zero _) (mul_zero _)) (zero ▸ zero_mul h)
    have eq := act (star a.val) (d ξ * pure h)
    rw [star_star,show Ideal.Quotient.mk 𝔪.ideal (star a.val) * (d ξ * pure h) =
        d ξ * (d (star a.val) * pure h) by change d _ * (_ * _) = _; ring,vanish,mul_zero] at eq
    exact (congrArg Subtype.val eq.symm).trans mark0
  have βmem : star δ ∈ J := by
    apply (starMem _).mp
    rw [star_star]
    obtain ⟨fac,-⟩ := mixedRow_level_factorization P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop
    have sub : Ideal.span {δ} ≤ K := by
      rw [← fac]
      exact Ideal.mul_le_left.trans Ideal.mul_le_right
    exact sub (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨T⟩ := nonempty_crtWeilLevelBundle (p := p) 𝔪 e
  obtain ⟨q,hq,read⟩ := G.splitPrimes_characterInterpolation hsplit S T Y killed
  have qkill : star δ • q = 0 := (Submodule.mem_torsionBySet_iff _ _).mp hq ⟨_,βmem⟩
  let bc := isGroupBaseChange_counit (O := O) (A := A) u
  let baseC : (Over.map u).obj (𝟙_ (Over (Spec (.of C)))) ⟶ specOver R C :=
    Over.homMk (𝟙 _) (by simp [specOver,u])
  let t := bc.pointEquiv.symm (baseC ≫ q)
  have tkill : star δ • t = 0 := by
    apply bc.pointEquiv.injective
    rw [map_smul, map_zero,show bc.pointEquiv t = _ from bc.pointEquiv.apply_symm_apply _,← ModuleObj.comp_smul,qkill,AddMonObj.comp_zero]
  have tj : t.left ≫ j = q.left := by
    have eq := congrArg (fun f : (Over.map u).obj (𝟙_ (Over (Spec (.of C)))) ⟶ A ↦ f.left)
      (bc.pointEquiv.apply_symm_apply (baseC ≫ q))
    change t.left ≫ j = 𝟙 _ ≫ q.left at eq
    simpa only [Category.id_comp] using eq
  apply rows_of_wildTarget e (star δ) A target allkill t tkill
  intro h
  rw [tj]
  have eq := congrArg (fun f : specOver R R ⟶ A ↦ f.left) (read h)
  change specMap (MonoidAlgebra.lift R R _ (integralEvaluation h)).toRingHom ≫ q.left =
    base.left ≫ (target (e.symm ((0,0),Multiplicative.toAdd h))).left at eq
  rwa [baseId,Category.id_comp] at eq

end ERH.VacuumDescent.CubicalFibreModel
