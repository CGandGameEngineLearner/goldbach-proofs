import New.Derivatives.Vacuum.WildCRTSpecialization
import New.Derivatives.Vacuum.MarkedIntegralCRTWeights

/-! # The canonical adjoint-kernel lift on the marked wild character scheme -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField New.Variety
open scoped MonoidalCategory

namespace New.GeneralLevelSurj

/-- The group algebra of a finite abelian group of exponent dividing p over a
local ring of residue characteristic p is local. Every maximal ideal is the
inverse image of the maximal ideal of the base under augmentation. -/
theorem wildGroupAlgebra_local {R H : Type} [CommRing R] [IsLocalRing R] [CommGroup H]
    [Finite H] {p : ℕ} [hp : Fact p.Prime] [CharP (IsLocalRing.ResidueField R) p]
    (kill : ∀ h : H, h ^ p = 1) : IsLocalRing (MonoidAlgebra R H) := by
  classical
  let S := MonoidAlgebra R H
  let : Module.Finite R S := Module.Finite.of_basis (MonoidAlgebra.basis H R)
  let aug : S →+* R := (MonoidAlgebra.lift R R H 1).toRingHom
  let m := IsLocalRing.maximalIdeal R
  have onto : Function.Surjective aug := fun r ↦ ⟨algebraMap R S r, (MonoidAlgebra.lift R R H 1).commutes r⟩
  refine IsLocalRing.of_unique_max_ideal ⟨m.comap aug, Ideal.comap_isMaximal_of_surjective _ onto, ?_⟩
  intro M hM
  let : M.IsMaximal := hM
  let : Field (S ⧸ M) := Ideal.Quotient.field M
  have under : M.under R = m := IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal M)
  have hpR : (p : R) ∈ m := (IsLocalRing.residue_eq_zero_iff _).mp (by simp [CharP.cast_eq_zero])
  have hpQ : (p : S ⧸ M) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk M), Ideal.Quotient.eq_zero_iff_mem]
    change (p : S) ∈ M
    rw [← map_natCast (algebraMap R S)]
    change (p : R) ∈ M.under R
    rw [under]
    exact hpR
  let : CharP (S ⧸ M) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hpQ
  let : ExpChar (S ⧸ M) p := ExpChar.prime hp.out
  let q := Ideal.Quotient.mk M
  have factor : q = (q.comp (algebraMap R S)).comp aug := by
    apply MonoidAlgebra.ringHom_ext
    · intro r
      simp [aug]
      rfl
    · intro h
      have trivial : q (MonoidAlgebra.single h (1:R)) = 1 := by
        apply frobenius_inj (S ⧸ M) p
        change q _ ^ p = (1 : S ⧸ M) ^ p
        rw [← map_pow, MonoidAlgebra.single_pow, kill, one_pow]
        rw [one_pow]
        exact q.map_one
      simp [aug,trivial]
  ext f
  change f ∈ M ↔ aug f ∈ m
  rw [← under]
  change f ∈ M ↔ algebraMap R S (aug f) ∈ M
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem]
  exact (RingHom.congr_fun factor f).congr_left

/-- Bézout inversion of β on the adjoint kernel, functorially on points of
all schemes. Its value agrees with every other adjoint-killed preimage. -/
theorem exists_adjointKernelInverse {O : Type} [CommRing O] {β δ : O}
    (cop : IsCoprime β δ) :
    ∃ a : O, ∀ {M : Type} [AddCommGroup M] [Module O M] (z : M), δ • z = 0 →
      β • (a • z) = z ∧ δ • (a • z) = 0 ∧
      ∀ y : M, β • y = z → δ • y = 0 → y = a • z := by
  obtain ⟨a,c,bez⟩ := cop
  refine ⟨a,fun {M} _ _ z hz ↦ ?_⟩
  have inv (t : M) (ht : δ • t = 0) : a • (β • t) = t := by
    calc a • (β • t) = (a * β + c * δ) • t := by simp [add_smul,mul_smul,ht]
         _ = t := by rw [bez,one_smul]
  exact ⟨(smul_comm β a z).trans (inv z hz), (smul_comm δ a z).trans (by rw [hz,smul_zero]),
    fun y hy hδ ↦ (inv y hδ).symm.trans (congrArg (a • ·) hy)⟩

end New.GeneralLevelSurj

namespace ERH.VacuumDescent.CubicalFibreModel

open New New.GeneralLevelSurj CartesianMonoidalCategory

/-- The universal dual-wild character scheme is local. A specified point of the
adjoint kernel over this scheme therefore has a canonical adjoint-killed lift
through the level isogeny and an integral theta translation on the marked norm
power. The Bézout coefficient is shared by all rows and all specializations. -/
theorem MarkedPrincipalCMStage.adjointWildUniversalLifts
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {F : IntermediateField ℚ ℂ} [NumberField F]
    (G : MarkedPrincipalCMStage P s F) {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {β : 𝓞 P.F} {p₀ p₁ : ℕ}
    (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁) (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    [Fintype (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β)] :
    let b := algebraMap (𝓞 P.F) (𝓞 (P.E s)) β
    let n := p₀ * p₁
    let H := Multiplicative (𝓞 (P.E s) ⧸ levelDualWildIdeal P s (p := p) β)
    let R := embValRing (p := p)
    let C := MonoidAlgebra R (H →* ℂˣ)
    let σ := F.val.toRingHom
    let M := G.principal.model G.parallelogram
    let A := placeModel σ M p
    let L := placeLine σ M p n
    let u := specMap (algebraMap R C)
    let Z := (Over.pullback u).obj A
    let j : Z.left ⟶ A.left := pullback.fst A.hom u
    letI : ModuleObj (𝓞 (P.E s)) M.group := G.action
    letI : ModuleObj (𝓞 (P.E s)) A := instModuleObjObjOverSchemePullback (A := M.group) (integralBase σ p)
    letI : ModuleObj (𝓞 (P.E s)) Z := instModuleObjObjOverSchemePullback (A := A) u
    ∃ a : 𝓞 (P.E s), ∀ t : 𝟙_ (Over (Spec (CommRingCat.of C))) ⟶ Z, star b • t = 0 →
      b • (a • t) = t ∧ star b • (a • t) = 0 ∧
      (∀ y : 𝟙_ (Over (Spec (CommRingCat.of C))) ⟶ Z, b • y = t → star b • y = 0 → y = a • t) ∧
      (∀ (W : Over (Spec (CommRingCat.of C))) (w : W ⟶ 𝟙_ _), w ≫ (a • t) = a • (w ≫ t)) ∧
      ∃ U : Module.End C ((L.pull j).H0 C), IsTranslationLift (L.pull j) (a • t) U := by
  intro b n H R C σ M A L u Z j
  let : ModuleObj (𝓞 (P.E s)) M.group := G.action
  let : ModuleObj (𝓞 (P.E s)) A := instModuleObjObjOverSchemePullback (A := M.group) (integralBase σ p)
  let : ModuleObj (𝓞 (P.E s)) Z := instModuleObjObjOverSchemePullback (A := A) u
  have cop : IsCoprime b (star b) := by
    have h : IsCoprime β (star β) := by
      rw [← Ideal.isCoprime_span_singleton_iff, Ideal.isCoprime_iff_sup_eq]; exact hβ_cop
    rw [show star b = _ from algebraMap_star_F_E P s β]
    exact h.map _
  have norm : b * star b = (n : 𝓞 (P.E s)) := by
    rw [show star b = _ from algebraMap_star_F_E P s β]
    simpa only [map_mul, map_natCast] using congrArg (algebraMap (𝓞 P.F) (𝓞 (P.E s))) hβ_norm
  let : CharP (IsLocalRing.ResidueField R) p := charP_placeResidue p
  have : NeZero (Monoid.exponent H) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : Finite (H →* ℂˣ) := Nat.finite_of_card_ne_zero <| by
    rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity H ℂ,Nat.card_eq_fintype_card]
    exact Fintype.card_ne_zero
  let : IsLocalRing C := wildGroupAlgebra_local (p := p) fun χ ↦ by
    apply MonoidHom.ext
    intro h
    change χ h ^ p = 1
    rw [← map_pow,levelDualWild_exponent P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop h,map_one]
  obtain ⟨a,hinv⟩ := exists_adjointKernelInverse cop
  refine ⟨a,fun t ht ↦ ?_⟩
  obtain ⟨hβ, hstar, unique⟩ := hinv t ht
  refine ⟨hβ, hstar, unique, fun W w ↦ ModuleObj.comp_smul w a t, exists_isTranslationLift_iff.mpr ?_⟩
  have killed : n • (a • t) = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (R := 𝓞 (P.E s)), ← norm, mul_smul, hstar, smul_zero]
  let π : A.left ⟶ M.group.left := pullback.fst M.group.hom (integralBase σ p)
  have par := parallelogram_baseChange u (M.line.pull π)
    (parallelogram_baseChange (integralBase σ p) M.line G.parallelogram)
  have cls : (L.pull j).picClass = n • ((M.line.pull π).pull j).picClass := by
    simp only [L, π, placeLine, ← Pic.pull_picClass, LineBundle.picClass_pow, map_nsmul]
  rw [cls, par.nsmul_pairing_eq_pairing_nsmul, ← comp_nsmul, killed]
  simp [Pic.pairing]

end ERH.VacuumDescent.CubicalFibreModel
