import New.Derivatives.Field.HalfIdeal
import New.Derivatives.Vacuum.IntrinsicWeilObstructions

/-! # The stable product of the physical half-ideal over the bottom CM field -/

noncomputable section

open New NumberField
open scoped Classical nonZeroDivisors

namespace New.Parameters

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- The bottom type cut out by the same square root as the tower vacuum. -/
def vacuumBottomCMType (P : Parameters k) : P.BottomCMType := by
  refine ⟨Finset.univ.filter (fun σ ↦ 0 < (σ P.rF).im), fun σ ↦ ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change 0 < (σ P.rF).im ↔ ¬0 < (star (σ P.rF)).im
  rw [Complex.star_def, Complex.conj_im, not_lt]
  rw [neg_nonpos]
  exact ⟨le_of_lt, fun hx ↦ lt_of_le_of_ne hx (P.conj_map_rF_eq_neg σ.toRingHom).2.symm⟩

/-- The actual stage CM type is the full inverse image of the specified bottom
type under restriction of embeddings. -/
theorem mem_vacuumBottomCMType_iff (P : Parameters k) (s : ℕ) (τ : P.E s →ₐ[ℚ] ℂ) :
    τ.comp (IsScalarTower.toAlgHom ℚ P.F (P.E s)) ∈ P.vacuumBottomCMType.1 ↔
      ∃ v : P.Φ s, τ.toRingHom = Φ v := by
  simp only [vacuumBottomCMType, Finset.mem_filter, Finset.mem_univ, true_and]
  change 0 < (τ (P.rE s)).im ↔ _
  constructor
  · exact fun h ↦ ⟨_, P.embOfPlace_eq_of_mk_eq s rfl h⟩
  · rintro ⟨v, hv⟩
    change 0 < (τ.toRingHom (P.rE s)).im
    rw [hv]
    exact P.phi_rE_im_pos s v

end New.Parameters

namespace ERH.VacuumDescent

/-- The class number annihilates the ideal class of each nonzero fractional ideal. -/
theorem exists_spanSingleton_pow_classNumber {F : Type} [Field F] [NumberField F]
    (I : FractionalIdeal (𝓞 F)⁰ F) (hI : I ≠ 0) :
    ∃ a : F, a ≠ 0 ∧ I ^ classNumber F = FractionalIdeal.spanSingleton (𝓞 F)⁰ a := by
  let u := Units.mk0 I hI
  have hu : ClassGroup.mk F (u ^ classNumber F) = 1 := by
    rw [map_pow]
    exact pow_card_eq_one
  have hpr := ClassGroup.mk_eq_one_iff.mp hu
  obtain ⟨a, ha⟩ := hpr.principal
  have hpow : I ^ classNumber F = FractionalIdeal.spanSingleton (𝓞 F)⁰ a := by
    apply FractionalIdeal.coeToSubmodule_injective
    exact ha
  refine ⟨a, ?_, hpow⟩
  rintro rfl
  exact pow_ne_zero _ hI (hpow.trans (map_zero _))

/-- Restricting a nonzero fractional ideal of the extension to the bottom order
gives a full lattice over the bottom field. -/
private theorem span_restrict_fractionalIdeal {F E : Type} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsScalarTower ℚ F E]
    (I : FractionalIdeal (𝓞 E)⁰ E) (hI : I ≠ 0) :
    Submodule.span F (((I : Submodule (𝓞 E) E).restrictScalars (𝓞 F)) : Set E) = ⊤ := by
  let L := (I : Submodule (𝓞 E) E).restrictScalars (𝓞 F)
  let A := (Submodule.span F (L : Set E)).restrictScalars ℚ
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (FractionalIdeal.coeToSubmodule_eq_bot.not.mpr hI)
  apply top_unique
  intro x _
  change x ∈ A
  have hb (i) : integralBasis E i * u ∈ A := by
    apply Submodule.subset_span (R := F)
    change integralBasis E i * u ∈ (I : Submodule (𝓞 E) E)
    rw [integralBasis_apply]
    exact Submodule.smul_mem _ _ hu
  have hsum := A.sum_mem fun i (_ : i ∈ Finset.univ) ↦
    A.smul_mem ((integralBasis E).repr (x / u) i) (hb i)
  simpa only [← smul_mul_assoc, ← Finset.sum_mul, Module.Basis.sum_repr, div_mul_cancel₀ _ hu0] using hsum

/-- Restriction to the bottom order of the inverse fractional ideal furnishing the
actual rank-one theta periods. -/
abbrev halfIdealModule {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) : Submodule (𝓞 P.F) (P.E s) :=
  let I := (P.halfIdealDenom s : FractionalIdeal (𝓞 (P.E s))⁰ (P.E s))⁻¹
  (I : Submodule (𝓞 (P.E s)) (P.E s)).restrictScalars (𝓞 P.F)

/-- The class number of the bottom field is a common exponent for every stage.
The left module is the actual inverse half-ideal in the theta periods. The
right module is a product of bottom periods in any chosen nonzero bottom ideal. -/
theorem halfIdeal_stableProduct {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) (J : FractionalIdeal (𝓞 P.F)⁰ P.F) (hJ : J ≠ 0) :
    Nonempty ((Fin (classNumber P.F) → halfIdealModule P s) ≃ₗ[𝓞 P.F]
      (Fin (classNumber P.F) → Fin (Module.finrank P.F (P.E s)) → ↥(J : Submodule (𝓞 P.F) P.F))) := by
  let I := (P.halfIdealDenom s : FractionalIdeal (𝓞 (P.E s))⁰ (P.E s))⁻¹
  let L := halfIdealModule P s
  have hI : I ≠ 0 := inv_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr P.halfIdealDenom_ne_bot)
  have hfg : L.FG := (I.fg_of_isNoetherianRing le_rfl).restrictScalars
  obtain ⟨B, hB, ⟨e⟩⟩ := exists_linearEquiv_pi_fractionalIdeal_of_fg L hfg
    (span_restrict_fractionalIdeal I hI)
  obtain ⟨f⟩ := (ERH.IntrinsicWeil.steinitz_pow_linearEquiv_free (classNumber_pos P.F) B hB
    (fun i ↦ exists_spanSingleton_pow_classNumber (B i) (hB i)) J hJ
    (exists_spanSingleton_pow_classNumber J hJ)).2
  exact ⟨(LinearEquiv.piCongrRight (fun _ ↦ e)).trans f⟩

/-- The stable Faltings height on the Serre tensors for one fixed bottom CM type.
Only its usual invariance under isomorphism and additivity on finite powers
are used. Values outside the finite torsion-free modules are immaterial. -/
structure SerreTensorHeight (F : Type) [Field F] [NumberField F] where
  height : ModuleCat.{0} (𝓞 F) → ℝ
  equiv : ∀ (U V : ModuleCat.{0} (𝓞 F)) [Module.Finite (𝓞 F) U] [Module.IsTorsionFree (𝓞 F) U]
    [Module.Finite (𝓞 F) V] [Module.IsTorsionFree (𝓞 F) V], (U ≃ₗ[𝓞 F] V) → height U = height V
  power : ∀ (U : ModuleCat.{0} (𝓞 F)) [Module.Finite (𝓞 F) U] [Module.IsTorsionFree (𝓞 F) U]
    (n : ℕ), height (ModuleCat.of (𝓞 F) (Fin n → U)) = (n : ℝ) * height U

/-- The stable-product premise of the cubical vacuum caller for the induced
CM type. The stable height of a Serre tensor is invariant under isomorphism
of its coefficient lattice and additive on products. These two geometric
laws are imposed only on finitely generated torsion-free lattices. -/
theorem halfIdeal_stableHeightProduct {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s : ℕ) (J : FractionalIdeal (𝓞 P.F)⁰ P.F) (hJ : J ≠ 0)
    (H : SerreTensorHeight P.F) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) * H.height (ModuleCat.of (𝓞 P.F) (halfIdealModule P s)) =
      ∑ _ : Fin (Module.finrank P.F (P.E s)), (m : ℝ) * H.height (ModuleCat.of (𝓞 P.F) ↥(J : Submodule (𝓞 P.F) P.F)) := by
  let R := 𝓞 P.F
  let A := ModuleCat.of R (halfIdealModule P s)
  let B := ModuleCat.of R ↥(J : Submodule R P.F)
  let d := Module.finrank P.F (P.E s)
  let m := classNumber P.F
  have hfg : (halfIdealModule P s).FG :=
    (FractionalIdeal.fg_of_isNoetherianRing le_rfl _).restrictScalars
  let : Module.Finite R A := Module.Finite.of_fg hfg
  let : Module.Finite R B := Module.Finite.of_fg (J.fg_of_isNoetherianRing le_rfl)
  obtain ⟨e⟩ := halfIdeal_stableProduct P s J hJ
  have he := H.equiv (ModuleCat.of R (Fin m → A)) (ModuleCat.of R (Fin m → Fin d → B)) e
  rw [H.power A m, H.power (ModuleCat.of R (Fin d → B)) m, H.power B d] at he
  refine ⟨m, classNumber_pos P.F, ?_⟩
  simpa [A, B, R, d, Finset.sum_const, nsmul_eq_mul, mul_left_comm] using he

end ERH.VacuumDescent
