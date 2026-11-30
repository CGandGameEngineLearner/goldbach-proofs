import New.Derivatives.Vacuum.BottomCMModelConstruction
import New.Derivatives.Vacuum.YuanZhangMarkedBridge
import Lib.CM.Colmez.EigenChart
import Lib.CM.Colmez.FaltingsHeightReindex
import Lib.Shimura.AbelianScheme.CMSpreadLieChart
import Lib.Shimura.AbelianScheme.DenseLinearComparison

/-!
# An eigen-chart on every integral model of the host variety

Let `A` be an abelian scheme over `𝓞 T` (`T ⊆ ℂ` a number field containing the images of the
embeddings of `P.F` in the vacuum type) with multiplication by `𝓞 P.F`, whose complex fibre is
the host variety `ERH.BottomCMModel.bottomCMVariety P` (a linear base change).

`ERH.BottomCMModel.exists_eigenChart_of_bottomVariety_model`: there is a chart at the origin of
the generic fibre of `A`, indexed by the vacuum type, in which `a ∈ 𝓞 P.F` acts by the diagonal
matrix of the `hostEmb σ a`, where `hostEmb σ : P.F →+* T` is `σ` with values in `T`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField CommRingCat New New.Arakelov
open scoped Classical

namespace ERH.BottomCMModel

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] (P : Parameters k)
  {T : IntermediateField ℚ ℂ}

/-- An embedding of the vacuum type of the host field, with values in a field `T ⊆ ℂ`
containing its image. -/
def hostEmb (hT : ∀ (σ : P.vacuumBottomCMType.1) (x : P.F), σ.1 x ∈ T)
    (σ : P.vacuumBottomCMType.1) : P.F →+* T :=
  (σ.1 : P.F →+* ℂ).codRestrict T (hT σ)

variable [NumberField T]

/-- **An eigen-chart on every integral model of the host variety.** -/
theorem exists_eigenChart_of_bottomVariety_model
    (hT : ∀ (σ : P.vacuumBottomCMType.1) (x : P.F), σ.1 x ∈ T)
    {A : Over (Spec (of (𝓞 T)))} [IsAbelianScheme A] [ModuleObj (𝓞 P.F) A]
    {p : (Over.map (complexBase T.val.toRingHom)).obj (bottomCMVariety P) ⟶ A}
    (hp : IsGroupBaseChange (R := 𝓞 P.F) _ p) :
    ∃ (V : A.left.Opens) (z : P.vacuumBottomCMType.1 → Γ(A.left, V)),
      IsLieChart A (genericBase T) V z
        (fun a : 𝓞 P.F ↦ Matrix.diagonal fun σ : P.vacuumBottomCMType.1 ↦ hostEmb P hT σ a) := by
  obtain ⟨-, -, hdim, hsmul, -⟩ := bottomCMVariety_spec P
  have hi : Function.Injective (T.val.toRingHom.comp (algebraMap (𝓞 T) T)) :=
    fun _ _ h ↦ Subtype.ext (T.val.injective h)
  have : IsSchemeTheoreticallyDominant (complexBase T.val.toRingHom) :=
    ModelDescent.isSchemeTheoreticallyDominant_specMap _ hi
  have dim := ModelDescent.relativeDimension_of_complex_fibre A hp.isPullback hdim
  obtain ⟨V, z, m, hz⟩ := exists_isLieChart (O := 𝓞 P.F) dim (genericBase T)
  let j := Fintype.equivFinOfCardEq (show Fintype.card P.vacuumBottomCMType.1 =
    Module.finrank ℚ k by rw [Fintype.card_coe, P.card_bottomCMType_val])
  have chart := (hz (t := genericBase T) (φ := 𝟙 (of T)) (by simp)).reindex j
  let u := bottomCMUniformisation P
  let e := (fibrePointEquiv hp).toAddMonoidHom.comp u.expMap
  have imm : IsHolomorphicImmersionAt (fun v ↦ (e v).left) 0 := by
    have h (v) : (e v).left = atGeneric u.expMap v ≫ p.left := fibrePointEquiv_left ..
    simp only [h]
    exact u.isHolomorphicImmersionAt_of_isPullback hp.isPullback 0
  let χ : 𝓞 P.F → P.vacuumBottomCMType.1 → T := fun a σ ↦ hostEmb P hT σ a
  have act (a : 𝓞 P.F) (v : P.vacuumBottomCMType.1 → ℂ) :
      e ((Matrix.diagonal fun σ ↦ T.val.toRingHom (χ a σ)).mulVec v) = a • e v := by
    have h : (Matrix.diagonal fun σ : P.vacuumBottomCMType.1 ↦ T.val.toRingHom (χ a σ)).mulVec v =
        fun σ ↦ σ.1 (a : P.F) * v σ := funext (Matrix.mulVec_diagonal _ _)
    change fibrePointEquiv hp (u.expMap _) = a • fibrePointEquiv hp (u.expMap v)
    rw [← New.Arakelov.fibrePointEquiv_smul hp, ← hsmul]
    exact congrArg (fun w ↦ fibrePointEquiv hp (u.expMap w)) h
  have sep : ∀ σ σ' : P.vacuumBottomCMType.1, σ ≠ σ' → ∃ a : 𝓞 P.F, χ a σ ≠ χ a σ' := by
    intro σ σ' hne
    by_contra! heq
    apply hne
    apply Subtype.ext
    apply AlgHom.toRingHom_injective
    exact IsFractionRing.ringHom_ext (A := 𝓞 P.F) fun a ↦
      congrArg (fun x : T ↦ (x : ℂ)) (heq a)
  obtain ⟨U, le, w, _, _, hc, _⟩ := exists_eigenChart chart T.val.toRingHom e imm χ act sep
  exact ⟨U, _, hc⟩

end ERH.BottomCMModel
