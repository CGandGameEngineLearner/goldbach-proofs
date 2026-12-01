import New.Derivatives.Vacuum.PhysicalCMVariety
import New.Derivatives.Vacuum.YuanZhangMarkedBridge
import Lib.CM.Colmez.EigenChart
import Lib.CM.Colmez.FaltingsHeightReindex
import Lib.Shimura.AbelianScheme.CMSpreadLieChart
import Lib.Shimura.AbelianScheme.DenseLinearComparison

/-!
# An eigen-chart on every integral model of the stage variety

Let `B` be an abelian scheme over `𝓞 T` (`T ⊆ ℂ` a number field containing the images of the
embeddings `Φ τ` of `P.E s`) with multiplication by `𝓞 (P.E s)`, whose complex fibre is
`P.cmVariety s` (a linear base change).

`New.Parameters.exists_eigenChart_of_cmVariety_model`: there is a chart at the origin of the
generic fibre of `B`, indexed by `P.Φ s × Unit`, in which `a ∈ 𝓞 (P.E s)` acts by the diagonal
matrix of the `stageEmb τ a`, where `stageEmb τ : P.E s →+* T` is `Φ τ` with values in `T`.

(The chart of `New.Arakelov.exists_eigenChart` for the uniformisation
`P.cmVarietyUniformisation s`; the same argument as for a marked stage,
`exists_eigenChart_marked`, on any model.)
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField CommRingCat New New.Space New.Arakelov
open scoped Classical

namespace New.Parameters

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] (P : Parameters k)
  (s : ℕ) {T : IntermediateField ℚ ℂ}

/-- The embedding `Φ τ` of the stage field, with values in a field `T ⊆ ℂ` containing its
image. -/
def stageEmb (hT : ∀ (τ : P.Φ s) (x : P.E s), Φ τ x ∈ T) (τ : P.Φ s) : P.E s →+* T :=
  (Φ τ).codRestrict T (hT τ)

lemma stageEmb_apply (hT : ∀ (τ : P.Φ s) (x : P.E s), Φ τ x ∈ T) (τ : P.Φ s) (x : P.E s) :
    (P.stageEmb s hT τ x : ℂ) = Φ τ x := rfl

variable [NumberField T]

/-- **An eigen-chart on every integral model of the stage variety.** -/
theorem exists_eigenChart_of_cmVariety_model (hT : ∀ (τ : P.Φ s) (x : P.E s), Φ τ x ∈ T)
    {B : Over (Spec (of (𝓞 T)))} [IsAbelianScheme B] [ModuleObj (𝓞 (P.E s)) B]
    {p : (Over.map (complexBase T.val.toRingHom)).obj (P.cmVariety s) ⟶ B}
    (hp : IsGroupBaseChange (R := 𝓞 (P.E s)) _ p) :
    ∃ (V : B.left.Opens) (z : P.Φ s × Unit → Γ(B.left, V)),
      IsLieChart B (genericBase T) V z
        (fun a : 𝓞 (P.E s) ↦ Matrix.diagonal fun q : P.Φ s × Unit ↦ P.stageEmb s hT q.1 a) := by
  have hi : Function.Injective (T.val.toRingHom.comp (algebraMap (𝓞 T) T)) :=
    fun _ _ h ↦ Subtype.ext (T.val.injective h)
  have : IsSchemeTheoreticallyDominant (complexBase T.val.toRingHom) :=
    ModelDescent.isSchemeTheoreticallyDominant_specMap _ hi
  have dim := ModelDescent.relativeDimension_of_complex_fibre B hp.isPullback
    (P.smoothOfRelativeDimension_cmVariety s)
  obtain ⟨V, z, m, hz⟩ := exists_isLieChart (O := 𝓞 (P.E s)) dim (genericBase T)
  let j := Fintype.equivFinOfCardEq (show Fintype.card (P.Φ s × Unit) =
    Fintype.card (InfinitePlace (P.E s)) by simp)
  have chart := (hz (t := genericBase T) (φ := 𝟙 (of T)) (by simp)).reindex j
  let u := P.cmVarietyUniformisation s
  let e := (fibrePointEquiv hp).toAddMonoidHom.comp u.expMap
  have imm : IsHolomorphicImmersionAt (fun v ↦ (e v).left) 0 := by
    have h (v) : (e v).left = atGeneric u.expMap v ≫ p.left := fibrePointEquiv_left ..
    simp only [h]
    exact u.isHolomorphicImmersionAt_of_isPullback hp.isPullback 0
  let χ : 𝓞 (P.E s) → P.Φ s × Unit → T := fun a q ↦ P.stageEmb s hT q.1 a
  have act (a : 𝓞 (P.E s)) (v : P.Φ s × Unit → ℂ) :
      e ((Matrix.diagonal fun q ↦ T.val.toRingHom (χ a q)).mulVec v) = a • e v := by
    have h : (Matrix.diagonal fun q : P.Φ s × Unit ↦ T.val.toRingHom (χ a q)).mulVec v =
        fun q ↦ Φ q.1 (a : P.E s) * v q := funext (Matrix.mulVec_diagonal _ _)
    change fibrePointEquiv hp (u.expMap _) = a • fibrePointEquiv hp (u.expMap v)
    rw [← New.Arakelov.fibrePointEquiv_smul hp, ← P.cmVarietyUniformisation_smul s]
    exact congrArg (fun w ↦ fibrePointEquiv hp (u.expMap w)) h
  have sep : ∀ q q' : P.Φ s × Unit, q ≠ q' → ∃ a : 𝓞 (P.E s), χ a q ≠ χ a q' := by
    intro q q' hne
    by_contra! heq
    apply hne
    have hΦ : Φ q.1 = Φ q'.1 := IsFractionRing.ringHom_ext (A := 𝓞 (P.E s)) fun a ↦
      congrArg (fun x : T ↦ (x : ℂ)) (heq a)
    exact Prod.ext (by simpa only [mk_Φ] using congrArg InfinitePlace.mk hΦ) rfl
  obtain ⟨U, le, w, _, _, hc, _⟩ := exists_eigenChart chart T.val.toRingHom e imm χ act sep
  exact ⟨U, _, hc⟩

end New.Parameters
