import New.Derivatives.Vacuum.CubicalConjugateHeight
import New.Derivatives.Vacuum.MarkedCMTorsion
import New.Derivatives.Vacuum.TranslatedCubicalBasis
import New.Derivatives.Vacuum.PhysicalDivisionLifts

/-!
# The ordinary vacuum translate of a marked CM torsion point

A single rational multiplier represents the whole conjugate level in the
physical half-ideal frames. The representative contributes no scalar in
the ordinary Weil action, including on the 2-primary part.
-/

noncomputable section

open New New.Variety New.Space New.stdLattice Matrix NumberField CategoryTheory AlgebraicGeometry

namespace ERH.CMReciprocity

variable {E : Type} [Field E] [CMType E] [WeilData E] {pe : PlaceEmbedding E}
  [WeilData (WithPlaceEmbedding E pe)]

/-- Approximate once at level `2N²`. Applying that congruence to `γ/(2N)`
identifies both translation factors on the whole original marked level. -/
theorem exists_rational_on_marked_level_ordinary (a : (Ô E)ˣ) {N : ℕ} (hN : N ≠ 0) :
    ∃ q : Eˣ,
      (∀ γ ∈ idealLattice E Unit, q.val • γ ∈ idealLattice (WithPlaceEmbedding E pe) Unit) ∧
      ∀ γ : Unit → E, (N : E) • γ ∈ idealLattice E Unit →
        let δ : Unit → WithPlaceEmbedding E pe := q.val • γ
        let y : Unit → 𝔸f E := finiteImage (E := WithPlaceEmbedding E pe) δ
        let x := a.val.val • finiteImage (E := E) γ
        x - y ∈ stdLattice E Unit ∧
        selfDualAddChar (WithPlaceEmbedding E pe) (half * (star (x - y) ⬝ᵥ y)) = 1 ∧
        semichar (E := WithPlaceEmbedding E pe) (x - y) = 1 ∧
        ∀ (V : Space (WithPlaceEmbedding E pe) Unit 1) [V.IsStd],
          V.ϱ (finVec (E := WithPlaceEmbedding E pe) x) V.vacElem = V.ϱ (finVec (E := WithPlaceEmbedding E pe) y) V.vacElem ∧
          V.entireTheta (V.ϱ (finVec (E := WithPlaceEmbedding E pe) x) V.vacElem) =
            ratShift (E := WithPlaceEmbedding E pe) (-δ) (V.entireTheta V.vacElem) := by
  let d := 2 * N
  have hd : d ≠ 0 := mul_ne_zero (by decide) hN
  obtain ⟨q, hlat, hq⟩ := exists_rational_on_marked_level (pe := pe) a (mul_ne_zero hd hN)
  refine ⟨q, hlat, fun γ hγ ↦ ?_⟩
  let v := (d : E)⁻¹ • γ
  have hden : (d : E) • v = γ := by
    rw [show v = _ from rfl, ← mul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd), one_smul]
  have hdiv : d • v = γ := by simpa only [Nat.cast_smul_eq_nsmul] using hden
  have hv : ((d * N : ℕ) : E) • v ∈ idealLattice E Unit := by
    rw [Nat.mul_comm d N, Nat.cast_mul, mul_smul, hden]
    exact hγ
  let z := a.val.val • finiteImage (E := E) v - (show Unit → 𝔸f E from finiteImage (E := WithPlaceEmbedding E pe) (q.val • v))
  have hz : z ∈ stdLattice E Unit := torsionClass_eq_iff.mp (hq v hv).symm
  let δ : Unit → WithPlaceEmbedding E pe := q.val • γ
  let y : Unit → 𝔸f E := finiteImage (E := WithPlaceEmbedding E pe) δ
  let x := a.val.val • finiteImage (E := E) γ
  have hu : x - y = (2 * N) • z := by
    change x - y = d • (a.val.val • finiteImage (E := E) v -
      (show Unit → 𝔸f E from finiteImage (E := WithPlaceEmbedding E pe) (q.val • v)))
    let v' : Unit → WithPlaceEmbedding E pe := q.val • v
    have hvt : d • v' = δ := (smul_comm d q.val v).trans (congrArg (q.val • ·) hdiv)
    have ht : d • finiteImage (E := WithPlaceEmbedding E pe) v' =
        finiteImage (E := WithPlaceEmbedding E pe) δ := by
      rw [← map_nsmul]
      exact congrArg (finiteImage (E := WithPlaceEmbedding E pe)) hvt
    rw [smul_sub, smul_comm d a.val.val, ← map_nsmul, hdiv]
    exact congrArg (x - ·) ht.symm
  have hy : N • y ∈ stdLattice E Unit := by
    have h := hlat _ hγ
    rw [smul_comm] at h
    have hδ : (N : WithPlaceEmbedding E pe) • δ ∈ idealLattice (WithPlaceEmbedding E pe) Unit := h
    exact (show N • finiteImage (E := WithPlaceEmbedding E pe) δ ∈ stdLattice (WithPlaceEmbedding E pe) Unit by
      simpa only [Nat.cast_smul_eq_nsmul, map_nsmul] using (mem_idealLattice.mp hδ))
  have hmem : x - y ∈ stdLattice E Unit := hu ▸ (stdLattice E Unit).nsmul_mem hz _
  obtain ⟨hc, hs⟩ := PhysicalTransport.division_period_characters (E := WithPlaceEmbedding E pe) hy hz
  exact ⟨hmem, hu ▸ hc, hu ▸ hs, fun V _ ↦ PhysicalTransport.rho_finVec_eq_of_division_period V δ hy hz hu⟩

end ERH.CMReciprocity

namespace ERH.VacuumDescent.CubicalFibreModel

open SignedCharts

variable {K E : Type} [Field K] [Field E] [CMType E] [WeilData E]
    {σ : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    (τ : ℂ ≃+* ℂ) {pe : PlaceEmbedding E} [W : WeilData (WithPlaceEmbedding E pe)]
    (C : GeometricFibreChart σ M E) (D : GeometricFibreChart (τ.toRingHom.comp σ) M (WithPlaceEmbedding E pe))

/-- The raw physical idele supplied by the reflex comparison gives the
identity on normalized labels exactly when it is the quotient of the two
Weil frames. The test on the left uses only rational marked points. -/
theorem identity_labels_iff_frame (f : (𝔸f E)ˣ)
    (hf : ∀ y : Unit → 𝔸f E, specMap τ.toRingHom ≫ (markedTorsionPoint C.uniformization C.lattice_eq
      (torsionClass ((WeilData.α (E := E)).inv • y))).left =
      (markedTorsionPoint D.uniformization D.lattice_eq
        (torsionClass ((show 𝔸f E from W.α.inv) • (f.val • y)))).left) :
    (∀ γ : Unit → E, specMap τ.toRingHom ≫ C.chart.point (realImage (E := E) γ) =
      (markedTorsionPoint D.uniformization D.lattice_eq (torsionClass (finiteImage (E := E) γ))).left) ↔
      f = (show (𝔸f E)ˣ from W.α) * (WeilData.α (E := E))⁻¹ := by
  let α := WeilData.α (E := E)
  let β : (𝔸f E)ˣ := W.α
  let raw (x : Unit → 𝔸f E) := α.val • x
  have hpoint (γ : Unit → E) : (markedTorsionPoint C.uniformization C.lattice_eq
        (torsionClass (finiteImage (E := E) γ))).left = C.chart.point (realImage γ) := by
    rw [markedTorsionPoint_apply]
    simp only [SignedCharts.point, C.exp_eq, markedExpMap, markedExpMapOfBaseChange]
  let source (t : AdelicTorsion E Unit) := specMap τ.toRingHom ≫
    (markedTorsionPoint C.uniformization C.lattice_eq t).left
  let target (t : AdelicTorsion E Unit) := (markedTorsionPoint D.uniformization D.lattice_eq t).left
  have diag (x : Unit → 𝔸f E) : source (torsionClass x) =
      target (torsionClass ((β.inv * (f.val * α.val)) • x)) := by
    have ht := hf (raw x)
    change source (torsionClass (α.inv • (α.val • x))) =
      target (torsionClass (β.inv • (f.val • (α.val • x)))) at ht
    simpa only [← mul_smul, α.inv_val, one_smul, mul_assoc] using ht
  constructor
  · intro h
    have fixed (x : Unit → 𝔸f E) : source (torsionClass x) = target (torsionClass x) := by
      obtain ⟨γ, hg⟩ := exists_markedLabel (E := E) (torsionClass x)
      rw [← hg]
      exact (congrArg (specMap τ.toRingHom ≫ ·) (hpoint γ)).trans (h γ)
    have hh : β.inv * (f.val * α.val) = 1 := by
      apply ERH.CMReciprocity.adelicScalar_ext
      intro x
      rw [one_smul]
      apply markedTorsionPoint_injective D.uniformization D.lattice_eq
      exact Over.OverMorphism.ext ((diag x).symm.trans (fixed x))
    apply Units.ext
    change f.val = β.val * α.inv
    linear_combination β.val * α.inv * hh - f.val * α.inv * α.val * β.val_inv - f.val * α.val_inv
  · intro h γ
    rw [← hpoint]
    have eqn : β.inv * (f.val * α.val) = 1 := by
      rw [h]
      change β.inv * (β.val * α.inv * α.val) = 1
      rw [mul_assoc β.val, α.inv_val, mul_one, β.inv_val]
    change source (torsionClass (finiteImage (E := E) γ)) = target (torsionClass (finiteImage (E := E) γ))
    simpa only [eqn, one_smul] using diag (finiteImage (E := E) γ)

/-- Once the physical frame realizes the geometric idelic action, one
rational multiplier at level `2N²` gives the conjugate points, ordinary
Weil translates, and actual transported fibre factors at the same labels. -/
theorem exists_marked_level_ordinary_of_frame (f : (𝔸f E)ˣ)
    (hf : ∀ y : Unit → 𝔸f E, specMap τ.toRingHom ≫ (markedTorsionPoint C.uniformization C.lattice_eq
      (torsionClass ((WeilData.α (E := E)).inv • y))).left =
      (markedTorsionPoint D.uniformization D.lattice_eq
        (torsionClass ((show 𝔸f E from W.α.inv) • (f.val • y)))).left)
    (hframe : f = (show (𝔸f E)ˣ from W.α) * (WeilData.α (E := E))⁻¹) {N : ℕ} (hN : N ≠ 0) :
    ∃ q : Eˣ, ∀ γ : Unit → E, (N : E) • γ ∈ idealLattice E Unit →
      let δ : Unit → WithPlaceEmbedding E pe := q.val • γ
      let x : Unit → 𝔸f E := finiteImage (E := E) γ
      let y : Unit → 𝔸f E := finiteImage (E := WithPlaceEmbedding E pe) δ
      specMap τ.toRingHom ≫ C.chart.point (realImage (E := E) γ) =
        D.chart.point (realImage (E := WithPlaceEmbedding E pe) δ) ∧
      x - y ∈ stdLattice E Unit ∧
      selfDualAddChar (WithPlaceEmbedding E pe) (half * (star (x - y) ⬝ᵥ y)) = 1 ∧
      semichar (E := WithPlaceEmbedding E pe) (x - y) = 1 ∧
      (∀ (V : Space (WithPlaceEmbedding E pe) Unit 1) [V.IsStd],
        V.ϱ (finVec (E := WithPlaceEmbedding E pe) x) V.vacElem =
          V.ϱ (finVec (E := WithPlaceEmbedding E pe) y) V.vacElem) ∧
      orderOf (translatedLinePhase τ C.chart D.chart γ δ) ∣ N ^ 2 * 2 ∧
      ∀ {S : M.chart → PointFn M.X}, M.line.IsSection S →
        τ (ratShift (E := E) γ (C.chart.sectionFunction S) 0) =
          translatedLinePhase τ C.chart D.chart γ δ *
            ratShift (E := WithPlaceEmbedding E pe) δ (D.chart.sectionFunction S) 0 := by
  obtain ⟨q, hlat, hq⟩ := ERH.CMReciprocity.exists_rational_on_marked_level_ordinary (pe := pe) 1 hN
  refine ⟨q, fun γ hγ ↦ ?_⟩
  let δ : Unit → WithPlaceEmbedding E pe := q.val • γ
  have h := hq γ hγ
  simp only [Units.val_one, Subring.coe_one, one_smul] at h
  obtain ⟨hg, hc, hs, hv⟩ := h
  have pt := (identity_labels_iff_frame τ C D f hf).2 hframe γ
  let target (t : AdelicTorsion E Unit) := (markedTorsionPoint D.uniformization D.lattice_eq t).left
  have eqT := congrArg target (torsionClass_eq_iff.mpr hg)
  have pt' := (pt.trans eqT).trans (congrArg Over.Hom.left
    (markedTorsionPoint_apply (E := WithPlaceEmbedding E pe) D.uniformization D.lattice_eq δ))
  have hd : specMap τ.toRingHom ≫ C.chart.point (realImage (E := E) γ) =
      D.chart.point (realImage (E := WithPlaceEmbedding E pe) δ) := by
    simpa only [SignedCharts.point, D.exp_eq, markedExpMap, markedExpMapOfBaseChange] using pt'
  have hn : (N : WithPlaceEmbedding E pe) • δ ∈ idealLattice (WithPlaceEmbedding E pe) Unit :=
    (smul_comm q.val (N : E) γ) ▸ hlat _ hγ
  exact ⟨hd, hg, hc, hs, fun V _ ↦ (hv V).1, translatedLinePhase_order_dvd τ C.chart D.chart rfl γ δ N hγ hn hd,
    fun {_} hS ↦ translatedLinePhase_mul_reading τ C.chart D.chart γ δ hd hS⟩

end ERH.VacuumDescent.CubicalFibreModel
