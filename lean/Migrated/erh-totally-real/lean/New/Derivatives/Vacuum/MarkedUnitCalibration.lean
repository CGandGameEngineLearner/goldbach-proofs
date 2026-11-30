import New.Derivatives.Field.HalfIdealTransport
import New.Derivatives.Vacuum.MarkedCMConjugation
import New.Derivatives.Divisibility.MarkedDivisionLifts

/-! # Calibrating the finite marking on a signed CM fibre

Multiplying the chosen generator of the period ideal by a profinite unit
leaves its rational lattice, archimedean chart and signed multipliers intact.
It changes the labels of the actual torsion points by that unit. -/

noncomputable section
open CategoryTheory AlgebraicGeometry NumberField New New.Variety

namespace New.WeilData
variable {E : Type} [Field E] [CMType E] (W : WeilData E)

private theorem local_unit (u : (Ô E)ˣ) (w : FinPlace E) : Valued.v (u.val.val w) = 1 := by
  let a := u.map (Ô E).subtype.toMonoidHom
  have ha : a ∈ idelesUnitOff (K := E) ∅ := by
    rw [idelesUnitOff_empty]
    exact ⟨u.val.prop, u.inv.prop⟩
  exact mem_idelesUnitOff.mp ha w (Set.notMem_empty _)

/-- A different generator of the same finite period ideal. -/
@[instance_reducible]
def reframe (u : (Ô E)ˣ) : WeilData E := { W with
  α := W.α * u.map (Ô E).subtype.toMonoidHom
  self_dual := by
    intro w
    change Valued.v ((algebraMap E (𝔸f E) W.j * (W.α.val * u.val.val) *
      star (W.α.val * u.val.val)) w) = _
    rw [show algebraMap E (𝔸f E) W.j * (W.α.val * u.val.val) * star (W.α.val * u.val.val) =
      (algebraMap E (𝔸f E) W.j * W.α.val * star W.α.val) * u.val.val * star u.val.val by rw [star_mul']; ring]
    rw [finAdele_mul_apply,finAdele_mul_apply, map_mul,map_mul,v_star_apply,local_unit,local_unit,
      mul_one,mul_one,W.self_dual] }

variable {I : Type} (u : (Ô E)ˣ)

theorem reframe_finiteImage (γ : I → E) :
    @finiteImage E I _ _ (W.reframe u) γ = u.inv.val • (@finiteImage E I _ _ W γ) := by
  funext i
  change (W.α * u.map (Ô E).subtype.toMonoidHom).inv * algebraMap E (𝔸f E) (γ i) =
    u.inv.val * (W.α.inv * algebraMap E (𝔸f E) (γ i))
  exact mul_assoc ..

theorem reframe_idealLattice :
    @idealLattice E I _ _ (W.reframe u) = @idealLattice E I _ _ W := by
  apply idealLattice_eq_of_valuation_alpha_eq
  intro w
  change Valued.v ((W.α.val * u.val.val) w) = _
  rw [finAdele_mul_apply, map_mul, local_unit, mul_one]

theorem reframe_realLattice :
    @realLattice E I _ _ (W.reframe u) = @realLattice E I _ _ W := by
  change ((@idealLattice E I _ _ (W.reframe u)).map _).toIntSubmodule = _
  rw [W.reframe_idealLattice]
  rfl

end New.WeilData

namespace ERH.VacuumDescent.CubicalFibreModel
variable {E K : Type} [Field E] [CMType E] [W : WeilData E] [Field K]
    {η : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}

/-- Reuse the same exponential map, signed chart bases, and rigidification
when only the generator of the finite period ideal changes. -/
def GeometricFibreChart.reframe (C : GeometricFibreChart η M E) (u : (Ô E)ˣ) :
    @GeometricFibreChart K _ η M E _ _ (W.reframe u) := by
  let ch : @SignedCharts K _ η M E _ _ (W.reframe u) := by
    refine @SignedCharts.mk K _ η M E _ _ (W.reframe u) C.chart.expMap C.chart.holomorphic
      (fun γ hγ ↦ C.chart.period γ (W.reframe_idealLattice u ▸ hγ)) C.chart.basis C.chart.nonzero
      C.chart.analytic C.chart.transition ?_ C.chart.rigidified
    intro γ hγ z i hi
    have h := C.chart.automorphy γ (W.reframe_idealLattice u ▸ hγ) z i hi
    simp only [ahMultiplier, semichar_finiteImage_eq_exp] at h ⊢
    exact h
  exact @GeometricFibreChart.mk K _ η M E _ _ (W.reframe u) C.uniformization
    (C.lattice_eq.trans (W.reframe_realLattice u).symm) ch C.exp_eq

/-- In the new marking the *same point* is read at the inverse unit times its
old finite label. This is an identity in the integral group's point functor. -/
theorem GeometricFibreChart.reframe_point (C : GeometricFibreChart η M E) (u : (Ô E)ˣ) (x : Unit → 𝔸f E) :
    let D := C.reframe u
    @markedTorsionPoint E K _ _ (W.reframe u) _ η M (@GeometricFibreChart.uniformization _ _ _ _ _ _ _ (W.reframe u) D)
      (@GeometricFibreChart.lattice_eq _ _ _ _ _ _ _ (W.reframe u) D)
      (torsionClass (u.inv.val • x)) =
      markedTorsionPoint C.uniformization C.lattice_eq (torsionClass x) := by
  intro D
  obtain ⟨γ,hγ⟩ := exists_markedLabel (torsionClass x)
  have hw : torsionClass (u.inv.val • (@finiteImage E Unit _ _ W γ)) = torsionClass (u.inv.val • x) := by
    apply torsionClass_eq_iff.mpr
    intro i
    simpa only [Pi.smul_apply, smul_eq_mul, ← mul_sub] using
      (Ô E).mul_mem u.inv.prop (torsionClass_eq_iff.mp hγ i)
  rw [← hw, ← W.reframe_finiteImage u γ, ← hγ,
    @markedTorsionPoint_apply E K _ _ (W.reframe u) _ η M _ _ γ,
    @markedTorsionPoint_apply E K _ _ W _ η M _ _ γ]
  rfl

section Conjugate

open New.Space New.stdLattice SignedCharts

variable (τ : ℂ ≃+* ℂ) {pe : PlaceEmbedding E} [T : WeilData (WithPlaceEmbedding E pe)]
    [ModuleObj (𝓞 E) M.group] (C : GeometricFibreChart η M E)
    (D : GeometricFibreChart (τ.toRingHom.comp η) M (WithPlaceEmbedding E pe))
    (hC : C.IsCMMarked) (hD : D.IsCMMarked)

/-- In the marking determined by the geometric action on division points, the
raw geometric idele is the ratio of the two finite period scales. -/
theorem calibrated_frame_on_torsion :
    let a := (existsUnique_conjugateTorsionUnit τ C D hC hD).choose
    let D' := D.reframe a
    letI := T.reframe a
    let f := (show (𝔸f E)ˣ from (T.reframe a).α) * W.α⁻¹
    ∀ y : Unit → 𝔸f E, specMap τ.toRingHom ≫
      (markedTorsionPoint C.uniformization C.lattice_eq (torsionClass (W.α.inv • y))).left =
      (markedTorsionPoint D'.uniformization D'.lattice_eq
        (torsionClass ((show 𝔸f E from (T.reframe a).α.inv) • (f.val • y)))).left := by
  let a := (existsUnique_conjugateTorsionUnit τ C D hC hD).choose
  let β : (𝔸f E)ˣ := (T.reframe a).α
  intro _ Dnew _ y
  let x := W.α.inv • y
  have h := (existsUnique_conjugateTorsionUnit τ C D hC hD).choose_spec.1 x
  have read := congrArg Over.Hom.left (D.reframe_point a (a.val.val • x))
  have inv : a.inv.val * a.val.val = 1 := congrArg Subtype.val a.inv_val
  have cancel : a.inv.val • (a.val.val • x) = x :=
    (mul_smul a.inv.val a.val.val x).symm.trans (by rw [inv, one_smul])
  have norm : β.inv • ((β * W.α⁻¹).val • y) = x := by
    exact (mul_smul β.inv _ y).symm.trans (by rw [Units.val_mul, ← mul_assoc, β.inv_val, one_mul]; rfl)
  let := T.reframe a
  let point (z : Unit → 𝔸f E) := (markedTorsionPoint (E := WithPlaceEmbedding E pe)
    Dnew.uniformization Dnew.lattice_eq (torsionClass z)).left
  exact (h.trans read.symm).trans (congrArg point (cancel.trans norm.symm))

/-- At each level one rational multiplier works on all the marked translates
in the calibrated chart. The ordinary finite representation and the signed,
unpowered line reading are evaluated on the same labels. -/
theorem exists_calibrated_marked_level_ordinary {N : ℕ} (hN : N ≠ 0) :
    let a := (existsUnique_conjugateTorsionUnit τ C D hC hD).choose
    let D' := D.reframe a
    letI := T.reframe a
    ∃ q : Eˣ, ∀ γ : Unit → E, (N : E) • γ ∈ idealLattice E Unit →
      let δ : Unit → WithPlaceEmbedding E pe := q.val • γ
      let x : Unit → 𝔸f E := finiteImage (E := E) γ
      let y : Unit → 𝔸f E := finiteImage (E := WithPlaceEmbedding E pe) δ
      specMap τ.toRingHom ≫ C.chart.point (realImage (E := E) γ) =
        D'.chart.point (realImage (E := WithPlaceEmbedding E pe) δ) ∧
      x - y ∈ stdLattice E Unit ∧
      selfDualAddChar (WithPlaceEmbedding E pe) (half * (star (x - y) ⬝ᵥ y)) = 1 ∧
      semichar (E := WithPlaceEmbedding E pe) (x - y) = 1 ∧
      (∀ (V : Space (WithPlaceEmbedding E pe) Unit 1) [V.IsStd],
        V.ϱ (finVec (E := WithPlaceEmbedding E pe) x) V.vacElem =
          V.ϱ (finVec (E := WithPlaceEmbedding E pe) y) V.vacElem) ∧
      orderOf (translatedLinePhase τ C.chart D'.chart γ δ) ∣ N ^ 2 * 2 ∧
      ∀ {S : M.chart → PointFn M.X}, M.line.IsSection S →
        τ (ratShift (E := E) γ (C.chart.sectionFunction S) 0) =
          translatedLinePhase τ C.chart D'.chart γ δ *
            ratShift (E := WithPlaceEmbedding E pe) δ (D'.chart.sectionFunction S) 0 := by
  let a := (existsUnique_conjugateTorsionUnit τ C D hC hD).choose
  let D' := D.reframe a
  have hf := calibrated_frame_on_torsion τ C D hC hD
  let := T.reframe a
  exact exists_marked_level_ordinary_of_frame τ C D' _ hf rfl hN

end Conjugate

end ERH.VacuumDescent.CubicalFibreModel
