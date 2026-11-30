import New.Derivatives.Vacuum.ThetaTranslationDescent
import New.Derivatives.Vacuum.PrincipalThetaGraphDescent
import New.Derivatives.Vacuum.TraceOneThetaLine

/-!
# The algebraic vacuum on a difference of projective polarizations

For a reference polarization represented by U − D, the trace-one graph on the
given fibre is the difference of two generated systems. Its numerator contains
D as a positive summand. Algebraizing the readings of this numerator after
twisting by the denominator gives the degree-one signed section itself.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField New New.Space New.ThetaTori New.Variety
open ERH.VacuumDescent.CubicalFibreModel
open scoped MonoidalCategory

namespace ERH.VacuumDescent.AppellHumbertLine

private theorem additive_of_linear_exp {A : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme A]
    {V : Type} [FinComplexSpace V] (u : Uniformisation A V) (f : A ⟶ A)
    (T : V →L[ℂ] V) (equiv : ∀ z, u.expMap (T z) = u.expMap z ≫ f) : IsAdditive f := by
  open CartesianMonoidalCategory in
  apply isAdditive_of_universal
  let pairs : V × V → ComplexPoint (A ⊗ A) :=
    fun p ↦ CartesianMonoidalCategory.lift (u.expMap p.1) (u.expMap p.2)
  have onto : Function.Surjective pairs := by
    intro z
    obtain ⟨x, hx⟩ := u.surjective (z ≫ CartesianMonoidalCategory.fst A A)
    obtain ⟨y, hy⟩ := u.surjective (z ≫ CartesianMonoidalCategory.snd A A)
    exact ⟨(x,y), by simp [pairs, hx, hy]⟩
  have : Smooth (A ⊗ A).hom := by rw [Over.tensorObj_hom]; infer_instance
  have : IsProper (A ⊗ A).hom := by rw [Over.tensorObj_hom]; infer_instance
  have sep := isSeparatingFamily_atGeneric_of_surjective onto
  change IsSeparatingFamily (fun p ↦ (pairs p).left) at sep
  apply sep.hom_ext
  rintro ⟨x,y⟩
  simp only [pairs, comp_add, ← Category.assoc, CartesianMonoidalCategory.lift_fst,
    CartesianMonoidalCategory.lift_snd, ← map_add, ← equiv]

private theorem par_pull {A : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme A]
    {c : Pic A.left} (hc : c.ParallelogramLaw) (f : A ⟶ A) [IsAdditive f] :
    (c.pull f.left).ParallelogramLaw := by
  intro T x y
  simpa [Pic.atPoint, ← Pic.pull_comp, ← Over.comp_left, add_comp, AddGrpObj.sub_comp] using hc (x ≫ f) (y ≫ f)

private theorem par_add {A : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme A]
    {c d : Pic A.left} (hc : c.ParallelogramLaw) (hd : d.ParallelogramLaw) :
    (c + d).ParallelogramLaw := by
  intro T x y
  have h := hc x y
  have h' := hd x y
  simp only [Pic.atPoint, map_add] at *
  linear_combination (norm := module) h + h'

private theorem nonneg_pull {V : Type} [FinComplexSpace V] {B : RealComplexForm V}
    (hB : IsPosRiemann B) (f : V →L[ℂ] V) (v : V) :
    0 ≤ RealComplexForm.riemannForm (B.pullForm f) v (Complex.I • v) := by
  rw [riemannForm_pullForm, map_smul]
  by_cases h : f v = 0
  · simp [h]
  · exact (hB.riemannForm_pos _ h).le

variable {K E : Type} [Field K] [Field E] [CMType E] [WeilData E] {σ : K →+* ℂ}
  {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}

local notation "Y" => Functor.obj (Over.pullback (complexBase σ)) M.group
local notation "W" => InfinitePlace E × Unit → ℂ
local notation "π" => Limits.pullback.fst M.group.hom (complexBase σ)

/-- On the prescribed graph the degree-one algebraic section has exactly the
Weil vacuum reading in every occupied chart, including along its zero divisor. -/
theorem ProjectivePolarizationGraph.exists_algebraicVacuum
    (G : ProjectivePolarizationGraph (σ := σ) (D := M) (E := E)) :
    ∃ s : LineBundle.H0 (X := (Y).left) (M.line.pull π) ℂ, s ≠ 0 ∧ ∀ z i,
      LandsIn (G.fibreChart.chart.point z) (M.line.opens i) →
      s.val i (.of ℂ) (G.uniformization.expMap z).left = G.fibreChart.chart.vacuumReading i z := by
  let u := G.uniformization
  let t := atGeneric (O := ℂ) u.expMap
  let b := G.endomorphism
  let j := 𝟙 Y + b
  let T := cmActionFock E Unit (traceOneStarInt E)
  let S := ContinuousLinearMap.id ℂ W + T
  have hb (z : W) : t (T z) = t z ≫ b.left := congrArg CommaMorphism.left (G.equivariant z)
  have he (z : W) : u.expMap (S z) = u.expMap z ≫ j := by
    simp only [S, _root_.add_apply, ContinuousLinearMap.id_apply, map_add, j,
      comp_add, Category.comp_id]
    exact congrArg (u.expMap z + ·) (G.equivariant z)
  have hj (z : W) : t (S z) = t z ≫ j.left := congrArg CommaMorphism.left (he z)
  have : IsAdditive b := additive_of_linear_exp u b T G.equivariant
  have : IsAdditive j := additive_of_linear_exp u j S he
  have maps (l : W) (hl : l ∈ u.lattice) : T l ∈ u.lattice := by
    rw [G.periods] at hl ⊢
    exact (isHermitianAction_realLattice E Unit).map_mem _ _ hl
  let U := G.upper
  let D := G.lower
  let Num := ((U.pull j.left).mul D).mul (D.pull b.left)
  let Den := ((D.pull j.left).mul U).mul (U.pull b.left)
  obtain ⟨B, χ, a, hU, posU⟩ := u.appell_humbert G.upperEmbedding G.upperPar
  obtain ⟨C, ψ, d, hD, posD⟩ := u.appell_humbert G.lowerEmbedding G.lowerPar
  have coord := ((hU.pull S hj (fun l hl ↦ u.lattice.add_mem hl (maps l hl))).mul hD).mul
    (hD.pull T hb maps)
  have pos : IsPosRiemann (B.pullForm S + C + C.pullForm T) := by
    refine ⟨fun v hv ↦ ?_⟩
    simp only [map_add, LinearMap.add_apply]
    exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (nonneg_pull posU S v)
      (posD.riemannForm_pos v hv)) (nonneg_pull posD T v)
  have par : Num.picClass.ParallelogramLaw := par_add (par_add (par_pull G.upperPar j)
    G.lowerPar) (par_pull G.lowerPar b)
  have range := thetaSpace_le_range_of_parallelogram u coord par
  have gen : Den.IsLinearSystem := ((hD.isLinearSystem.pull j.left).mul hU.isLinearSystem).mul
    (hU.isLinearSystem.pull b.left)
  have cls : ((M.line.pull π).mul Den).picClass = Num.picClass := by
    rw [LineBundle.picClass_mul, G.graphClass, Pic.pairing, atPoint_zero, add_zero, add_comm b]
    have invD : G.lower.inv.picClass = - G.lower.picClass := rfl
    simp only [Num, Den, LineBundle.picClass_mul, invD, Pic.atPoint,
      ← Pic.pull_picClass, map_add, map_neg, Over.id_left, Pic.pull_id, j, b, U, D]
    abel
  let C₀ := G.fibreChart.chart
  obtain ⟨lands, analytic, trans, period⟩ := C₀.fibre_readings u G.periods G.fibreChart.exp_eq
  obtain ⟨s, hs⟩ := exists_section_of_generated_twist u gen coord range cls
    (fun z i ↦ C₀.vacuumReading i z) analytic trans period
  have read (z i) (h : LandsIn (C₀.point z) (M.line.opens i)) := hs z i ((lands z i).mpr h)
  refine ⟨s, ?_, read⟩
  obtain ⟨z,i,hi,hn⟩ := C₀.exists_nonzero_vacuumReading
  intro hzero
  exact hn ((read z i hi).symm.trans (hzero ▸ rfl))

/-- The arithmetic principalization theorem consumes the section on this
complex fibre, with no projective-power assumption on the graph line. -/
theorem ProjectivePolarizationGraph.markedPrincipalization
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k} {n : ℕ}
    {F : IntermediateField ℚ ℂ} [NumberField F] {D : CubicalFibreModel (Spec (CommRingCat.of (𝓞 F)))}
    (G : ProjectivePolarizationGraph (σ := F.val.toRingHom) (D := D) (E := P.E n))
    (par : D.line.picClass.ParallelogramLaw) (symm : (D.line.pull (-𝟙 D.group).left).IsIsomorphic D.line) :
    HasMarkedPrincipalization (P := P) (n := n) G.uniformization symm := by
  obtain ⟨s, hs, _⟩ := G.exists_algebraicVacuum
  exact exists_marked_principalModel_of_geometric_section G.uniformization G.periods G.fibreChart.chart
    G.fibreChart.exp_eq s hs par symm

/-- Construct the signed integral stage from two unsigned projective systems
on the good CM group. Their quotient represents its reference class and their
Riemann forms differ by the physical Fock form. -/
theorem exists_markedStage_of_projectiveDifference
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k} {n : ℕ}
    {F : IntermediateField ℚ ℂ} [NumberField F]
    (A : Over (Spec (CommRingCat.of (𝓞 F)))) [IsAbelianScheme A] [ModuleObj (𝓞 (P.E n)) A]
    (c : Pic A.left) (cube : c.CubeLaw)
    (u : Uniformisation ((Over.pullback (complexBase F.val.toRingHom)).obj A) (P.Φ n × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E n) Unit)
    (cm : ∀ (a : 𝓞 (P.E n)) z, u.expMap (cmActionFock (P.E n) Unit a z) = a • u.expMap z)
    {I J : Type} [Finite I] [Finite J]
    (U : LineBundle ((Over.pullback (complexBase F.val.toRingHom)).obj A).left I)
    (D : LineBundle ((Over.pullback (complexBase F.val.toRingHom)).obj A).left J)
    (eu : U.IsProjEmbedding ((Over.pullback (complexBase F.val.toRingHom)).obj A).hom)
    (ed : D.IsProjEmbedding ((Over.pullback (complexBase F.val.toRingHom)).obj A).hom)
    (pu : U.picClass.ParallelogramLaw) (pd : D.picClass.ParallelogramLaw)
    (reference : (U.mul D.inv).picClass = c.pull ((Over.mapPullbackAdj
      (complexBase F.val.toRingHom)).counit.app A).left)
    (polarization : projectiveForm u eu pu = (fockForm (P.Φ n × Unit)).riemannForm + projectiveForm u ed pd)
    (coeff : IntermediateField ℚ ℂ) [NumberField coeff] :
    ∃ (F' : IntermediateField ℚ ℂ) (_ : NumberField F'), F ≤ F' ∧ coeff ≤ F' ∧
      ∀ (T : IntermediateField ℚ ℂ) [NumberField T], F' ≤ T → Nonempty (MarkedPrincipalCMStage P n T) := by
  obtain ⟨I₀, L, r, hL, hr, sym⟩ := exists_rigidified_symmetric_graphLine (E := P.E n) cube
  have cub : L.picClass.CubeLaw := hL ▸ traceOneGraphClass_cubeLaw (E := P.E n) cube
  have par := Pic.ParallelogramLaw.of_cubeLaw_of_isSymmetric cub
    (Pic.isSymmetric_of_pull_neg (LineBundle.picClass_eq_iff.2 sym))
  let Aℂ := (Over.pullback (complexBase F.val.toRingHom)).obj A
  let b : Aℂ ⟶ Aℂ := traceOneStarInt (P.E n) • 𝟙 Aℂ
  have equiv (z) : u.expMap (cmActionFock (P.E n) Unit (traceOneStarInt (P.E n)) z) =
      u.expMap z ≫ b := by
    dsimp only [b, Aℂ]
    rw [ModuleObj.comp_smul, Category.comp_id]
    exact cm _ z
  let proj := ((Over.mapPullbackAdj (complexBase F.val.toRingHom)).counit.app A).left
  have graph : (L.pull proj).picClass = (U.mul D.inv).picClass.pairing b (𝟙 Aℂ) := by
    rw [← Pic.pull_picClass, hL, reference]
    exact traceOneGraphClass_pull (E := P.E n) (c := c)
      (isGroupBaseChange_counit (O := 𝓞 (P.E n)) (complexBase F.val.toRingHom) (A := A))
  let M := ofParallelogram A L r hr par
  let : ModuleObj (𝓞 (P.E n)) M.group := inferInstanceAs (ModuleObj (𝓞 (P.E n)) A)
  let G : ProjectivePolarizationGraph (σ := F.val.toRingHom) (D := M) (E := P.E n) :=
    { uniformization := u
      periods := lat
      endomorphism := b
      equivariant := equiv
      upperIndex := I
      lowerIndex := J
      upper := U
      lower := D
      upperEmbedding := eu
      lowerEmbedding := ed
      upperPar := pu
      lowerPar := pd
      polarization := polarization
      graphClass := graph }
  have mark := G.markedPrincipalization (P := P) (n := n) par sym
  obtain ⟨F', _, h, stage⟩ := (mark.exists_cm_model (M := M) cm).exists_stage
  let : NumberField ↥(F' ⊔ coeff) :=
    { to_finiteDimensional := IntermediateField.finiteDimensional_sup F' coeff }
  exact ⟨F' ⊔ coeff, inferInstance, h.trans le_sup_left, le_sup_right,
    fun T _ j ↦ stage T (le_sup_left.trans j)⟩

end ERH.VacuumDescent.AppellHumbertLine
