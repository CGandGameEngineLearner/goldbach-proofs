import New.Derivatives.Vacuum.IntegralCubicalGraphCharts
import New.Derivatives.Vacuum.IsogenyThetaSection
import New.Derivatives.Vacuum.ProjectiveVacuumPrincipalization

/-! # A primitive signed integral generator on the marked CM graph -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField New New.Space
open scoped MonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] {P : Parameters k} {n : ℕ}
    {K : IntermediateField ℚ ℂ} [NumberField K] {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}

/-- A principalized family with its original lattice, exponential, integral
CM action, signed divisor and nonzero reduction in every residue characteristic. -/
def HasMarkedCMPrincipalization [ModuleObj (𝓞 (P.E n)) M.group]
    (v : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj M.group) (P.Φ n × Unit → ℂ))
    (symm : (M.line.pull (-𝟙 M.group).left).IsIsomorphic M.line) : Prop :=
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (h : K ≤ F),
      ∀ (T : IntermediateField ℚ ℂ) [NumberField T] (j : F ≤ T),
        ∃ b : Module.Basis Unit (𝓞 T) ((PrincipalThetaModel.lineOver M.group M.line (h.trans j)).H0 (𝓞 T)),
          let D := PrincipalThetaModel.ofBaseChange M.group M.line (h.trans j) M.rigidification M.rigidified symm b
          ∃ (par : D.line.picClass.ParallelogramLaw)
            (u : Uniformisation ((Over.pullback (complexBase T.val.toRingHom)).obj D.group) (P.Φ n × Unit → ℂ)),
            u.lattice = realLattice (P.E n) Unit ∧
            (∀ z, (markedExpMap (M := D.model par) u z).left ≫
              pullback.fst M.group.hom (specMap (ringOfIntegersIncl (h.trans j))) = (markedExpMap v z).left) ∧
            (let e : (P.Φ n × Unit → ℂ) →+ (Over.mk (complexBase T.val.toRingHom) ⟶
                PrincipalThetaModel.groupOver M.group (h.trans j)) := markedExpMap (M := D.model par) u
             ∀ (a : 𝓞 (P.E n)) z, e (cmActionFock (P.E n) Unit a z) = a • e z) ∧
            HasSignedThetaDivisor (P := P) (n := n) (M := D.model par) (markedExpMap u) D.section ∧
            ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], reducedPowerSection (M := D.model par)
              (σ := T.val.toRingHom) (p := p) (N := 1) D.isSection ≠ 0

omit [NumberField K] in
/-- Principalization carries the specified action of every CM integer to
the actual signed generator's marked group after every further extension. -/
theorem HasMarkedPrincipalization.exists_cm_model [ModuleObj (𝓞 (P.E n)) M.group]
    {v : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj M.group) (P.Φ n × Unit → ℂ)}
    (cm : ∀ (a : 𝓞 (P.E n)) z, v.expMap (cmActionFock (P.E n) Unit a z) = a • v.expMap z)
    {symm : (M.line.pull (-𝟙 M.group).left).IsIsomorphic M.line}
    (mark : HasMarkedPrincipalization (P := P) (n := n) v symm) :
    HasMarkedCMPrincipalization (P := P) (n := n) v symm := by
  obtain ⟨F, hF, h, models⟩ := mark
  refine ⟨F, hF, h, fun T _ j ↦ ?_⟩
  obtain ⟨b, par, u, lat, exp, div, finite⟩ := models T j
  refine ⟨b, par, u, lat, exp, ?_, div, finite⟩
  exact cm_marked_of_projection (M := M) (h.trans j) (markedExpMap v)
    (markedExpMap (M := (PrincipalThetaModel.ofBaseChange M.group M.line (h.trans j)
      M.rigidification M.rigidified symm b).model par) u) exp (markedExpMap_cm (M := M) v cm)

/-- The integral theta basis, CM action and signed divisor used together by the
physical endpoint at one level and one embedded coefficient field. -/
structure MarkedPrincipalCMStage (P : Parameters k) (n : ℕ) (T : IntermediateField ℚ ℂ) [NumberField T] where
  principal : PrincipalThetaModel T
  action : ModuleObj (𝓞 (P.E n)) principal.group
  parallelogram : principal.line.picClass.ParallelogramLaw
  uniformisation : Uniformisation ((Over.pullback (complexBase T.val.toRingHom)).obj principal.group)
    (P.Φ n × Unit → ℂ)
  lattice : uniformisation.lattice = realLattice (P.E n) Unit
  cm_marked :
    letI := action
    let e : (P.Φ n × Unit → ℂ) →+ (Over.mk (complexBase T.val.toRingHom) ⟶ principal.group) :=
      markedExpMap (M := principal.model parallelogram) uniformisation
    ∀ (a : 𝓞 (P.E n)) z, e (cmActionFock (P.E n) Unit a z) = a • e z
  divisor : HasSignedThetaDivisor (P := P) (n := n) (M := principal.model parallelogram)
    (markedExpMap uniformisation) principal.section

omit [NumberField K] in
/-- Choose the endpoint's geometric stage over any number field containing the
principalizing field, with the transported CM action and the same integral basis. -/
theorem HasMarkedCMPrincipalization.exists_stage [ModuleObj (𝓞 (P.E n)) M.group]
    {v : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj M.group) (P.Φ n × Unit → ℂ)}
    {symm : (M.line.pull (-𝟙 M.group).left).IsIsomorphic M.line}
    (mark : HasMarkedCMPrincipalization (P := P) (n := n) v symm) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F), K ≤ F ∧
      ∀ (T : IntermediateField ℚ ℂ) [NumberField T], F ≤ T → Nonempty (MarkedPrincipalCMStage P n T) := by
  obtain ⟨F, hF, h, models⟩ := mark
  refine ⟨F, hF, h, fun T _ j ↦ ?_⟩
  obtain ⟨b, par, u, lat, _, cm, div, _⟩ := models T j
  exact ⟨⟨PrincipalThetaModel.ofBaseChange M.group M.line (h.trans j) M.rigidification M.rigidified symm b,
    inferInstanceAs (ModuleObj (𝓞 (P.E n)) (PrincipalThetaModel.groupOver M.group (h.trans j))),
    par, u, lat, cm, div⟩⟩

private instance graphModule {O : Type} [Ring O] (A : Over (Spec (CommRingCat.of (𝓞 K))))
    [IsAbelianScheme A] [ModuleObj O A] {I : Type} (L : LineBundle A.left I)
    (r : I → PointFn (Spec (CommRingCat.of (𝓞 K))))
    (hr : (L.pull (0 : Over.mk (𝟙 _) ⟶ A).left).IsFrame r) (par : L.picClass.ParallelogramLaw) :
    ModuleObj O (ofParallelogram A L r hr par).group := inferInstanceAs (ModuleObj O A)

/-- One polarized projective realization of a positive multiple of the graph
class on the marked complex fibre constructs the primitive integral CM model.
The choice starts with a reference Picard class on the good group. -/
theorem exists_principalCMGraph_of_projective_power
    (A : Over (Spec (CommRingCat.of (𝓞 K)))) [IsAbelianScheme A] [ModuleObj (𝓞 (P.E n)) A]
    (c : Pic A.left) (cube : c.CubeLaw)
    (adj : ∀ {T : Over (Spec (CommRingCat.of (𝓞 K)))} (x y : T ⟶ A),
      c.pairing (traceOneStarInt (P.E n) • x) y = c.pairing x ((1 - traceOneStarInt (P.E n)) • y))
    (v : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj A) (P.Φ n × Unit → ℂ))
    (lat : v.lattice = realLattice (P.E n) Unit)
    (cm : ∀ (a : 𝓞 (P.E n)) z, v.expMap (cmActionFock (P.E n) Unit a z) = a • v.expMap z)
    {d : ℕ} (hd : d ≠ 0) {J : Type}
    (N : LineBundle ((Over.pullback (complexBase K.val.toRingHom)).obj A).left J)
    (class_eq : N.picClass = d • (traceOneGraphClass (E := P.E n) c).pull
      ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app A).left)
    {a : (P.Φ n × Unit → ℂ) → J → ℂ} {B : RealComplexForm (P.Φ n × Unit → ℂ)}
    {χ : (P.Φ n × Unit → ℂ) → ℂ}
    (coord : HasThetaCoords (realLattice (P.E n) Unit) (atGeneric (O := ℂ) v.expMap) N B χ a)
    (form : B.riemannForm = d • (fockForm (P.Φ n × Unit)).riemannForm) :
    ∃ (I : Type) (L : LineBundle A.left I) (r : I → PointFn (Spec (CommRingCat.of (𝓞 K))))
      (hr : (L.pull (0 : Over.mk (𝟙 _) ⟶ A).left).IsFrame r) (par : L.picClass.ParallelogramLaw)
      (symm : (L.pull (-𝟙 A).left).IsIsomorphic L), L.picClass = traceOneGraphClass (E := P.E n) c ∧
        HasMarkedCMPrincipalization (M := ofParallelogram A L r hr par) (P := P) (n := n) v symm := by
  obtain ⟨I, L, r, hr, par, hL, symm, charts⟩ := exists_integralGraph_of_one_power A c cube adj
  have proj : HasPolarizedProjectivePower (E := P.E n)
      (L.pull ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app A).left)
      (atGeneric (O := ℂ) v.expMap) d :=
    ⟨J, N, a, B, χ, by rw [← Pic.pull_picClass, hL]; exact class_eq, ⟨coord⟩, form⟩
  obtain ⟨C, he, _⟩ := charts (σ := K.val.toRingHom) v hd lat (cm _) proj
  obtain ⟨s, _, reading⟩ := C.exists_pullbackVacuum_of_one_power v lat he par hd proj
  have mark := exists_marked_principalModel_of_multiple (M := ofParallelogram A L r hr par) (P := P) (n := n)
    v lat C he hd s one_ne_zero (by simpa only [one_mul, atGeneric_eq] using reading) par symm
  exact ⟨I, L, r, hr, par, symm, hL, mark.exists_cm_model cm⟩

/-- The physical stage can be chosen above any prescribed number field of
auxiliary coefficients, and at every finite extension of that common field. -/
theorem exists_markedStage_over_of_graph_power
    (A : Over (Spec (CommRingCat.of (𝓞 K)))) [IsAbelianScheme A] [ModuleObj (𝓞 (P.E n)) A]
    (c : Pic A.left) (cube : c.CubeLaw)
    (adj : ∀ {T : Over (Spec (CommRingCat.of (𝓞 K)))} (x y : T ⟶ A),
      c.pairing (traceOneStarInt (P.E n) • x) y = c.pairing x ((1 - traceOneStarInt (P.E n)) • y))
    (v : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj A) (P.Φ n × Unit → ℂ))
    (lat : v.lattice = realLattice (P.E n) Unit)
    (cm : ∀ (a : 𝓞 (P.E n)) z, v.expMap (cmActionFock (P.E n) Unit a z) = a • v.expMap z)
    {d : ℕ} (hd : d ≠ 0) {J : Type}
    (N : LineBundle ((Over.pullback (complexBase K.val.toRingHom)).obj A).left J)
    (class_eq : N.picClass = d • (traceOneGraphClass (E := P.E n) c).pull
      ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app A).left)
    {a : (P.Φ n × Unit → ℂ) → J → ℂ} {B : RealComplexForm (P.Φ n × Unit → ℂ)}
    {χ : (P.Φ n × Unit → ℂ) → ℂ}
    (coord : HasThetaCoords (realLattice (P.E n) Unit) (atGeneric (O := ℂ) v.expMap) N B χ a)
    (form : B.riemannForm = d • (fockForm (P.Φ n × Unit)).riemannForm)
    (coeff : IntermediateField ℚ ℂ) [NumberField coeff] :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F), K ≤ F ∧ coeff ≤ F ∧
      ∀ (T : IntermediateField ℚ ℂ) [NumberField T], F ≤ T → Nonempty (MarkedPrincipalCMStage P n T) := by
  obtain ⟨_, _, _, _, _, _, _, mark⟩ := exists_principalCMGraph_of_projective_power
    (P := P) (n := n) A c cube adj v lat cm hd N class_eq coord form
  obtain ⟨F, _, h, stage⟩ := mark.exists_stage
  let : NumberField ↥(F ⊔ coeff) := { to_finiteDimensional := IntermediateField.finiteDimensional_sup F coeff }
  exact ⟨F ⊔ coeff, inferInstance, h.trans le_sup_left, le_sup_right,
    fun T _ j ↦ stage T (le_sup_left.trans j)⟩

end ERH.VacuumDescent.CubicalFibreModel
